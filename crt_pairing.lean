/-
  The Chinese Remainder Theorem: the pairing behind the combinations
  Lean 4 formalisation (requires Mathlib)

  Companion to the paper of the same name by Shaimaa Soltan
  (writing and review: Muse).

  Contents:
    1. The digit pairing grid: d ↦ (d mod 2, d mod 5) is a bijection.
    2. The unpairing formulas d = (5r₂ + 6r₅) mod 10
       and d = (4r₃ + 9r₄) mod 12, with idempotents 5 = 2 + 3, 6 = 2 * 3.
    3. CRT for two coprime moduli, as a ring isomorphism.
    4. CRT for n pairwise coprime moduli, as a ring isomorphism:
       residues mod M correspond bijectively to remainder tuples,
       which is exactly the pairing argument of the paper
       (injectivity + counting, packaged as an equivalence).
-/
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

open Function

/-! ## 1. The pairing grid -/

/-- The pairing map on digits: row = d mod 2, column = d mod 5. -/
def digitPair (d : Fin 10) : Fin 2 × Fin 5 :=
  (⟨d.val % 2, Nat.mod_lt _ (by norm_num)⟩,
   ⟨d.val % 5, Nat.mod_lt _ (by norm_num)⟩)

/-- Every one of the 2 × 5 cells holds exactly one digit:
    the pairing map is a bijection. -/
theorem digitPair_bijective : Bijective digitPair := by decide

/-- The grid, row by row: row 0 is 0, 6, 2, 8, 4 and row 1 is 5, 1, 7, 3, 9. -/
theorem digitPair_grid :
    (List.finRange 10).map digitPair =
      [(0, 0), (1, 1), (0, 2), (1, 3), (0, 4),
       (1, 0), (0, 1), (1, 2), (0, 3), (1, 4)] := by decide

/-! ## 2. Unpairing formulas and idempotents -/

/-- Unpairing for (2, 5): d = (5r₂ + 6r₅) mod 10.
    The idempotents are 5 = 2 + 3 and 6 = 2 * 3:
    5 ≡ 1 (mod 2), 5 ≡ 0 (mod 5); 6 ≡ 0 (mod 2), 6 ≡ 1 (mod 5). -/
theorem unpair_25 (d : ℕ) (hd : d < 10) :
    ((2 + 3) * (d % 2) + (2 * 3) * (d % 5)) % 10 = d := by
  interval_cases d <;> rfl

/-- {2, 3} is the only pair with consecutive sum and product:
    ab - (a + b) = 1 forces (a - 1)(b - 1) = 2. -/
theorem sum_product_consecutive {a b : ℕ} (ha : 2 ≤ a) (hb : a < b)
    (h : a * b = a + b + 1) : a = 2 ∧ b = 3 := by
  have h1 : (a - 1) * (b - 1) = 2 := by
    have : (a - 1) * (b - 1) = a * b - a - b + 1 := by
      rw [Nat.sub_mul, Nat.mul_sub]; omega
    omega
  -- a - 1 divides 2, so a ≤ 3; this gives interval_cases its upper bound
  have ha_le : a ≤ 3 := by
    have hdvd : (a - 1) ∣ 2 := ⟨b - 1, h1.symm⟩
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  interval_cases a <;> omega

/-- Unpairing for (3, 4): d = (4r₃ + 9r₄) mod 12. -/
theorem unpair_34 (d : ℕ) (hd : d < 12) :
    (4 * (d % 3) + 9 * (d % 4)) % 12 = d := by
  interval_cases d <;> rfl

/-- Three moduli 2, 3, 5: idempotents 15, 10, 6 modulo 30,
    and 6 = 2 * 3 appears again. Reconstruction:
    x ≡ 15r₂ + 10r₃ + 6r₅ (mod 30). -/
theorem unpair_235 (x : ℕ) :
    (15 * (x % 2) + 10 * (x % 3) + 6 * (x % 5)) % 30 = x % 30 := by
  have h : x % 30 < 30 := Nat.mod_lt _ (by norm_num)
  have h2 : x % 2 = (x % 30) % 2 := by omega
  have h3 : x % 3 = (x % 30) % 3 := by omega
  have h5 : x % 5 = (x % 30) % 5 := by omega
  rw [h2, h3, h5]
  have key : ∀ y < 30, (15 * (y % 2) + 10 * (y % 3) + 6 * (y % 5)) % 30 = y := by
    decide
  exact key _ h

/-! ## 3. CRT for two coprime moduli -/

/-- The Chinese remainder theorem for two coprime moduli,
    as a ring isomorphism ZMod (m * n) ≃+* ZMod m × ZMod n.
    Bijectivity of this map is the pairing argument:
    injective because a difference divisible by both m and n
    is divisible by m * n; surjective by counting. -/
def crt_two (m n : ℕ) (h : Nat.Coprime m n) :
    ZMod (m * n) ≃+* ZMod m × ZMod n :=
  ZMod.chineseRemainder h

/-- Existence and uniqueness, stated directly:
    for coprime m, n and any remainders r, s there is a unique
    residue x mod m * n with x ≡ r (mod m) and x ≡ s (mod n). -/
theorem crt_two_exists_unique (m n : ℕ) (h : Nat.Coprime m n)
    (r : ZMod m) (s : ZMod n) :
    ∃! x : ZMod (m * n), (crt_two m n h) x = (r, s) :=
  ⟨(crt_two m n h).symm (r, s),
   by simp [crt_two],
   fun y hy => by
     have := congrArg (crt_two m n h).symm hy
     simpa [crt_two] using this⟩

/-! ## 4. CRT for n pairwise coprime moduli -/

/-- The Chinese remainder theorem in full generality:
    for pairwise coprime moduli m₁, …, mₙ with product M,
    residues mod M correspond bijectively to remainder tuples.
    This is the statement proved in the paper's conclusion. -/
noncomputable def crt_n {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (h : Pairwise (Nat.Coprime on m)) :
    ZMod (∏ i, m i) ≃+* ∀ i, ZMod (m i) :=
  ZMod.prodEquivPi m h

/-- Existence and uniqueness for n moduli:
    every remainder tuple occurs for exactly one residue mod M. -/
theorem crt_n_exists_unique {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (h : Pairwise (Nat.Coprime on m)) (r : ∀ i, ZMod (m i)) :
    ∃! x : ZMod (∏ i, m i), (crt_n m h) x = r :=
  ⟨(crt_n m h).symm r,
   by simp [crt_n],
   fun y hy => by
     have := congrArg (crt_n m h).symm hy
     simpa [crt_n] using this⟩

/-! ## 5. Digitwise recovery, examples -/

/-- f₂ and f₅ jointly recover every digit (lcm 2 5 = 10 ≥ 10). -/
theorem digitPair_25_injective :
    Set.InjOn (fun d : ℕ => (d % 2, d % 5)) (Set.Iio 10) := by
  intro x hx y hy hxy
  simp only [Set.mem_Iio] at hx hy
  interval_cases x <;> interval_cases y <;> simp_all

/-- f₃ and f₄ jointly recover every digit (lcm 3 4 = 12 ≥ 10). -/
theorem digitPair_34_injective :
    Set.InjOn (fun d : ℕ => (d % 3, d % 4)) (Set.Iio 10) := by
  intro x hx y hy hxy
  simp only [Set.mem_Iio] at hx hy
  interval_cases x <;> interval_cases y <;> simp_all

/-- f₂ and f₃ do not: digits 1 and 7 collide (lcm 2 3 = 6 < 10). -/
theorem digitPair_23_not_injective :
    ¬ Set.InjOn (fun d : ℕ => (d % 2, d % 3)) (Set.Iio 10) := by
  intro h
  have h17 := h (show (1 : ℕ) ∈ Set.Iio 10 by norm_num)
    (show (7 : ℕ) ∈ Set.Iio 10 by norm_num) rfl
  norm_num at h17
