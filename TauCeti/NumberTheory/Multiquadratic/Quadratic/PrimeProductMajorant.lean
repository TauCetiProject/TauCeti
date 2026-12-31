/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The prime-product majorant

Let `p_j = Nat.nth Nat.Prime j` be the `j`th prime, starting with `p_0 = 2`. For a real number
`c` and a natural number `t`, the prime-product majorant is

`C_c(t) = c * ∏_{j < t - 1} (p_j + 1) / (p_j + 1 - 2 √p_j)`.

These factors bound the reciprocals of the factors of Oesterlé's ramified-prime weight in
effective lower bounds for class numbers of imaginary quadratic fields.

## Main definitions

* `TauCeti.primeProductMajorant c t`: the majorant `C_c(t)`.

## Main results

* `TauCeti.add_one_sub_two_mul_sqrt_eq`, `TauCeti.add_one_sub_two_mul_sqrt_pos`: for a real
  `x ≥ 0`, the denominator `x + 1 - 2 √x` equals `(√x - 1)²`, and it is positive for a natural
  number `p ≥ 2`.
* `TauCeti.one_lt_add_one_div_add_one_sub_two_mul_sqrt`: for a natural number `p ≥ 2`, each factor
  is greater than `1`.
* `TauCeti.primeProductMajorant_zero`, `TauCeti.primeProductMajorant_one`,
  `TauCeti.primeProductMajorant_succ`: the initial values and the step from `t` to `t + 1` for
  `t ≥ 1`.
* `TauCeti.primeProductMajorant_pos`, `TauCeti.monotone_primeProductMajorant`: positivity for
  `c > 0` and monotonicity in `t` for `c ≥ 0`.

## References

* B. H. Gross and D. B. Zagier, *Heegner points and derivatives of L-series*, Invent. Math. 84
  (1986), 225–320, Chapter I, §8, bound (8.2) and the sentence after it, p. 232.
* J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki,
  exposé 631 (1983–84), Astérisque 121–122 (1985), Theorem 1, pp. 310–311.
-/

public section

namespace TauCeti

/-- For a real number `x ≥ 0`, the denominator `x + 1 - 2 √x` is the square `(√x - 1)²`. -/
theorem add_one_sub_two_mul_sqrt_eq {x : ℝ} (hx : 0 ≤ x) :
    x + 1 - 2 * Real.sqrt x = (Real.sqrt x - 1) ^ 2 := by
  rw [sub_sq, Real.sq_sqrt hx]
  ring

/-- For a natural number `p ≥ 2`, the denominator `p + 1 - 2 √p` is positive. -/
theorem add_one_sub_two_mul_sqrt_pos {p : ℕ} (hp : 2 ≤ p) :
    0 < (p : ℝ) + 1 - 2 * Real.sqrt p := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : 1 < Real.sqrt p := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  rw [add_one_sub_two_mul_sqrt_eq (Nat.cast_nonneg p)]
  exact pow_pos (sub_pos.mpr h1) 2

/-- For a natural number `p ≥ 2`, the factor `(p + 1) / (p + 1 - 2 √p)` is greater than `1`. -/
theorem one_lt_add_one_div_add_one_sub_two_mul_sqrt {p : ℕ} (hp : 2 ≤ p) :
    1 < ((p : ℝ) + 1) / ((p : ℝ) + 1 - 2 * Real.sqrt p) := by
  rw [one_lt_div (add_one_sub_two_mul_sqrt_pos hp)]
  have : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < p by omega))
  linarith

/-- The prime-product majorant `c * ∏_{j < t - 1} (p_j + 1) / (p_j + 1 - 2 √p_j)`, where
`p_j = Nat.nth Nat.Prime j` is the `j`th prime, starting with `p_0 = 2`. For `t = 0` and `t = 1`
the product is empty, so the majorant equals `c`. -/
noncomputable def primeProductMajorant (c : ℝ) (t : ℕ) : ℝ :=
  c * ∏ j ∈ Finset.range (t - 1),
    ((Nat.nth Nat.Prime j : ℝ) + 1) /
      ((Nat.nth Nat.Prime j : ℝ) + 1 - 2 * Real.sqrt (Nat.nth Nat.Prime j))

/-- The defining product of the prime-product majorant. -/
theorem primeProductMajorant_def (c : ℝ) (t : ℕ) :
    primeProductMajorant c t =
      c * ∏ j ∈ Finset.range (t - 1),
        ((Nat.nth Nat.Prime j : ℝ) + 1) /
          ((Nat.nth Nat.Prime j : ℝ) + 1 - 2 * Real.sqrt (Nat.nth Nat.Prime j)) :=
  -- Both sides agree by unfolding the definition of the majorant.
  (rfl)

/-- For every real `c`, the prime-product majorant at `t = 0` is `c`. -/
@[simp] theorem primeProductMajorant_zero (c : ℝ) : primeProductMajorant c 0 = c := by
  rw [primeProductMajorant_def]
  simp

/-- For every real `c`, the prime-product majorant at `t = 1` is `c`. -/
@[simp] theorem primeProductMajorant_one (c : ℝ) : primeProductMajorant c 1 = c := by
  rw [primeProductMajorant_def]
  simp

/-- For every real `c` and every `t ≥ 1`, passing from `t` to `t + 1` multiplies the
prime-product majorant by the factor at the prime `p_{t - 1} = Nat.nth Nat.Prime (t - 1)`. -/
theorem primeProductMajorant_succ (c : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    primeProductMajorant c (t + 1) =
      primeProductMajorant c t * ((Nat.nth Nat.Prime (t - 1) : ℝ) + 1) /
        ((Nat.nth Nat.Prime (t - 1) : ℝ) + 1 - 2 * Real.sqrt (Nat.nth Nat.Prime (t - 1))) := by
  have h : t + 1 - 1 = t - 1 + 1 := by omega
  rw [primeProductMajorant_def, primeProductMajorant_def, h, Finset.prod_range_succ, mul_div_assoc,
    mul_assoc]

/-- For every real `c > 0` and every natural number `t`, the prime-product majorant is
positive. -/
theorem primeProductMajorant_pos {c : ℝ} (hc : 0 < c) (t : ℕ) :
    0 < primeProductMajorant c t := by
  rw [primeProductMajorant_def]
  exact mul_pos hc (Finset.prod_pos fun j _ ↦
    zero_lt_one.trans (one_lt_add_one_div_add_one_sub_two_mul_sqrt
      (Nat.prime_nth_prime j).two_le))

/-- For every real `c ≥ 0`, the prime-product majorant is nondecreasing in its second argument,
since each factor is greater than `1`. -/
theorem monotone_primeProductMajorant {c : ℝ} (hc : 0 ≤ c) :
    Monotone (primeProductMajorant c) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · have hnonneg : 0 ≤ primeProductMajorant c t := by
      rw [primeProductMajorant_def]
      exact mul_nonneg hc (Finset.prod_nonneg fun j _ ↦
        zero_le_one.trans (one_lt_add_one_div_add_one_sub_two_mul_sqrt
          (Nat.prime_nth_prime j).two_le).le)
    rw [primeProductMajorant_succ c ht, mul_div_assoc]
    exact le_mul_of_one_le_right hnonneg
      (one_lt_add_one_div_add_one_sub_two_mul_sqrt (Nat.prime_nth_prime (t - 1)).two_le).le

/-! ### Values -/

example : primeProductMajorant 7000 0 = 7000 := primeProductMajorant_zero 7000

example : primeProductMajorant 55 1 = 55 := primeProductMajorant_one 55

example : primeProductMajorant 55 2 = 165 / (3 - 2 * Real.sqrt 2) := by
  rw [primeProductMajorant_def]
  norm_num [Nat.nth_prime_zero_eq_two]
  ring

example : primeProductMajorant 55 3 = 660 / ((3 - 2 * Real.sqrt 2) * (4 - 2 * Real.sqrt 3)) := by
  rw [primeProductMajorant_def]
  norm_num [Finset.prod_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
  ring

-- Letting the product run over `j < t` instead of `j < t - 1` would change the value at `t = 1`.
example : (55 : ℝ) * ∏ j ∈ Finset.range 1,
    ((Nat.nth Nat.Prime j : ℝ) + 1) /
      ((Nat.nth Nat.Prime j : ℝ) + 1 - 2 * Real.sqrt (Nat.nth Nat.Prime j)) =
    165 / (3 - 2 * Real.sqrt 2) := by
  norm_num [Nat.nth_prime_zero_eq_two]
  ring

end TauCeti
