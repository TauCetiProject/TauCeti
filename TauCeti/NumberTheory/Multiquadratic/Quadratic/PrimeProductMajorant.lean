/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import TauCeti.Analysis.Real.Sqrt

/-!
# The prime-product majorant

Let `p_j = Nat.nth Nat.Prime j` be the `j`th prime, starting with `p_0 = 2`. For a real number
`c` and a natural number `t`, the prime-product majorant is

`C_c(t) = c * ∏_{j < t - 1} (p_j + 1) / (p_j + 1 - 2 √p_j)`.

Here `t` is the number of distinct prime factors of a discriminant `d`, and `c` is the constant of
the class number bound, `7000` or `55` in the sources below. The ramified-prime weight `θ(d)`
(`Nat.ramifiedWeight d`) of Oesterlé omits the largest of these `t` primes, which leaves the
`t - 1` factors of the product. The majorant `C_c(t)` is meant to be an upper bound for
`c / θ(d)`, so that a bound `θ(d) * log d ≤ c * h` becomes a bound on `h` that depends on `d`
only through its number `t` of prime factors; this domination is not proved in this file. Each
factor `(p_j + 1) / (p_j + 1 - 2 √p_j)` bounds the reciprocal of the corresponding factor of
`θ(d)`.

## Main definitions

* `TauCeti.primeProductMajorant c t`: the majorant `C_c(t)`.

## Main results

* `TauCeti.primeProductMajorant_zero`, `TauCeti.primeProductMajorant_one`,
  `TauCeti.primeProductMajorant_succ`: the initial values and the step from `t` to `t + 1` for
  `t ≥ 1`.
* `TauCeti.primeProductMajorant_pos`, `TauCeti.primeProductMajorant_monotone`: positivity for
  `c > 0` and monotonicity in `t` for `c ≥ 0`.

## References

* B. H. Gross and D. B. Zagier, *Heegner points and derivatives of L-series*, Invent. Math. 84
  (1986), 225–320, Chapter I, §8, bound (8.2) and the sentence after it, p. 232.
* J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki,
  exposé 631 (1983–84), Astérisque 121–122 (1985), Theorem 1, pp. 310–311.
-/

public section

namespace TauCeti

/-- The prime-product majorant `c * ∏_{j < t - 1} (p_j + 1) / (p_j + 1 - 2 √p_j)`, where
`p_j = Nat.nth Nat.Prime j` is the `j`th prime, starting with `p_0 = 2`. Here `t` is the number of
distinct prime factors of the discriminant and `c` is the constant of the class number bound. The
product stops at `t - 1` factors because the ramified-prime weight omits the largest prime factor.
For `t = 0` and `t = 1` the product is empty, so the majorant equals `c`. -/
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
    zero_lt_one.trans (Real.one_lt_add_one_div_add_one_sub_two_mul_sqrt
      (by exact_mod_cast (Nat.prime_nth_prime j).pos)
      (by exact_mod_cast (Nat.prime_nth_prime j).ne_one)))

/-- For every real `c ≥ 0`, the prime-product majorant is nondecreasing in `t`, since each
factor is greater than `1`. -/
theorem primeProductMajorant_monotone {c : ℝ} (hc : 0 ≤ c) :
    Monotone (primeProductMajorant c) := by
  intro u t hut
  rw [primeProductMajorant_def, primeProductMajorant_def]
  refine mul_le_mul_of_nonneg_left (Finset.prod_mono_set_of_one_le₀ (fun j ↦ ?_)
    (Finset.range_mono (Nat.sub_le_sub_right hut 1))) hc
  exact (Real.one_lt_add_one_div_add_one_sub_two_mul_sqrt
    (by exact_mod_cast (Nat.prime_nth_prime j).pos)
    (by exact_mod_cast (Nat.prime_nth_prime j).ne_one)).le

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
