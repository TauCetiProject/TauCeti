/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conjugate exponent optimization for martingale transforms

The direct binary transform estimate at exponents `p, q` has factor
`2 ^ (1 / p + 1 / q + 1) * (3 * exp 1 + 1) * (1 + p / q) * p'`.
Applying the same estimate to the adjoint gives the factor at `p', q'`.
Their minimum is at most `8 * (3 * exp 1 + 1) * (p / q + p' / q')`, and at least one.

On general filtrations, extrapolation and Doob's inequality give the terminal factor
`113 * p * (1 + p / q) * p'`, and the adjoint gives the same factor at `p', q'`, with `p'' = p`.
Since `p / q ≤ 1` or `p' / q' ≤ 1`, their minimum is at most `226 * p * p'`
(`TauCeti.min_extrapolation_constants_le`).

The reciprocal-exponent inequality is proved on the closed unit square, so it also
includes the limiting exponent configurations. The exponent form applies directly
to the two terminal estimates, before multiplying by the input norm or operator bound.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, proof of Theorem 3.5.4 and Lemma 3.5.15, pp. 223–234.
-/

public section

namespace TauCeti

/-- The reciprocal-exponent optimization for the direct and adjoint binary bounds.
The symmetric weight is `a * (1 - b) + (1 - a) * b`, where `a = 1 / p`
and `b = 1 / q`. -/
theorem min_binary_extrapolation_factors_le {a b : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) :
    min ((2 : ℝ) ^ (a + b) * (a + b))
      (2 ^ (2 - a - b) * (2 - a - b)) ≤
        4 * (a * (1 - b) + (1 - a) * b) := by
  have hsmall {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
      (2 : ℝ) ^ (x + y) * (x + y) ≤ 4 * (x * (1 - y) + (1 - x) * y) := by
    have hpow : (2 : ℝ) ^ (x + y) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hxy
    have hs : 0 ≤ x + y := add_nonneg hx hy
    have hmul := mul_le_mul_of_nonneg_right hpow hs
    nlinarith [sq_nonneg (x - y), mul_nonneg hs (sub_nonneg.mpr hxy)]
  by_cases hab : a + b ≤ 1
  · exact (min_le_left _ _).trans (hsmall ha₀ hb₀ hab)
  · have h := hsmall (sub_nonneg.mpr ha₁) (sub_nonneg.mpr hb₁) (by linarith)
    have he : 1 - a + (1 - b) = 2 - a - b := by ring
    rw [he] at h
    exact (min_le_right _ _).trans (by nlinarith [h])

/-- The minimum of the direct binary terminal factor at `p, q` and its conjugate
factor is bounded by `8 * (3 * exp 1 + 1) * (p / q + p' / q')`, for `p, q > 1`.
Here the conjugate exponents are written explicitly as `p / (p - 1)` and
`q / (q - 1)`. -/
theorem min_binary_extrapolation_constants_le {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    min (2 ^ (p⁻¹ + q⁻¹ + 1) * (3 * Real.exp 1 + 1) *
        (1 + p / q) * (p / (p - 1)))
      (2 ^ ((p / (p - 1))⁻¹ + (q / (q - 1))⁻¹ + 1) * (3 * Real.exp 1 + 1) *
        (1 + (p / (p - 1)) / (q / (q - 1))) * p) ≤
      8 * (3 * Real.exp 1 + 1) * (p / q + (p / (p - 1)) / (q / (q - 1))) := by
  have hp₀ : 0 < p := by linarith
  have hq₀ : 0 < q := by linarith
  have hp₁ : p - 1 ≠ 0 := by linarith
  have hq₁ : q - 1 ≠ 0 := by linarith
  have h := min_binary_extrapolation_factors_le (inv_nonneg.mpr hp₀.le)
    (inv_le_one_of_one_le₀ hp.le) (inv_nonneg.mpr hq₀.le) (inv_le_one_of_one_le₀ hq.le)
  have he₁ : (p / (p - 1))⁻¹ = 1 - p⁻¹ := by field_simp
  have he₂ : (q / (q - 1))⁻¹ = 1 - q⁻¹ := by field_simp
  have he : 1 - p⁻¹ + (1 - q⁻¹) = 2 - p⁻¹ - q⁻¹ := by ring
  have hscale : 0 ≤ 2 * (3 * Real.exp 1 + 1) * p * (p / (p - 1)) := by positivity
  have hmul := mul_le_mul_of_nonneg_left h hscale
  rw [mul_min_of_nonneg _ _ hscale] at hmul
  rw [he₁, he₂, he]
  simp only [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one] at hmul ⊢
  convert hmul using 1
  · congr 1 <;> field_simp [hp₀.ne', hq₀.ne', hp₁, hq₁]; ring
  · field_simp [hp₀.ne', hq₀.ne', hp₁, hq₁]
    ring

/-- The minimum of the terminal factor `113 * p * (1 + p / q) * p'` of extrapolation and Doob's
inequality at `p, q` and the same factor at the conjugate exponents is at most `226 * p * p'`, for
`p, q > 1`: either `p ≤ q`, or `p' ≤ q'`. Here the conjugate exponents are written explicitly as
`p / (p - 1)` and `q / (q - 1)`, and `p / (p - 1)` has conjugate exponent `p`. -/
theorem min_extrapolation_constants_le {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    min (113 * p * (1 + p / q) * (p / (p - 1)))
      (113 * (p / (p - 1)) * (1 + (p / (p - 1)) / (q / (q - 1))) * p) ≤
      226 * p * (p / (p - 1)) := by
  have hp₁ : 0 < p - 1 := by linarith
  have hq₁ : 0 < q - 1 := by linarith
  have hX : 0 ≤ 113 * p * (p / (p - 1)) := by positivity
  rcases le_total p q with hpq | hqp
  · have h : p / q ≤ 1 := (div_le_one (by linarith)).2 hpq
    refine (min_le_left _ _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left h hX]
  · have h : (p / (p - 1)) / (q / (q - 1)) ≤ 1 := by
      rw [div_le_one (by positivity), div_le_div_iff₀ hp₁ hq₁]
      nlinarith
    refine (min_le_right _ _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left h hX]

/-- The direct binary terminal factor at `p, q` and its conjugate factor are both at least one,
for `p, q > 1`, so their minimum is too. Here the conjugate exponents are written explicitly as
`p / (p - 1)` and `q / (q - 1)`. -/
theorem one_le_min_binary_extrapolation_constants {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    1 ≤ min (2 ^ (p⁻¹ + q⁻¹ + 1) * (3 * Real.exp 1 + 1) *
        (1 + p / q) * (p / (p - 1)))
      (2 ^ ((p / (p - 1))⁻¹ + (q / (q - 1))⁻¹ + 1) * (3 * Real.exp 1 + 1) *
        (1 + (p / (p - 1)) / (q / (q - 1))) * p) := by
  -- `positivity` uses these to see that the conjugate exponents are positive.
  have : 0 < p - 1 := by linarith
  have : 0 < q - 1 := by linarith
  have h {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 1 ≤ u) :
      1 ≤ 2 ^ s * (3 * Real.exp 1 + 1) * (1 + t) * u :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) hs)
        (by linarith [Real.exp_pos 1])) (by linarith)) hu
  exact le_min (h (by positivity) (by positivity) ((one_le_div (by linarith)).2 (by linarith)))
    (h (by positivity) (by positivity) hp.le)

end TauCeti
