/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gamma
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# The stop-loss transform of a gamma law of shape at most one

For a gamma law of shape `0 < a ≤ 1` and rate `r > 0`, the density
`x ↦ r ^ a / Γ(a) * x ^ (a - 1) * exp (-r x)` satisfies `f (x + s) ≤ exp (-r s) * f x` for
`x > 0` and `s ≥ 0`, because `x ^ (a - 1)` is antitone. Translating the density by `s` therefore
bounds the stop-loss transform by the mean:
`∫ (x - s)⁺ dγ ≤ exp (-r s) * (a / r)`.

The two cases used in random sums are the squared modulus of a real standard Gaussian, the
chi-squared law with one degree of freedom (shape and rate `1 / 2`), and of a circular complex
standard Gaussian, the exponential law of rate one. The estimate bounds the expected maximum of
finitely many such squares by a logarithm of their number.

## Main results

* `TauCeti.Probability.gammaPDFReal_add_le`: the translated density is at most `exp (-r s)` times
  the density.
* `TauCeti.Probability.integral_max_sub_zero_rpow_gammaMeasure_le`: the same decay for every
  positive moment of the excess.
* `TauCeti.Probability.integral_max_sub_zero_gammaMeasure_le`: the stop-loss bound
  `∫ (x - s)⁺ dγ ≤ exp (-r s) * (a / r)`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.5.18, pp. 142–144.
-/

public section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti.Probability

variable {a r s : ℝ}

/-- For shape `0 < a ≤ 1`, translating the gamma density to the right by `s ≥ 0` multiplies it
by at most `exp (-r s)`, away from the origin. -/
theorem gammaPDFReal_add_le (ha : 0 < a) (ha₁ : a ≤ 1) (hr : 0 < r) (hs : 0 ≤ s) {x : ℝ}
    (hx : 0 < x) : gammaPDFReal a r (x + s) ≤ exp (-(r * s)) * gammaPDFReal a r x := by
  rw [gammaPDFReal_of_nonneg (by positivity), gammaPDFReal_of_nonneg hx.le]
  have hpow : (x + s) ^ (a - 1) ≤ x ^ (a - 1) :=
    Real.rpow_le_rpow_of_nonpos hx (le_add_of_nonneg_right hs) (by linarith)
  have hexp : exp (-(r * (x + s))) = exp (-(r * s)) * exp (-(r * x)) := by
    rw [← Real.exp_add]
    ring_nf
  have hc : 0 ≤ r ^ a / Real.Gamma a := div_nonneg (by positivity) (Real.Gamma_pos_of_pos ha).le
  rw [hexp]
  calc r ^ a / Real.Gamma a * (x + s) ^ (a - 1) * (exp (-(r * s)) * exp (-(r * x)))
      = exp (-(r * s)) * (r ^ a / Real.Gamma a * (x + s) ^ (a - 1) * exp (-(r * x))) := by ring
    _ ≤ exp (-(r * s)) * (r ^ a / Real.Gamma a * x ^ (a - 1) * exp (-(r * x))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hc)
        (Real.exp_pos _).le) (Real.exp_pos _).le

/-- For a gamma law of shape `0 < a ≤ 1` and rate `r > 0`, every positive moment of the excess
over a threshold `s ≥ 0` is at most `exp (-r s)` times the corresponding raw moment. -/
theorem integral_max_sub_zero_rpow_gammaMeasure_le (ha : 0 < a) (ha₁ : a ≤ 1) (hr : 0 < r)
    (hs : 0 ≤ s) {p : ℝ} (hp : 0 < p) :
    ∫ x, max (x - s) 0 ^ p ∂gammaMeasure a r ≤
      exp (-(r * s)) * ∫ x, x ^ p ∂gammaMeasure a r := by
  have hid : Integrable (fun x ↦ gammaPDFReal a r x * x ^ p) := by
    simpa only [smul_eq_mul] using (integrable_gammaMeasure_iff ha hr).1
      ((integrable_rpow_gammaMeasure_iff ha hr p).2 (by linarith))
  rw [integral_gammaMeasure_eq ha hr, integral_gammaMeasure_eq ha hr,
    ← integral_add_right_eq_self (fun x ↦ gammaPDFReal a r x • max (x - s) 0 ^ p) s,
    ← integral_const_mul]
  simp only [smul_eq_mul, add_sub_cancel_right]
  refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ ?_) (hid.const_mul _)
    (ae_of_all _ fun x ↦ ?_)
  · exact mul_nonneg (gammaPDFReal_nonneg ha hr _) (rpow_nonneg (le_max_right _ _) _)
  · dsimp only
    rcases le_or_gt x 0 with hx | hx
    · rw [max_eq_right hx, Real.zero_rpow hp.ne', mul_zero]
      rcases hx.lt_or_eq with hx | rfl
      · simp [gammaPDFReal, not_le.2 hx]
      · simp [Real.zero_rpow hp.ne']
    · rw [max_eq_left hx.le, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (gammaPDFReal_add_le ha ha₁ hr hs hx)
        (rpow_nonneg hx.le _)

/-- **Stop-loss transform of a gamma law of shape at most one.** For `0 < a ≤ 1`, `r > 0` and
`s ≥ 0`, the expected excess of a gamma variable over `s` is at most `exp (-r s)` times its
mean `a / r`. -/
theorem integral_max_sub_zero_gammaMeasure_le (ha : 0 < a) (ha₁ : a ≤ 1) (hr : 0 < r)
    (hs : 0 ≤ s) : ∫ x, max (x - s) 0 ∂gammaMeasure a r ≤ exp (-(r * s)) * (a / r) := by
  simpa only [Real.rpow_one, integral_id_gammaMeasure ha hr] using
    integral_max_sub_zero_rpow_gammaMeasure_le ha ha₁ hr hs zero_lt_one

end TauCeti.Probability
