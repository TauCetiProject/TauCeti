/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments

/-!
# Moments of the norm of a standard Gaussian vector

For a standard Gaussian vector `x` in a real inner-product space of finite dimension `n` and a real
exponent `q > -n`, the expectation of `‖x‖ ^ q` is `2 ^ (q / 2) * Γ((n + q) / 2) / Γ(n / 2)`. The
norm has the chi law with `n` degrees of freedom, so this is a moment of that law.

The formula is given for the real power and, as a lower Lebesgue integral, for the extended power
`‖x‖ₑ ^ q`. For `q < 0` the two integrands differ at the origin, where the real power is `0` and the
extended one is `∞`, but the origin is then a null point. By
`TauCeti.Probability.lintegral_enorm_rpow_stdGaussian_lt_top_iff` the lower integral is infinite for
`q ≤ -n` in positive dimension. Dimension zero is included: there `q > 0` and both sides are `0`.

Negative exponents occur in expected Riesz energies: an increment of a Brownian motion over a time
`t` is `√t` times a standard Gaussian vector.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {q : ℝ}

/-- **Moments of the Gaussian norm.** In dimension `n`, for a real exponent `q > -n`, the
expectation of `‖x‖ ^ q` for a standard Gaussian vector `x` is
`2 ^ (q / 2) * Γ((n + q) / 2) / Γ(n / 2)`. -/
theorem integral_norm_rpow_stdGaussian (hq : -(Module.finrank ℝ E : ℝ) < q) :
    ∫ x, ‖x‖ ^ q ∂stdGaussian E =
      2 ^ (q / 2) * Real.Gamma ((Module.finrank ℝ E + q) / 2) /
        Real.Gamma (Module.finrank ℝ E / 2) := by
  rcases (Module.finrank ℝ E).eq_zero_or_pos with hE | hE
  · have := Module.finrank_zero_iff.1 hE
    have hq0 : q ≠ 0 := by rintro rfl; simp [hE] at hq
    simp [hE, Subsingleton.elim _ (0 : E), Real.zero_rpow hq0]
  · have h := integral_rpow_chiMeasure (Nat.cast_pos.2 hE) one_pos hq
    rwa [← stdGaussian_map_norm E, integral_map (by fun_prop) (by fun_prop), Real.one_rpow,
      one_mul] at h

/-- The moments of the Gaussian norm as lower Lebesgue integrals: in dimension `n`, for a real
exponent `q > -n`, the lower integral of `‖x‖ₑ ^ q` for a standard Gaussian vector `x` is
`2 ^ (q / 2) * Γ((n + q) / 2) / Γ(n / 2)`. -/
theorem lintegral_enorm_rpow_stdGaussian (hq : -(Module.finrank ℝ E : ℝ) < q) :
    ∫⁻ x, ‖x‖ₑ ^ q ∂stdGaussian E =
      ENNReal.ofReal (2 ^ (q / 2) * Real.Gamma ((Module.finrank ℝ E + q) / 2) /
        Real.Gamma (Module.finrank ℝ E / 2)) := by
  have hm : Measurable fun x : E ↦ ‖x‖ₑ ^ q := by fun_prop
  have hfin : ∫⁻ x, ‖x‖ₑ ^ q ∂stdGaussian E ≠ ∞ := by
    rcases (Module.finrank ℝ E).eq_zero_or_pos with hE | hE
    · have := Module.finrank_zero_iff.1 hE
      have hq0 : 0 < q := by simpa [hE] using hq
      simp [Subsingleton.elim _ (0 : E), ENNReal.zero_rpow_of_pos hq0]
    · exact ((lintegral_enorm_rpow_stdGaussian_lt_top_iff E hE q).2 hq).ne
  rw [← integral_norm_rpow_stdGaussian E hq, ← ENNReal.ofReal_toReal hfin,
    ← integral_toReal hm.aemeasurable (ae_lt_top hm hfin)]
  simp [← ENNReal.toReal_rpow]

end TauCeti.Probability
