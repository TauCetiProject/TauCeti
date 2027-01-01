/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.Basic
public import TauCeti.Probability.BrownianMotion.Vector.InnerProduct
public import Mathlib.Analysis.Convolution
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# The strong Feller property of Brownian motion

Let `W` be a pre-Brownian motion in a finite-dimensional real inner product space `E`. For `t > 0`
the law of `W t` has the heat kernel `K_{t/2}` as its density, where `K_s` is the fundamental
solution of `∂ₛ u = Δ u`. Hence the mean of `g (x + W t)` is the convolution of `K_{t/2}` with `g`.
If `g` is bounded, this is a smooth function of `x` (`TauCeti.contDiff_heatKernel_convolution`), and
in particular a continuous one, however rough `g` is.

## Main results

* `TauCeti.Probability.IsPreBrownian.integral_comp_add_eq_heatKernel_convolution`: for `t > 0` and
  `g` almost everywhere strongly measurable for Lebesgue measure, the mean of `g (x + W t)` is
  `(K_{t/2} ⋆ g) x`.
* `TauCeti.Probability.IsPreBrownian.continuous_integral_comp_add`: the strong Feller property. For
  `t > 0` and `g` almost everywhere strongly measurable and almost everywhere bounded for Lebesgue
  measure, the mean of `g (x + W t)` is continuous in `x`.

## References

* P. Mörters, Y. Peres, *Brownian Motion*, Cambridge University Press, 2010, Chapter 1.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Convolution NNReal

namespace TauCeti.Probability.IsPreBrownian

variable {Ω E F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {W : ℝ≥0 → Ω → E}

/-- Let `W` be a pre-Brownian motion in `E`, `t > 0` and `g` a function that is almost everywhere
strongly measurable with respect to Lebesgue measure. Then the mean of `g (x + W t)` is the
convolution of the heat kernel at time `t / 2` with `g`, evaluated at `x`. -/
theorem integral_comp_add_eq_heatKernel_convolution (hW : IsPreBrownian W P) {t : ℝ≥0} (ht : 0 < t)
    {g : E → F} (hg : AEStronglyMeasurable g) (x : E) :
    ∫ ω, g (x + W t ω) ∂P = (heatKernel (t / 2 : ℝ) ⋆ g) x := by
  have ht' : (0 : ℝ) < t := ht
  have hlaw := hW.hasLaw_eval t
  rw [map_smul_stdGaussian_eq_withDensity_norm E (Real.sqrt_pos.2 ht').ne'] at hlaw
  refine (hlaw.integral_comp (f := fun z ↦ g (x + z)) ((hg.comp_quasiMeasurePreserving
    (quasiMeasurePreserving_add_left volume x)).mono_ac
      (withDensity_absolutelyContinuous _ _))).trans ?_
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp), convolution_def,
    ← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [ContinuousLinearMap.lsmul_apply, norm_neg, sub_eq_add_neg]
  rw [ENNReal.toReal_ofReal (by positivity), heatKernel_apply, Real.sq_sqrt ht'.le]
  congr 3 <;> ring

/-- **Strong Feller property of Brownian motion.** Let `W` be a pre-Brownian motion in `E`, `t > 0`
and `g` a function that is almost everywhere strongly measurable and almost everywhere bounded with
respect to Lebesgue measure. Then the mean of `g (x + W t)` is a continuous function of `x`. -/
theorem continuous_integral_comp_add (hW : IsPreBrownian W P) {t : ℝ≥0} (ht : 0 < t)
    {g : E → F} (hg : AEStronglyMeasurable g) {C : ℝ} (hC : ∀ᵐ y, ‖g y‖ ≤ C) :
    Continuous fun x ↦ ∫ ω, g (x + W t ω) ∂P := by
  simp only [hW.integral_comp_add_eq_heatKernel_convolution ht hg]
  exact (contDiff_heatKernel_convolution (half_pos (NNReal.coe_pos.2 ht)) hC).continuous

end TauCeti.Probability.IsPreBrownian
