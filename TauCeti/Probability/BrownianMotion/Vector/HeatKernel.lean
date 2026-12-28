/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.Basic
public import TauCeti.Probability.BrownianMotion.Vector.Filtered
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Gaussian.HeatKernel
import TauCeti.Probability.Independence.CondExp

/-!
# The heat kernel along Brownian motion

Let `W` be a Brownian motion in a real inner-product space of finite dimension, and let `K_a` be the
heat kernel at a time `a > 0`. The increment `W t - W s` has the density `K_{(t - s) / 2}` if
`s < t`. By the semigroup property of the heat kernel, averaging `K_a` over this increment gives
the heat kernel at the time `a + (t - s) / 2`. If `W` is a Brownian motion relative to a
filtration, this is the Markov property for the function `K_a`.

## Main results

* `TauCeti.Probability.IsPreBrownian.integral_heatKernel_add_map_sub`: the average of `K_a` over an
  increment of `W`.
* `TauCeti.Probability.IsFilteredPreBrownian.condExp_heatKernel_add`: the conditional expectation
  of `K_a (x + W t)` given the events known at a time `s ≤ t`.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.3.
-/

public section

open MeasureTheory
open scoped NNReal

namespace TauCeti.Probability

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {W : ℝ≥0 → Ω → E}

/-- Averaging the heat kernel `K_a` over an increment of Brownian motion between the times `s ≤ t`
gives the heat kernel at the later time `a + (t - s) / 2`. -/
theorem IsPreBrownian.integral_heatKernel_add_map_sub (hW : IsPreBrownian W P) {s t : ℝ≥0}
    (hst : s ≤ t) {a : ℝ} (ha : 0 < a) (y : E) :
    ∫ z, heatKernel a (y + z) ∂(P.map (W t - W s)) = heatKernel (a + (t - s) / 2) y := by
  have := hW.isProbabilityMeasure
  rcases hst.eq_or_lt with rfl | hlt
  · simp [Measure.map_const, Pi.zero_def]
  have hv : (0 : ℝ) < t - s := sub_pos.2 (NNReal.coe_lt_coe.2 hlt)
  have hc : ((t - s : ℝ≥0) : ℝ) = t - s := NNReal.coe_sub hst
  have hv2 : (0 : ℝ) < (t - s) / 2 := half_pos hv
  rw [(hW.hasLaw_sub_of_le hst).map_eq, hc, map_sqrt_smul_stdGaussian_eq_withDensity_heatKernel hv,
    MeasureTheory.integral_withDensity_ofReal
      (contDiff_heatKernel _ (k := 0)).continuous.aemeasurable
      (.of_forall fun z ↦ (heatKernel_pos hv2 z).le)]
  have h := congrFun (heatKernel_convolution_heatKernel (E := E) hv2 ha) (-y)
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply] at h
  rw [add_comm a, ← heatKernel_neg _ y, ← h]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only
  rw [← heatKernel_neg a (y + z), neg_add']

/-- **The Markov property for the heat kernel.** For `s ≤ t` the conditional expectation of
`K_a (x + W t)` given the events known at time `s` is `K_{a + (t - s) / 2} (x + W s)`. -/
theorem IsFilteredPreBrownian.condExp_heatKernel_add (hW : IsFilteredPreBrownian ℱ W P)
    {s t : ℝ≥0} (hst : s ≤ t) {a : ℝ} (ha : 0 < a) (x : E) :
    P[fun ω ↦ heatKernel a (x + W t ω) | ℱ s] =ᵐ[P]
      fun ω ↦ heatKernel (a + (t - s) / 2) (x + W s ω) := by
  have := hW.isProbabilityMeasure
  have hm (r : ℝ≥0) : Measurable (W r) := hW.adapted.measurable
  have h := condExp_comp_prodMk_ae_eq_integral_of_indep (μ := P) (ℱ.le s) (hW.adapted s)
    ((hm t).sub (hm s)) (hW.indep_sub hst)
    (f := fun p : E × E ↦ heatKernel a (x + p.1 + p.2))
    ((contDiff_heatKernel a (k := 0)).continuous.comp (by fun_prop)).aestronglyMeasurable
    (integrable_heatKernel_comp ha (by fun_prop))
  simp only [Pi.sub_apply, add_assoc, add_sub_cancel] at h
  refine h.trans (.of_forall fun ω ↦ ?_)
  simpa only [add_assoc] using hW.integral_heatKernel_add_map_sub hst ha (x + W s ω)

end TauCeti.Probability
