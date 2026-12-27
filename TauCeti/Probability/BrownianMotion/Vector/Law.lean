/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Vector.InnerProduct

import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.NullSets
import TauCeti.Probability.RandomField.GaussianField.Basic

/-!
# The law of vector Brownian motion

A pre-Brownian motion in a finite-dimensional real inner-product space is a centered Gaussian
process whose covariance is prescribed, so its law is determined
(`TauCeti.Probability.IsPreBrownian.map_eq_map`). The statement is about the path observed at an
arbitrary family of times: the whole path, a finite set of times, or a sequence of times. The
measurability of the random path is automatic for countably many times.

At a positive time the law of the position is absolutely continuous with respect to Lebesgue
measure, for every starting point
(`TauCeti.Probability.IsPreBrownian.map_const_add_absolutelyContinuous_volume`).

## References

* P. Mörters, Y. Peres, *Brownian Motion*, Cambridge University Press, 2010, §1.1 and §2.1.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace

namespace TauCeti.Probability

variable {ι Ω Ω' E : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {P' : Measure Ω'} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {W : ℝ≥0 → Ω → E} {W' : ℝ≥0 → Ω' → E}

/-- **Uniqueness in law.** Two pre-Brownian motions in the same finite-dimensional inner-product
space, possibly on different probability spaces, have the same law when observed at the same times
`u i`, provided that both observed paths are almost everywhere measurable, which is automatic for
countably many times. With `u = id` this is the law of the whole path. -/
theorem IsPreBrownian.map_eq_map (hW : IsPreBrownian W P) (hW' : IsPreBrownian W' P')
    (u : ι → ℝ≥0) (hm : AEMeasurable (fun ω i ↦ W (u i) ω) P)
    (hm' : AEMeasurable (fun ω i ↦ W' (u i) ω) P') :
    P.map (fun ω i ↦ W (u i) ω) = P'.map (fun ω i ↦ W' (u i) ω) :=
  map_eq_of_isGaussianProcess_of_inner hm hm' (hW.isGaussianProcess.comp_right u)
    (hW'.isGaussianProcess.comp_right u)
    (fun _ _ ↦ (hW.integral_inner _ _).trans (hW'.integral_inner _ _).symm)
    fun _ _ _ _ ↦ (hW.covariance_inner _ _ _ _).trans (hW'.covariance_inner _ _ _ _).symm

/-- The law of `x + W t` at a time `t > 0` is absolutely continuous with respect to Lebesgue
measure, for every starting point `x`. -/
theorem IsPreBrownian.map_const_add_absolutelyContinuous_volume (hW : IsPreBrownian W P) {t : ℝ≥0}
    (ht : 0 < t) (x : E) : P.map (fun ω ↦ x + W t ω) ≪ volume := by
  have h := (quasiMeasurePreserving_add_smul_stdGaussian x
    (Real.sqrt_ne_zero'.2 (NNReal.coe_pos.2 ht))).absolutelyContinuous.trans
      stdGaussian_absolutelyContinuous_volume
  rwa [← Function.comp_def (x + ·) (√(t : ℝ) • ·), ← Measure.map_map (by fun_prop) (by fun_prop),
    ← (hW.hasLaw_eval t).map_eq, AEMeasurable.map_map_of_aemeasurable (by fun_prop)
      (hW.aemeasurable t)] at h

end TauCeti.Probability
