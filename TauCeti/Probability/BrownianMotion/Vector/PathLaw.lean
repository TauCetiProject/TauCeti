/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import TauCeti.Probability.BrownianMotion.Vector.InnerProduct

import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.MeasureTheory.Measure.ContinuousMap
import TauCeti.Probability.RandomField.GaussianField.Basic

/-!
# Uniqueness of the law of a vector Brownian motion

Two random continuous paths in the same separable real Hilbert space `E`, on possibly different
probability spaces, whose evaluations are pre-Brownian motions have the same law on `C(ℝ≥0, E)`.
This law is invariant under the linear isometries of `E`.

## Main results

* `TauCeti.Probability.IsPreBrownian.map_continuousMap_eq`: the laws on `C(ℝ≥0, E)` agree.
* `TauCeti.Probability.IsPreBrownian.map_postcomp_linearIsometryEquiv`: the law on `C(ℝ≥0, E)` is
  invariant under linear isometries.

## References

* D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer (1999),
  Chapter I.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace

namespace TauCeti.Probability.IsPreBrownian

variable {Ω Ω' E : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {P' : Measure Ω'} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {W : ℝ≥0 → Ω → E} {W' : ℝ≥0 → Ω' → E}

/-- The coordinates of a pre-Brownian motion in given directions at given times have a joint law
that depends only on the directions and the times. -/
private theorem map_inner_eq (hW : IsPreBrownian W P) (hW' : IsPreBrownian W' P')
    (I : Finset ℝ≥0) (u : I → E) :
    P.map (fun ω (i : I) ↦ ⟪u i, W i ω⟫) = P'.map fun ω (i : I) ↦ ⟪u i, W' i ω⟫ :=
  map_eq_of_isGaussianProcess
    (aemeasurable_pi_iff.2 fun i ↦ (hW.aemeasurable i).const_inner)
    (aemeasurable_pi_iff.2 fun i ↦ (hW'.aemeasurable i).const_inner)
    ((hW.isGaussianProcess.comp_right (fun i : I ↦ (i : ℝ≥0))).comp_left fun i ↦ innerSL ℝ (u i))
    ((hW'.isGaussianProcess.comp_right (fun i : I ↦ (i : ℝ≥0))).comp_left fun i ↦ innerSL ℝ (u i))
    (fun i ↦ by rw [hW.integral_inner, hW'.integral_inner])
    (fun i j ↦ by rw [hW.covariance_inner, hW'.covariance_inner])

variable [CompleteSpace E]

/-- Two pre-Brownian motions with values in `E`, on possibly different probability spaces, have the
same finite-dimensional laws. -/
private theorem map_restrict_eq (hW : IsPreBrownian W P) (hW' : IsPreBrownian W' P')
    (I : Finset ℝ≥0) :
    P.map (fun ω ↦ I.restrict (W · ω)) = P'.map fun ω ↦ I.restrict (W' · ω) := by
  have := hW.isProbabilityMeasure
  have := hW'.isProbabilityMeasure
  have hm : AEMeasurable (fun ω ↦ I.restrict (W · ω)) P :=
    aemeasurable_pi_iff.2 fun i ↦ hW.aemeasurable i
  have hm' : AEMeasurable (fun ω ↦ I.restrict (W' · ω)) P' :=
    aemeasurable_pi_iff.2 fun i ↦ hW'.aemeasurable i
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  -- A continuous functional on `I → E` is a sum of inner products.
  let u (i : I) : E := (InnerProductSpace.toDual ℝ E).symm
    (L.comp (ContinuousLinearMap.single ℝ (fun _ : I ↦ E) i))
  have hL (x : I → E) : L x = ∑ i, ⟪u i, x i⟫ := by
    simp only [u, InnerProductSpace.toDual_symm_apply]
    conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
    rfl
  have h := congrArg (Measure.map fun y : I → ℝ ↦ ∑ i, y i) (hW.map_inner_eq hW' I u)
  rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop)
      (aemeasurable_pi_iff.2 fun i : I ↦ (hW.aemeasurable i).const_inner),
    AEMeasurable.map_map_of_aemeasurable (by fun_prop)
      (aemeasurable_pi_iff.2 fun i : I ↦ (hW'.aemeasurable i).const_inner)] at h
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) hm,
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) hm']
  simp only [Function.comp_def, hL, Finset.restrict] at h ⊢
  rw [h]

/-- **Uniqueness of the law of a vector Brownian motion.** Two random continuous paths in `E`, on
possibly different probability spaces, whose evaluations are pre-Brownian motions have the same
law on `C(ℝ≥0, E)`. -/
theorem map_continuousMap_eq {F : Ω → C(ℝ≥0, E)} {F' : Ω' → C(ℝ≥0, E)}
    (hF : IsPreBrownian (fun t ω ↦ F ω t) P) (hF' : IsPreBrownian (fun t ω ↦ F' ω t) P') :
    P.map F = P'.map F' := by
  have := hF'.isProbabilityMeasure
  have hm : AEMeasurable F P := ContinuousMap.aemeasurable_iff_eval.2 hF.aemeasurable
  have hm' : AEMeasurable F' P' := ContinuousMap.aemeasurable_iff_eval.2 hF'.aemeasurable
  refine continuousMap_measure_ext_of_forall_finset_map_restrict_eq fun I ↦ ?_
  rw [AEMeasurable.map_map_of_aemeasurable
      (ContinuousMap.measurable_finsetRestrict I).aemeasurable hm,
    AEMeasurable.map_map_of_aemeasurable
      (ContinuousMap.measurable_finsetRestrict I).aemeasurable hm']
  exact hF.map_restrict_eq hF' I

/-- **Rotation invariance of the law of a vector Brownian motion.** Applying a linear isometry of
`E` to a random continuous path whose evaluations are a pre-Brownian motion does not change its law
on `C(ℝ≥0, E)`. -/
theorem map_postcomp_linearIsometryEquiv {F : Ω → C(ℝ≥0, E)}
    (hF : IsPreBrownian (fun t ω ↦ F ω t) P) (f : E ≃ₗᵢ[ℝ] E) :
    P.map (fun ω ↦ (⟨f, f.continuous⟩ : C(E, E)).comp (F ω)) = P.map F :=
  map_continuousMap_eq (F := fun ω ↦ (⟨f, f.continuous⟩ : C(E, E)).comp (F ω))
    (hF.comp_linearIsometryEquiv f) hF

end TauCeti.Probability.IsPreBrownian
