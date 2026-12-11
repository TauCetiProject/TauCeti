/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import TauCeti.Geometry.Manifold.Flow.Basic
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Geometry.Manifold.Flow.Variational
import TauCeti.Geometry.Manifold.IntegralCurve.Maximal.ClosedInterval
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Lie brackets along maximal flows

Pulling back a vector field by the time maps of an autonomous flow gives a curve in the
tangent space at the initial point. Its derivative is the pullback of the Lie bracket.
In an extended chart at the current orbit point, the pullback acts by the inverse of the
spatial Jacobian of the charted flow. The chartwise variational equation gives the
derivative of that Jacobian. A vanishing bracket along an orbit segment makes the pullback
constant there. This gives commutation on a rectangle of times on which the flows are defined.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2013,
  Theorems 9.38 and 9.44.
* `TauCeti.hasDerivAt_pullback_flowOfLipschitz` for the inverse-Jacobian computation
  on a Banach space.
-/

public section

open Function Set VectorField Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  {V W : (x : M) → TangentSpace I x}
  (hV : CMDiff 1 (fun y ↦ (⟨y, V y⟩ : TangentBundle I M)))

variable {x z : M} {t : ℝ}

include hV

/-- Inverse-chart coordinates for the pullback by an autonomous flow time map. -/
private theorem inverse_mfderiv_extChartAt_comp_flowOf_apply
    (ht : (t, x) ∈ flowDomain V) (hz : flowOf V t x ∈ (extChartAt I z).source)
    (U : (y : M) → TangentSpace I y) :
    (mfderiv I 𝓘(ℝ, E) (extChartAt I z ∘ flowOf V t) x).inverse
      (mpullbackWithin 𝓘(ℝ, E) I (extChartAt I z).symm U (range I)
        (extChartAt I z (flowOf V t x))) =
      mpullback I I (flowOf V t) U x := by
  have he := isInvertible_mfderiv_extChartAt (I := I) hz
  have hcoord := mpullback_extChartAt_symm_apply_eq_mfderiv U hz (by simp [I.range_eq_univ])
  rw [I.range_eq_univ, mpullbackWithin_univ, hcoord,
    mfderiv_comp x (mdifferentiableAt_extChartAt (by simpa using hz))
      (mdifferentiableAt_flowOf_apply hV ht),
    he.inverse_comp_apply_of_left, he.inverse_apply_self, mpullback_apply]

/-- At every time in the maximal flow domain, the derivative of the pullback of a vector field
by the flow is the pullback of its Lie bracket with the generating field. The pulled-back field
need only be differentiable at the orbit point. -/
theorem hasDerivAt_mpullback_vectorField_flowOf (ht : (t, x) ∈ flowDomain V)
    (hW : MDiffAt (T% W) (flowOf V t x)) :
    HasDerivAt (F := E) (fun u ↦ mpullback I I (flowOf V u) W x)
      (mpullback I I (flowOf V t) (mlieBracket I V W) x) t := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 2 M)
  let y := flowOf V t x
  let e := extChartAt I y
  let A : ℝ → E →L[ℝ] E := fun u ↦ mfderiv I 𝓘(ℝ, E) (e ∘ flowOf V u) x
  let v : E → E := mpullbackWithin 𝓘(ℝ, E) I e.symm V (range I)
  let w : E → E := mpullbackWithin 𝓘(ℝ, E) I e.symm W (range I)
  have hy : y ∈ e.source := mem_extChartAt_source y
  have he := isInvertible_mfderiv_extChartAt (I := I) hy
  have hA : (A t).IsInvertible := by
    dsimp only [A]
    have hchart := mdifferentiableAt_extChartAt (I := I) (x := y)
      (by simpa only [e, extChartAt_source] using hy)
    rw [mfderiv_comp x hchart (mdifferentiableAt_flowOf_apply hV ht)]
    let J : E →L[ℝ] E := mfderiv I I (flowOf V t) x
    have hJi : J.IsInvertible :=
      ContinuousLinearMap.isInvertible_iff_bijective.2 (bijective_mfderiv_flowOf hV ht)
    exact he.comp hJi
  have hcurve := (isMIntegralCurveAt_flowOf hV ht).hasMFDerivAt
  have hwDiff : DifferentiableAt ℝ w (e y) :=
    hW.differentiableAt_mpullbackWithin_extChartAt_symm
  have hw : HasDerivAt (fun u ↦ w (e (flowOf V u x)))
      (fderiv ℝ w (e y) (v (e y))) t := by
    exact hwDiff.hasFDerivAt.comp_hasDerivAt t
      (hcurve.hasDerivAt_extChartAt_comp_mpullbackWithin hy)
  have hA' : HasDerivAt A ((fderiv ℝ v (e y)).comp (A t)) t :=
    hasDerivAt_mfderiv_extChartAt_comp_flowOf hV ht hy
  have h := hA'.clm_inverse_apply_of_completeSpace hA hw
  have hbr : lieBracket ℝ v w (e y) =
      mfderiv I 𝓘(ℝ, E) e y (mlieBracket I V W y) := by
    have hflat : lieBracketWithin ℝ v w (range I) (e y) =
        mfderiv I 𝓘(ℝ, E) e y (mlieBracket I V W y) :=
      lieBracketWithin_mpullbackWithin_extChartAt_symm_eq_mfderiv hy
        ((hV y).mdifferentiableAt one_ne_zero) hW
    simpa only [I.range_eq_univ, lieBracketWithin_univ] using hflat
  have hcoord : mpullbackWithin 𝓘(ℝ, E) I e.symm (mlieBracket I V W) (range I) (e y) =
      lieBracket ℝ v w (e y) := by
    rw [hbr]
    simpa only [← mpullbackWithin_univ, ← I.range_eq_univ] using
      mpullback_extChartAt_symm_apply_eq_mfderiv _ hy (by simp [I.range_eq_univ])
  have hdom := (isOpen_flowDomain hV).mem_nhds ht
  have hsrc := hcurve.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source y).mem_nhds hy)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · have hd : ∀ᶠ u in 𝓝 t, (u, x) ∈ flowDomain V :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hdom
    filter_upwards [hd, hsrc] with u hu hus
    exact (inverse_mfderiv_extChartAt_comp_flowOf_apply hV hu hus W).symm
  · rw [ContinuousLinearMap.comp_apply, hA.self_apply_inverse, ← map_sub, ← lieBracket, ← hcoord]
    exact inverse_mfderiv_extChartAt_comp_flowOf_apply hV ht hy (mlieBracket I V W)

/-- If the bracket vanishes along an orbit segment, the differential of the time map carries
the second field at the initial point to the second field at the endpoint. -/
theorem mfderiv_flowOf_apply_of_mlieBracket_eq_zero (ht : (t, x) ∈ flowDomain V)
    (hW : ∀ u ∈ uIcc 0 t, MDiffAt (T% W) (flowOf V u x))
    (hbr : ∀ u ∈ uIcc 0 t, mlieBracket I V W (flowOf V u x) = 0) :
    mfderiv I I (flowOf V t) x (W x) = W (flowOf V t x) := by
  let P : ℝ → E := fun u ↦ mpullback I I (flowOf V u) W x
  have hP : ∀ u ∈ uIcc 0 t, HasDerivWithinAt P 0 (uIcc 0 t) u := by
    intro u hu
    have h := hasDerivAt_mpullback_vectorField_flowOf hV
      (uIcc_subset_setOf_mem_flowDomain ht hu) (hW u hu)
    rw [mpullback_apply, hbr u hu, map_zero] at h
    exact h.hasDerivWithinAt
  have hconst := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 0) hP (fun _ _ ↦ by simp) left_mem_uIcc right_mem_uIcc
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hconst
  have hzero : P 0 = W x := by
    have hId : flowOf V 0 = id := funext (flowOf_zero V)
    simp only [P, hId, mpullback_id]
    rfl
  let J : E →L[ℝ] E := mfderiv I I (flowOf V t) x
  have hJ : J.IsInvertible :=
    ContinuousLinearMap.isInvertible_iff_bijective.2 (bijective_mfderiv_flowOf hV ht)
  exact (hJ.inverse_apply_eq.mp (hconst.trans hzero)).symm

/-- **Commutation of maximal flows on a rectangle of times.** Suppose the flow of `W`
through `x` is defined up to `t` and each point of that orbit segment admits the flow of
`V` up to `s`. If the bracket vanishes on the resulting rectangle of orbit points, the flow of
`W` from `flowOf V s x` exists up to `t` and the two composites agree. The times may be positive,
negative or zero. -/
theorem flowOf_flowOf_comm_of_mlieBracket_eq_zero
    (hW : CMDiff 1 (fun y ↦ (⟨y, W y⟩ : TangentBundle I M)))
    {s : ℝ} (ht : (t, x) ∈ flowDomain W)
    (hs : ∀ u ∈ uIcc 0 t, (s, flowOf W u x) ∈ flowDomain V)
    (hbr : ∀ u ∈ uIcc 0 t, ∀ v ∈ uIcc 0 s,
      mlieBracket I V W (flowOf V v (flowOf W u x)) = 0) :
    (t, flowOf V s x) ∈ flowDomain W ∧
      flowOf V s (flowOf W t x) = flowOf W t (flowOf V s x) := by
  have hγ : IsMIntegralCurveOn (flowOf V s ∘ fun u ↦ flowOf W u x) W (uIcc 0 t) :=
    ((isMIntegralCurveOn_flowOf hW x).mono (uIcc_subset_setOf_mem_flowDomain ht)).map_of_mfderiv_eq
      (fun u hu ↦ mdifferentiableAt_flowOf_apply hV (hs u hu))
      (fun u hu ↦ mfderiv_flowOf_apply_of_mlieBracket_eq_zero hV (hs u hu)
        (fun _ _ ↦ (hW _).mdifferentiableAt one_ne_zero) (hbr u hu))
  obtain ⟨hdom, heq⟩ := hγ.uIcc_subset_maximalIntegralCurveInterval_and_eqOn hW
  have hstart : (flowOf V s ∘ fun u ↦ flowOf W u x) 0 = flowOf V s x := by
    rw [comp_apply, flowOf_zero]
  rw [hstart] at hdom heq
  exact ⟨mem_flowDomain.mpr (hdom right_mem_uIcc),
    by simpa only [comp_apply, flowOf_apply] using (heq right_mem_uIcc).symm⟩

end TauCeti

end
