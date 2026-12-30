/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Null.Corner
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.ModelSpace
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# An optical function that is not regular on the stratum of a corner

On the quadrant `[0, ∞)²` with the metric `-dx² + dy²` the function `u = x + y` satisfies `du ≠ 0`
and the eikonal equation `g⁻¹(du, du) = 0` everywhere, corner included. Its level `{u = 0}` is the
corner alone, not a hypersurface.

So for an optical function `du ≠ 0` does not imply the hypothesis of
`IsOpticalFunctionOn.isSubmersionAtOfComplement_of_isRegularPoint_depthStratum`: the stratum of the
corner is a point, on which `du` is not surjective. The conclusion of that theorem is not refuted
here. It does hold for `u`, which is linear: Mathlib's notion of a submersion does not see the faces
of the quadrant.

The null normal `-grad u = (1, -1)` is transverse to the faces of the quadrant, and no integral
curve of it passes through a point with `x = 0` in both directions of time. So in
`IsOpticalFunctionOn.exists_contMDiffOn_localFlow_of_range_eq` the tangency of `-grad u` to the
faces cannot be omitted.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold.QuadrantExample

/-- The bilinear form `-dx² + dy²` on the plane. -/
def form : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  let x (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (x 1) (x 1) -
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (x 0) (x 0)

@[simp]
theorem form_apply (v w : EuclideanSpace ℝ (Fin 2)) : form v w = v 1 * w 1 - v 0 * w 0 := by
  simp [form]

theorem isSymm_form : form.toBilinForm.IsSymm :=
  ⟨fun v w ↦ by simp [mul_comm]⟩

theorem nondegenerate_form : form.toBilinForm.Nondegenerate := by
  refine isSymm_form.isRefl.nondegenerate_iff_separatingLeft.2 fun v hv ↦ ?_
  ext i
  fin_cases i
  · simpa using hv (EuclideanSpace.single 0 1)
  · simpa using hv (EuclideanSpace.single 1 1)

/-- The metric `-dx² + dy²` on the quadrant. -/
def metric : ContMDiffNondegenerateMetric (I := 𝓡c 2) (M := EuclideanQuadrant 2) ∞ :=
  .const form isSymm_form nondegenerate_form

@[simp]
theorem metric_apply (p : EuclideanQuadrant 2) (v w : EuclideanSpace ℝ (Fin 2)) :
    metric p v w = v 1 * w 1 - v 0 * w 0 :=
  (ContMDiffNondegenerateMetric.const_apply ..).trans (form_apply v w)

/-- The differential of the restriction of a linear form on the plane to the quadrant is the linear
form itself, at every point, corner included. -/
private theorem hasMFDerivAt_clm_comp_val (l : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (p : EuclideanQuadrant 2) :
    HasMFDerivAt (𝓡c 2) 𝓘(ℝ) (fun q : EuclideanQuadrant 2 ↦ l q.val) p l := by
  have h := (l.hasMFDerivAt.comp p (𝓡c 2).hasMFDerivAt).congr_mfderiv
    (ContinuousLinearMap.comp_id l)
  simpa only [Function.comp_def, modelWithCornersEuclideanQuadrant_apply] using h

/-- `hasMFDerivAt_clm_comp_val`, for the differential as a covector. -/
private theorem mvfderiv_clm_comp_val (l : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (p : EuclideanQuadrant 2) (v : EuclideanSpace ℝ (Fin 2)) :
    mvfderiv (𝓡c 2) (fun q : EuclideanQuadrant 2 ↦ l q.val) p v = l v :=
  -- The tangent spaces of the quadrant at `p` and of `ℝ` at `l p` are by definition the model
  -- spaces, and `fromTangentSpace` is the identity. So `mfderiv` may be read as a linear form on
  -- the plane, which is what the type ascription on `L` does.
  (mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply (I := 𝓡c 2) _ p v).trans <|
    congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L v)
      (hasMFDerivAt_clm_comp_val l p).mfderiv

/-- The linear form `x + y` on the plane. -/
def sumForm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0 + EuclideanSpace.proj 1

@[simp]
theorem sumForm_apply (v : EuclideanSpace ℝ (Fin 2)) : sumForm v = v 0 + v 1 := by
  simp [sumForm]

/-- The function `u = x + y` on the quadrant. -/
def sumCoord (p : EuclideanQuadrant 2) : ℝ := sumForm p.val

theorem sumCoord_def (p : EuclideanQuadrant 2) : sumCoord p = p.val 0 + p.val 1 := by
  rw [sumCoord, sumForm_apply]

/-- The differential of `x + y` is `dx + dy` at every point, corner included. -/
theorem mvfderiv_sumCoord (p : EuclideanQuadrant 2) (v : EuclideanSpace ℝ (Fin 2)) :
    mvfderiv (𝓡c 2) sumCoord p v = v 0 + v 1 :=
  (mvfderiv_clm_comp_val sumForm p v).trans (sumForm_apply v)

/-- The metric gradient of `x + y` is the null vector `(-1, 1)`. -/
theorem gradient_sumCoord (p : EuclideanQuadrant 2) :
    metric.gradient sumCoord p = !₂[(-1 : ℝ), 1] :=
  ((metric.eq_gradient_iff).2 fun (w : EuclideanSpace ℝ (Fin 2)) ↦
    (metric_apply p _ w).trans <| .trans (by simp [add_comm]) (mvfderiv_sumCoord p w).symm).symm

/-- `x + y` is an optical function on the whole quadrant. -/
theorem isOpticalFunctionOn_sumCoord : metric.IsOpticalFunctionOn sumCoord univ where
  isOpen := isOpen_univ
  contMDiffOn := (sumForm.contMDiff.comp (𝓡c 2).contMDiff).contMDiffOn
  mvfderiv_ne_zero p _ h := by
    have h' : mvfderiv (𝓡c 2) sumCoord p !₂[(1 : ℝ), 0] = (0 : ℝ) := DFunLike.congr_fun h _
    simpa using (mvfderiv_sumCoord p !₂[(1 : ℝ), 0]).symm.trans h'
  eikonal p _ := by
    rw [gradient_sumCoord, metric_apply]
    simp

/-- The zero set of `x + y` on the quadrant is the corner. -/
theorem sumCoord_eq_zero_iff (p : EuclideanQuadrant 2) : sumCoord p = 0 ↔ p = 0 := by
  rw [sumCoord_def, add_eq_zero_iff_of_nonneg_left (p.property 0) (p.property 1)]
  refine ⟨fun h ↦ EuclideanQuadrant.ext _ _ ?_, by rintro rfl; exact ⟨rfl, rfl⟩⟩
  ext i
  fin_cases i
  exacts [h.1, h.2]

/-- The corner is a point of depth two. -/
theorem zero_mem_depthStratum_two : (0 : EuclideanQuadrant 2) ∈
    (𝓡c 2).depthStratum (EuclideanQuadrant 2) 2 := by
  rw [ModelWithCorners.mem_depthStratum, ModelWithCorners.depth_eq_card_filter_chartAt
    (x := 0) one_ne_zero (mem_chart_source _ _), chartAt_self_eq, Finset.filter_true_of_mem]
  · exact Finset.card_fin 2
  · exact fun _ _ ↦ rfl

/-- **Stratum surjectivity fails at the corner**: the corner is not a regular point of the
restriction of `x + y` to the stratum of depth two. -/
theorem not_isRegularPoint_sumCoord_depthStratum_two :
    ¬ IsRegularPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 - 2))) 𝓘(ℝ)
      (sumCoord ∘ (Subtype.val : (𝓡c 2).depthStratum (EuclideanQuadrant 2) 2 → EuclideanQuadrant 2))
      ⟨0, zero_mem_depthStratum_two⟩ := by
  have : Subsingleton (EuclideanSpace ℝ (Fin (2 - 2))) := by
    rw [Nat.sub_self]
    infer_instance
  exact not_isRegularPoint_of_subsingleton

/-- **There is no null generator through the face `x = 0` in both directions of time**: an integral
curve of `-grad (x + y) = (1, -1)` through a point with `x = 0` leaves the quadrant at once in
backward time. -/
theorem not_isMIntegralCurveOn_neg_gradient_sumCoord {γ : ℝ → EuclideanQuadrant 2}
    (h0 : (γ 0).val 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ¬ IsMIntegralCurveOn γ (fun p ↦ -metric.gradient sumCoord p) (Ioo (-ε) ε) := by
  intro hγ
  let x : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  -- The coordinate `x` has derivative `1` along the curve, but a minimum at time `0`.
  have hd := (hasDerivWithinAt_comp_curve (hasMFDerivAt_clm_comp_val x (γ 0)).mdifferentiableAt
    (hγ 0 ⟨neg_lt_zero.2 hε, hε⟩)).hasDerivAt (Ioo_mem_nhds (neg_lt_zero.2 hε) hε)
  have hmin : IsLocalMin ((fun p : EuclideanQuadrant 2 ↦ x p.val) ∘ γ) 0 := .of_forall fun t ↦ by
    simpa [x, h0] using (γ t).property 0
  have h : x (-!₂[(-1 : ℝ), 1]) = 0 := by
    rw [← gradient_sumCoord (γ 0)]
    exact (mvfderiv_clm_comp_val x (γ 0) _).symm.trans (hmin.hasDerivAt_eq_zero hd)
  simp [x] at h

end TauCeti.Manifold.QuadrantExample
