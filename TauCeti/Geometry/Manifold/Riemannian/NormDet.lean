/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Topology.VectorBundle.Riemannian
import TauCeti.Analysis.InnerProductSpace.Gram.NormDet
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram

/-!
# Continuity of the norm determinant of a differential

Let `f : M → N` be a map between manifolds whose tangent spaces carry continuous Riemannian metrics.
The norm determinant `(mfderiv I J f x).toLinearMap.normDet` is the factor by which the differential
of `f` at `x` multiplies volumes of the dimension of `M`. It depends continuously on `x` where `f`
is `C¹`: on a coordinate frame `e` near a point, its square is the quotient of the Gram determinant
of `df (e i)` by that of `e i`. The dimensions of `M` and `N` may differ, and no orientation is
used.

## Main results

* `ContMDiffAt.continuousAt_normDet_mfderiv`, `ContMDiff.continuous_normDet_mfderiv`: continuity of
  the norm determinant of the differential of a `C¹` map, at a point and globally.
-/

public section

open Bundle Riemannian.Tensor
open scoped Manifold Topology

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
  {f : M → N}

/-- The norm determinant of the differential of `f` is continuous at each point where `f` is
`C¹`. -/
theorem ContMDiffAt.continuousAt_normDet_mfderiv {x₀ : M} (hf : ContMDiffAt I J 1 f x₀) :
    ContinuousAt (fun x ↦ (mfderiv I J f x).toLinearMap.normDet) x₀ := by
  have : IsManifold I (0 + 1) M := by simpa using ‹IsManifold I 1 M›
  let e (i : Fin (Module.finrank ℝ E)) (x : M) : TangentSpace I x := chartLocalFrame (I := I) x₀ i x
  have he (i) : ContinuousAt (fun x ↦ TotalSpace.mk' E x (e i x)) x₀ :=
    (contMDiffAt_chartLocalFrame (n := 0) x₀ i).continuousAt
  have hfe (i) : ContinuousAt (fun x ↦ TotalSpace.mk' F (f x) (mfderiv I J f x (e i x))) x₀ :=
    ContinuousAt.comp (g := tangentMap I J f) (f := fun x ↦ TotalSpace.mk' E x (e i x))
      (ContMDiffAt.continuousAt_tangentMap (x₀ := TotalSpace.mk' E x₀ (e i x₀)) hf le_rfl) (he i)
  have hdet : ContinuousAt (fun x ↦ (Matrix.gram ℝ fun i ↦ e i x).det) x₀ :=
    (continuous_id.matrix_det).continuousAt.comp (continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦
      (he i).inner_bundle (he j))
  have hdet' : ContinuousAt
      (fun x ↦ (Matrix.gram ℝ ((mfderiv I J f x).toLinearMap ∘ fun i ↦ e i x)).det) x₀ :=
    (continuous_id.matrix_det).continuousAt.comp (continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦
      (hfe i).inner_bundle (hfe j))
  have hpos {x : M} (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
      0 < (Matrix.gram ℝ fun i ↦ e i x).det := by
    have h : chartGramMatrix (I := I) x₀ x = Matrix.gram ℝ fun i ↦ e i x := by
      ext i j
      rw [chartGramMatrix_apply, Matrix.gram_apply]
    exact h ▸ chartGramMatrix_det_pos x₀ hx
  have hx₀ := FiberBundle.mem_baseSet_trivializationAt' (F := E) (E := TangentSpace I) x₀
  refine ((hdet'.div hdet (hpos hx₀).ne').sqrt).congr ?_
  filter_upwards [(trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds hx₀] with x hx
  have h := (mfderiv I J f x).toLinearMap.det_gram_comp_eq_normDet_sq_mul (fun i ↦ e i x)
    (Fintype.card_fin _).symm
  simp only [Pi.div_apply, h, RCLike.ofReal_real_eq_id, id_eq,
    mul_div_cancel_right₀ _ (hpos hx).ne', Real.sqrt_sq (LinearMap.normDet_nonneg _)]

/-- The norm determinant of the differential of a `C¹` map is continuous. -/
theorem ContMDiff.continuous_normDet_mfderiv (hf : ContMDiff I J 1 f) :
    Continuous fun x ↦ (mfderiv I J f x).toLinearMap.normDet :=
  continuous_iff_continuousAt.2 fun x ↦ (hf x).continuousAt_normDet_mfderiv
