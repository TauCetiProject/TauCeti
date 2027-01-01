/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Hypersurface.FutureUnitNormal
public import TauCeti.Geometry.Manifold.Lorentzian.Model.Minkowski
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Hyperboloid
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Spacelike hypersurfaces of Minkowski space

Let `E` be a finite-dimensional real inner product space, and let Minkowski space `ℝ × E` have the
time orientation `[∂_t]`.

* The time slice `{t = 0}`, parametrized by `x ↦ (0, x)`, is a spacelike hypersurface. Its future
  unit normal is `∂_t = (1, 0)` and its induced Riemannian metric is the flat metric of `E`.
* The future unit hyperboloid `{t = √(1 + ‖x‖²)}`, parametrized by
  `TauCeti.Hyperboloid.parametrization`, is a spacelike hypersurface. Its future unit normal is the
  position vector and its induced Riemannian metric is the hyperbolic metric
  `TauCeti.Manifold.hyperboloidGraphMetric`.

For contrast, the time axis `t ↦ (t, 0)` is a timelike immersion.
-/

public section

open Function Module
open scoped ContDiff Manifold

namespace TauCeti.Manifold.MinkowskiHypersurface

open LorentzianMetric LorentzianMetric.TimeOrientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ∞ω}

/-- A map into `ℝ × E` whose derivative is the identity in the second component has injective
differential. -/
private theorem injective_mfderiv_of_hasFDerivAt {F : E → ℝ × E} {L : E →L[ℝ] ℝ × E} {x : E}
    (hF : HasFDerivAt F L x) (hL : ∀ v, (L v).2 = v) :
    Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) F x) := by
  rw [hF.hasMFDerivAt.mfderiv]
  exact LeftInverse.injective (g := (Prod.snd : ℝ × E → E)) hL

/-- The derivative of `x ↦ (0, x)`. -/
private theorem hasFDerivAt_slice (x : E) :
    HasFDerivAt (fun y : E ↦ ((0, y) : ℝ × E)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
  (ContinuousLinearMap.inr ℝ ℝ E).hasFDerivAt

/-- The parametrization `x ↦ (0, x)` of the time slice is smooth. -/
theorem contMDiff_slice {m : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) m fun x : E ↦ ((0, x) : ℝ × E) :=
  contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id)

/-- The parametrization of the future unit hyperboloid is smooth. -/
theorem contMDiff_hyperboloid {m : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) m fun x : E ↦ (Hyperboloid.parametrization x : ℝ × E) :=
  contMDiff_iff_contDiff.2 Hyperboloid.contDiff_parametrization

private theorem injective_mfderiv_slice (x : E) :
    Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) (fun x : E ↦ ((0, x) : ℝ × E)) x) :=
  injective_mfderiv_of_hasFDerivAt (hasFDerivAt_slice x) fun v ↦ by simp

private theorem injective_mfderiv_hyperboloid (x : E) :
    Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E)
      (fun x : E ↦ (Hyperboloid.parametrization x : ℝ × E)) x) :=
  injective_mfderiv_of_hasFDerivAt (Hyperboloid.hasFDerivAt_parametrization x) fun v ↦ by simp

variable [FiniteDimensional ℝ E]

variable (E) in
private theorem finrank_add_one : finrank ℝ E + 1 = finrank ℝ (ℝ × E) := by
  rw [finrank_prod, finrank_self, add_comm]

/-- Normal vectors of a map into Minkowski space, in terms of its Fréchet derivative. -/
private theorem mem_orthogonalNormalSpace_of_hasFDerivAt {F : E → ℝ × E} {L : E →L[ℝ] ℝ × E}
    {x : E} (hF : HasFDerivAt F L x) {n : ℝ × E} (hn : ∀ v, minkowskiForm E n (L v) = 0) :
    (n : TangentSpace 𝓘(ℝ, ℝ × E) (F x)) ∈
      (minkowskiMetric E k).val.orthogonalNormalSpace 𝓘(ℝ, E) F x := by
  refine ContMDiffNondegenerateMetric.mem_orthogonalNormalSpace_iff.2 fun v ↦ ?_
  rw [hF.hasMFDerivAt.mfderiv, val_apply]
  exact (minkowskiMetric_apply _ _ _).trans (hn v)

/-! ### The time slice -/

private theorem normal_slice (x : E) :
    (((1, 0) : ℝ × E) : TangentSpace 𝓘(ℝ, ℝ × E) ((0, x) : ℝ × E)) ∈
      (minkowskiMetric E k).val.orthogonalNormalSpace 𝓘(ℝ, E) (fun x : E ↦ ((0, x) : ℝ × E)) x :=
  mem_orthogonalNormalSpace_of_hasFDerivAt (hasFDerivAt_slice x) fun v ↦ by simp

/-- **The time slice** `{t = 0}` of Minkowski space is a spacelike hypersurface. -/
theorem isSpacelikeImmersion_slice :
    (minkowskiMetric E k).IsSpacelikeImmersion 𝓘(ℝ, E) fun x : E ↦ ((0, x) : ℝ × E) where
  isImmersion :=
    (contMDiff_slice (m := 1)).isImmersion_of_injective_mfderiv le_rfl injective_mfderiv_slice
  isSpacelikeAt x := isSpacelikeAt_iff_exists_isTimelike.2
    ⟨_, normal_slice x, isTimelike_minkowskiMetric_one_zero _⟩

/-- The future unit normal of the time slice `{t = 0}` is `∂_t = (1, 0)`. -/
theorem futureUnitNormal_slice (x : E) :
    (minkowskiTimeOrientation E k).futureUnitNormal 𝓘(ℝ, E) (fun x : E ↦ ((0, x) : ℝ × E)) x =
      ((1, 0) : ℝ × E) :=
  (eq_futureUnitNormal (finrank_add_one E) (injective_mfderiv_slice x) (normal_slice x)
    ((isFutureTimelike_minkowskiTimeOrientation_iff (p := (0, x)) (1, 0)).2 (by simp))
    ((minkowskiMetric_apply_eq_inner (0, x) (1, 0) (1, 0)).trans (by simp))).symm

/-- The Riemannian metric induced on the time slice `{t = 0}` is the flat metric of `E`. -/
theorem inducedRiemannianMetric_slice :
    (isSpacelikeImmersion_slice (E := E)).inducedRiemannianMetric (k := k) (m := k + 1)
      contMDiff_slice le_rfl le_rfl = (riemannianMetricVectorSpace E).ofLE le_top := by
  refine Bundle.ContMDiffRiemannianMetric.ext fun x v w ↦ ?_
  rw [IsSpacelikeImmersion.inducedRiemannianMetric_inner,
    (hasFDerivAt_slice x).hasMFDerivAt.mfderiv,
    Bundle.ContMDiffRiemannianMetric.ofLE_inner, riemannianMetricVectorSpace_inner]
  -- `simp` runs on vectors of `E`, and the result is read at the tangent vectors `v` and `w`.
  have key (a b : E) : minkowskiForm E (0, a) (0, b) = inner ℝ a b := by simp
  exact (minkowskiMetric_apply _ _ _).trans (key v w)

/-! ### The future unit hyperboloid -/

private theorem normal_hyperboloid (x : E) :
    ((Hyperboloid.parametrization x : ℝ × E) :
        TangentSpace 𝓘(ℝ, ℝ × E) (Hyperboloid.parametrization x : ℝ × E)) ∈
      (minkowskiMetric E k).val.orthogonalNormalSpace 𝓘(ℝ, E)
        (fun x : E ↦ (Hyperboloid.parametrization x : ℝ × E)) x :=
  mem_orthogonalNormalSpace_of_hasFDerivAt (Hyperboloid.hasFDerivAt_parametrization x) fun v ↦ by
    rw [← toBilinForm_lorentzForm, ContinuousLinearMap.toBilinForm_apply]
    exact Hyperboloid.lorentzForm_eq_zero_of_mem_tangent _ (Hyperboloid.tangentLift_mem _ v)

/-- The position vector of the future unit hyperboloid is future-directed timelike. -/
private theorem isFutureTimelike_hyperboloid (x : E) :
    (minkowskiTimeOrientation E k).IsFutureTimelike (x := (Hyperboloid.parametrization x : ℝ × E))
      (Hyperboloid.parametrization x : ℝ × E) := by
  refine (isFutureTimelike_minkowskiTimeOrientation_iff _).2 ?_
  rw [Hyperboloid.coe_parametrization]
  exact Real.lt_sqrt_of_sq_lt (by linarith)

/-- **The future unit hyperboloid** of Minkowski space is a spacelike hypersurface. -/
theorem isSpacelikeImmersion_hyperboloid :
    (minkowskiMetric E k).IsSpacelikeImmersion 𝓘(ℝ, E)
      fun x : E ↦ (Hyperboloid.parametrization x : ℝ × E) where
  isImmersion :=
    (contMDiff_hyperboloid (m := 1)).isImmersion_of_injective_mfderiv le_rfl
      injective_mfderiv_hyperboloid
  isSpacelikeAt x := isSpacelikeAt_iff_exists_isTimelike.2
    ⟨_, normal_hyperboloid x, (isFutureTimelike_hyperboloid x).isTimelike⟩

/-- **The future unit normal of the future unit hyperboloid is the position vector.** -/
theorem futureUnitNormal_hyperboloid (x : E) :
    (minkowskiTimeOrientation E k).futureUnitNormal 𝓘(ℝ, E)
      (fun x : E ↦ (Hyperboloid.parametrization x : ℝ × E)) x =
        (Hyperboloid.parametrization x : ℝ × E) :=
  (eq_futureUnitNormal (finrank_add_one E) (injective_mfderiv_hyperboloid x) (normal_hyperboloid x)
    (isFutureTimelike_hyperboloid x) ((minkowskiMetric_apply _ _ _).trans
      (Hyperboloid.minkowskiForm_self_eq_neg_one _))).symm

/-- The Riemannian metric induced on the future unit hyperboloid is the hyperbolic metric. -/
theorem inducedRiemannianMetric_hyperboloid :
    (isSpacelikeImmersion_hyperboloid (E := E)).inducedRiemannianMetric (k := k) (m := k + 1)
      contMDiff_hyperboloid le_rfl le_rfl = hyperboloidGraphMetric E k := by
  refine Bundle.ContMDiffRiemannianMetric.ext fun x v w ↦ ?_
  rw [IsSpacelikeImmersion.inducedRiemannianMetric_inner,
    hyperboloidGraphMetric_inner_eq_lorentzForm,
    minkowskiMetric_apply, ← toBilinForm_lorentzForm, mfderiv_eq_fderiv]
  -- `key` is stated for vectors of `ℝ × E`, and is read at the images of `v` and `w` through the
  -- identity maps `NormedSpace.fromTangentSpace`.
  have key (a b : ℝ × E) : lorentzForm.toBilinForm a b = lorentzForm a b :=
    ContinuousLinearMap.toBilinForm_apply _ a b
  exact key _ _

/-! ### The time axis -/

/-- **The time axis** `t ↦ (t, 0)` of Minkowski space is a timelike immersion. -/
theorem isTimelikeImmersion_timeAxis :
    (minkowskiMetric E k).IsTimelikeImmersion 𝓘(ℝ) fun t : ℝ ↦ ((t, 0) : ℝ × E) := by
  have hderiv (t : ℝ) : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × E) (fun t : ℝ ↦ ((t, 0) : ℝ × E)) t =
      ContinuousLinearMap.inl ℝ ℝ E :=
    (ContinuousLinearMap.inl ℝ ℝ E).hasFDerivAt.hasMFDerivAt.mfderiv
  -- `hinj` and `hone` are stated for plain vectors, and are read below at tangent vectors.
  have hinj : Injective (ContinuousLinearMap.inl ℝ ℝ E) := fun a b h ↦ by simpa using h
  have hone : ContinuousLinearMap.inl ℝ ℝ E 1 = (1, 0) := ContinuousLinearMap.inl_apply ..
  refine ⟨ContMDiff.isImmersion_of_injective_mfderiv (n := 1)
    (contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const)) le_rfl fun t ↦ ?_,
    fun t ↦ isTimelikeAt_iff.2 ⟨(1 : ℝ), ?_⟩⟩
  · rw [hderiv]
    exact hinj
  · rw [hderiv]
    exact hone ▸ isTimelike_minkowskiMetric_one_zero _

end TauCeti.Manifold.MinkowskiHypersurface
