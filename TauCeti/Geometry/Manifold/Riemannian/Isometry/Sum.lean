/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Sum.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Sum
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Curvature of a disjoint union of Riemannian manifolds

Let `g₁` and `g₂` be smooth Riemannian metrics on manifolds `M` and `M'` modelled on the same
space, and let `g₁ ⊔ g₂` be the metric on the disjoint union `M ⊕ M'` which is `g₁` on `M` and `g₂`
on `M'` (`Bundle.ContMDiffRiemannianMetric.sumTangentSpace`). The inclusions of `M` and `M'` into
`M ⊕ M'` are local Riemannian isometries, so every curvature quantity of `g₁ ⊔ g₂` at a point of a
summand is that of the metric of the summand. In particular the scalar curvature of `g₁ ⊔ g₂` is
`Scal(g₁)` on `M` and `Scal(g₂)` on `M'`.

## Main results

* `Bundle.ContMDiffRiemannianMetric.isLocalRiemannianIsometry_sumInl` and
  `Bundle.ContMDiffRiemannianMetric.isLocalRiemannianIsometry_sumInr`: the inclusions of the
  summands are local Riemannian isometries.
* `TauCeti.isLocalRiemannianIsometry_sumInl` and `TauCeti.isLocalRiemannianIsometry_sumInr`: the
  same for the metric `Bundle.instRiemannianBundleSum` of the disjoint union of two Riemannian
  manifolds.
* `Bundle.ContMDiffRiemannianMetric.scalarCurvature_sumTangentSpace_inl` and
  `Bundle.ContMDiffRiemannianMetric.scalarCurvature_sumTangentSpace_inr`: the scalar curvature of
  the disjoint union metric on each summand is that of the metric of the summand.
* `Bundle.ContMDiffRiemannianMetric.ricciTensor_sumTangentSpace_inl` and
  `Bundle.ContMDiffRiemannianMetric.ricciTensor_sumTangentSpace_inr`: the Ricci tensor of the
  disjoint union metric on each summand is that of the metric of the summand.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 2
  (local isometries) and Proposition 7.6 (naturality of the curvature tensor).
-/

public section

open Bundle Manifold
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun x : M' ↦ TangentSpace I x)]

/-- For Riemannian manifolds `M` and `M'`, the inclusion of `M` into the Riemannian manifold
`M ⊕ M'` (`Bundle.instRiemannianBundleSum`) is a local Riemannian isometry. -/
theorem isLocalRiemannianIsometry_sumInl :
    IsLocalRiemannianIsometry I I (Sum.inl : M → M ⊕ M') where
  contMDiff := ContMDiff.inl
  isInvertible_mfderiv := isInvertible_mfderiv_sumInl
  inner_mfderiv x v w := by
    rw [mfderiv_sumInl (p := Sum.inl x), RiemannianMetric.inner_riemannianBundle (Sum.inl x),
      riemannianBundle_g_inner_sum_inl, RiemannianMetric.inner_riemannianBundle x]
    -- The differential of the inclusion is the identity of the model space `E`. `mfderiv_sumInl`
    -- gives it as the identity of a tangent space of `M ⊕ M'` applied to tangent vectors of `M`,
    -- a goal that is not type-correct at reducible transparency, so no `id_apply` rewrite fires.
    rfl

/-- For Riemannian manifolds `M` and `M'`, the inclusion of `M'` into the Riemannian manifold
`M ⊕ M'` (`Bundle.instRiemannianBundleSum`) is a local Riemannian isometry. -/
theorem isLocalRiemannianIsometry_sumInr :
    IsLocalRiemannianIsometry I I (Sum.inr : M' → M ⊕ M') where
  contMDiff := ContMDiff.inr
  isInvertible_mfderiv := isInvertible_mfderiv_sumInr
  inner_mfderiv y v w := by
    rw [mfderiv_sumInr (M := M) (q' := y), RiemannianMetric.inner_riemannianBundle (Sum.inr y),
      riemannianBundle_g_inner_sum_inr, RiemannianMetric.inner_riemannianBundle y]
    -- The differential of the inclusion is the identity of the model space `E`. `mfderiv_sumInr`
    -- gives it as the identity of a tangent space of `M ⊕ M'` applied to tangent vectors of `M'`,
    -- a goal that is not type-correct at reducible transparency, so no `id_apply` rewrite fires.
    rfl

end TauCeti

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']

section LocalIsometry

variable [IsManifold I 1 M] [IsManifold I 1 M'] {n : ℕ∞ω}
  (g₁ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
  (g₂ : ContMDiffRiemannianMetric I n E (fun x : M' ↦ TangentSpace I x))

/-- The inclusion of `M` into `M ⊕ M'` is a local Riemannian isometry from `g₁` to the disjoint
union of `g₁` and `g₂`. -/
theorem isLocalRiemannianIsometry_sumInl :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
    letI : RiemannianBundle (fun p : M ⊕ M' ↦ TangentSpace I p) :=
      ⟨(g₁.sumTangentSpace g₂).toRiemannianMetric⟩
    TauCeti.IsLocalRiemannianIsometry I I (Sum.inl : M → M ⊕ M') := by
  rw [toRiemannianMetric_sumTangentSpace]
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun x : M' ↦ TangentSpace I x) := ⟨g₂.toRiemannianMetric⟩
  -- With these summand metrics, `instRiemannianBundleSum` is by definition
  -- `⟨g₁.toRiemannianMetric.sumTangentSpace g₂.toRiemannianMetric⟩`, the metric of the goal.
  exact TauCeti.isLocalRiemannianIsometry_sumInl

/-- The inclusion of `M'` into `M ⊕ M'` is a local Riemannian isometry from `g₂` to the disjoint
union of `g₁` and `g₂`. -/
theorem isLocalRiemannianIsometry_sumInr :
    letI : RiemannianBundle (fun x : M' ↦ TangentSpace I x) := ⟨g₂.toRiemannianMetric⟩
    letI : RiemannianBundle (fun p : M ⊕ M' ↦ TangentSpace I p) :=
      ⟨(g₁.sumTangentSpace g₂).toRiemannianMetric⟩
    TauCeti.IsLocalRiemannianIsometry I I (Sum.inr : M' → M ⊕ M') := by
  rw [toRiemannianMetric_sumTangentSpace]
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun x : M' ↦ TangentSpace I x) := ⟨g₂.toRiemannianMetric⟩
  -- With these summand metrics, `instRiemannianBundleSum` is by definition
  -- `⟨g₁.toRiemannianMetric.sumTangentSpace g₂.toRiemannianMetric⟩`, the metric of the goal.
  exact TauCeti.isLocalRiemannianIsometry_sumInr

end LocalIsometry

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [T2Space M'] [IsManifold I ∞ M']
  (g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
  (g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M' ↦ TangentSpace I x))

/-- The Ricci tensor of the disjoint union of metrics `g₁` and `g₂` at a point of `M` is the Ricci
tensor of `g₁` there. -/
@[simp]
theorem ricciTensor_sumTangentSpace_inl (x : M) (u v : TangentSpace I x) :
    (g₁.sumTangentSpace g₂).ricciTensor (Sum.inl x) u v = g₁.ricciTensor x u v := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : M' ↦ TangentSpace I y) := ⟨g₂.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun p : M ⊕ M' ↦ TangentSpace I p) :=
    ⟨(g₁.sumTangentSpace g₂).toRiemannianMetric⟩
  simp only [ricciTensor_def]
  have h := (g₁.isLocalRiemannianIsometry_sumInl g₂).ricciTensor_mfderiv x u v
  -- The tangent spaces of `M` at `x` and of `M ⊕ M'` at `Sum.inl x` are both definitionally the
  -- model space `E`, so the identity differential of `Sum.inl` acts as the identity.
  have hinl (w : TangentSpace I x) :
      mfderiv I I (Sum.inl : M → M ⊕ M') x w = w := by
    rw [mfderiv_sumInl (p := Sum.inl x)]
    rfl
  rw [hinl u, hinl v] at h
  exact h

/-- The Ricci tensor of the disjoint union of metrics `g₁` and `g₂` at a point of `M'` is the
Ricci tensor of `g₂` there. -/
@[simp]
theorem ricciTensor_sumTangentSpace_inr (y : M') (u v : TangentSpace I y) :
    (g₁.sumTangentSpace g₂).ricciTensor (Sum.inr y) u v = g₂.ricciTensor y u v := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : M' ↦ TangentSpace I y) := ⟨g₂.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun p : M ⊕ M' ↦ TangentSpace I p) :=
    ⟨(g₁.sumTangentSpace g₂).toRiemannianMetric⟩
  simp only [ricciTensor_def]
  have h := (g₁.isLocalRiemannianIsometry_sumInr g₂).ricciTensor_mfderiv y u v
  -- The tangent spaces of `M'` at `y` and of `M ⊕ M'` at `Sum.inr y` are both definitionally the
  -- model space `E`, so the identity differential of `Sum.inr` acts as the identity.
  have hinr (w : TangentSpace I y) :
      mfderiv I I (Sum.inr : M' → M ⊕ M') y w = w := by
    rw [mfderiv_sumInr (M := M) (q' := y)]
    rfl
  rw [hinr u, hinr v] at h
  exact h

/-- The scalar curvature of the disjoint union of metrics `g₁` and `g₂` at a point of `M` is the
scalar curvature of `g₁` there. -/
@[simp]
theorem scalarCurvature_sumTangentSpace_inl (x : M) :
    (g₁.sumTangentSpace g₂).scalarCurvature (Sum.inl x) = g₁.scalarCurvature x := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun p : M ⊕ M' ↦ TangentSpace I p) :=
    ⟨(g₁.sumTangentSpace g₂).toRiemannianMetric⟩
  rw [scalarCurvature_def, scalarCurvature_def,
    (g₁.isLocalRiemannianIsometry_sumInl g₂).scalarCurvature_map x]

/-- The scalar curvature of the disjoint union of metrics `g₁` and `g₂` at a point of `M'` is the
scalar curvature of `g₂` there. -/
@[simp]
theorem scalarCurvature_sumTangentSpace_inr (y : M') :
    (g₁.sumTangentSpace g₂).scalarCurvature (Sum.inr y) = g₂.scalarCurvature y := by
  let _ : RiemannianBundle (fun x : M' ↦ TangentSpace I x) := ⟨g₂.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun p : M ⊕ M' ↦ TangentSpace I p) :=
    ⟨(g₁.sumTangentSpace g₂).toRiemannianMetric⟩
  rw [scalarCurvature_def, scalarCurvature_def,
    (g₁.isLocalRiemannianIsometry_sumInr g₂).scalarCurvature_map y]

end Bundle.ContMDiffRiemannianMetric
