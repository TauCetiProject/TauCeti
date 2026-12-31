/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.AlternatingForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Analysis.InnerProductSpace.Comass
import TauCeti.Analysis.InnerProductSpace.Covector
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Wedge
import TauCeti.Geometry.Manifold.ContMDiff.Sqrt

/-!
# Regularity of the pointwise metric on differential forms

The Gram pairing of real differential forms has the regularity of the forms and the
Riemannian metric. This is a scalar function on the manifold, without an orientation
hypothesis. In particular, smooth forms have smooth pointwise squared lengths, as needed
for their geometric integral pairing.

The pairing is `TauCeti.alternatingFormInner` on the existing alternating tangent fibres.
On a manifold with a continuous Riemannian metric it is a continuous fibre metric on the bundle
of forms, `TauCeti.formMetric`; this is data, not an instance, so no new norm is installed on
those fibres.

## Main definitions

* `TauCeti.formMetric I M k`: the Gram inner product of `k`-forms as a continuous fibre metric.

## Main results

* `TauCeti.IsSmoothForm.contMDiff_alternatingFormInner`,
  `TauCeti.IsSmoothForm.continuous_alternatingFormInner`: the Gram pairing of `C^n` forms is `C^n`,
  and that of continuous forms is continuous for a continuous metric.
* `TauCeti.IsSmoothForm.continuous_norm_alternatingFormEquiv_symm_sq`,
  `TauCeti.IsSmoothForm.continuous_norm_alternatingFormEquiv_symm`: the pointwise squared norm and
  the pointwise norm of a continuous form, read as a field of `k`-vectors, are continuous for a
  continuous metric. The norm is bounded if the form vanishes off a compact set
  (`TauCeti.IsSmoothForm.exists_norm_alternatingFormEquiv_symm_le`).
* `TauCeti.IsSmoothForm.contMDiff_sqrt_alternatingFormInner_add`: the regularized norm
  `√(|α|² + ε)` of a `C^n` form is `C^n`.
* `TauCeti.continuous_alternatingFormInner_of_continuous`: for a continuous metric, the Gram
  pairing of continuous families of forms over a parameter space is continuous.
* `TauCeti.formMetric_eq_toContinuousRiemannianMetric`: for a `C^n` metric, `TauCeti.formMetric`
  is the `C^n` Riemannian metric `TauCeti.alternatingFormRiemannianMetric` on the bundle of forms.
* `TauCeti.IsSmoothForm.exists_bound_norm_of_isCompact`: for a continuous metric, the comass of a
  continuous form is bounded on compact sets.
* `TauCeti.SmoothForm.exists_forall_abs_apply_le`: on a compact manifold with a continuous metric, a
  smooth two-form `ν` satisfies `|ν(u, w)| ≤ C |u| |w|`.
* `TauCeti.RoughForm.norm_wedge_apply_le`: pointwise, the comass of `φ ∧ ψ` for a one-form `φ` is
  at most the product of the comasses.
* `TauCeti.RoughForm.norm_cast_apply`: transporting a form along an equality of degrees does not
  change its comass.
* `TauCeti.alternatingFormInner_tangentSpace_model`: on a real inner product space with its
  standard Riemannian metric, the Gram pairing of forms on a tangent space is that of forms on the
  space itself.
-/

public section

open Bundle
open scoped Manifold ContDiff NNReal

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {k : ℕ}

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
/-- Pointwise, the comass of the wedge of a one-form `φ` with a real form `ψ` is at most the
product of their comasses. -/
theorem RoughForm.norm_wedge_apply_le (φ : RoughForm I M ℝ 1) (ψ : RoughForm I M ℝ k) (x : M) :
    ‖φ.wedge ψ x‖ ≤ ‖φ x‖ * ‖ψ x‖ := by
  rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply', ← ContinuousAlternatingMap.wedge_def]
  exact ContinuousAlternatingMap.norm_wedge_le_norm_mul_norm _ _

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
/-- Transporting a form along an equality of degrees does not change its comass. -/
theorem RoughForm.norm_cast_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℕ}
    (h : a = b) (φ : RoughForm I M F a) (x : M) :
    ‖LinearEquiv.cast (R := ℝ) (M := fun q ↦ RoughForm I M F q) h φ x‖ = ‖φ x‖ := by
  subst h
  rfl

section Continuous

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

variable (I M k) in
/-- The Gram inner product `TauCeti.alternatingFormInner` of real `k`-forms on a manifold with a
continuous Riemannian metric, as a continuous fibre metric on the bundle of `k`-forms. -/
noncomputable def formMetric : ContinuousRiemannianMetric (E [⋀^Fin k]→L[ℝ] ℝ)
    (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :=
  haveI : IsManifold I (0 + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
  letI : ContMDiffVectorBundle 0 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  letI : IsContMDiffRiemannianBundle I 0 E (TangentSpace I : M → Type _) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  (alternatingFormRiemannianMetric E I (TangentSpace I : M → Type _) 0
    k).toContinuousRiemannianMetric

/-- The metric `TauCeti.formMetric` is the Gram inner product of forms. -/
@[simp]
theorem formMetric_inner (x : M) (v w : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    (formMetric I M k).inner x v w = alternatingFormInner (TangentSpace I x) k v w := by
  have : IsManifold I (0 + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
  have : ContMDiffVectorBundle 0 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : IsContMDiffRiemannianBundle I 0 E (TangentSpace I : M → Type _) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  exact alternatingFormRiemannianMetric_inner (I := I) (V := (TangentSpace I : M → Type _)) x v w

/-- The Gram pairing of two families of forms over the same base points, continuous as maps to the
total space of the bundle of `k`-forms, is continuous when the Riemannian metric is continuous. The
parameter space `X` is any topological space, so the families may depend jointly on a point of `M`
and on further parameters. -/
theorem continuous_alternatingFormInner_of_continuous {X : Type*} [TopologicalSpace X]
    {b : X → M} {α β : ∀ p, TangentSpace I (b p) [⋀^Fin k]→L[ℝ] ℝ}
    (hα : Continuous fun p ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (b p) (α p))
    (hβ : Continuous fun p ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (b p) (β p)) :
    Continuous fun p ↦ alternatingFormInner (TangentSpace I (b p)) k (α p) (β p) := by
  have hb : Continuous b := (FiberBundle.continuous_proj _ _).comp hα
  have h : Continuous fun p ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (b p)
      ((formMetric I M k).inner (b p) (α p) (β p)) :=
    ((formMetric I M k).continuous.comp hb).clm_bundle_apply₂ (F₁ := E [⋀^Fin k]→L[ℝ] ℝ)
      (F₂ := E [⋀^Fin k]→L[ℝ] ℝ) hα hβ
  exact (continuous_snd.comp ((Trivial.homeomorphProd M ℝ).continuous.comp h)).congr
    fun p ↦ formMetric_inner (b p) (α p) (β p)

end Continuous

variable {n : ℕ∞ω} [IsManifold I (n + 1) M]
  [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]

/-- The Gram pairing of `C^n` real forms on a manifold with a `C^n` Riemannian metric
is `C^n`, without requiring orientability. -/
theorem IsSmoothForm.contMDiff_alternatingFormInner {α β : RoughForm I M ℝ k}
    (hα : IsSmoothForm I n α) (hβ : IsSmoothForm I n β) :
    ContMDiff I 𝓘(ℝ) n
      (fun x ↦ alternatingFormInner (TangentSpace I x) k (α x) (β x)) := by
  let : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact hα.contMDiff.alternatingFormInner_bundle hβ.contMDiff

/-- The regularized norm `√(|α|² + ε)`, `ε > 0`, of a `C^n` real form on a manifold with a `C^n`
Riemannian metric is `C^n`, also at the zeros of the form. -/
theorem IsSmoothForm.contMDiff_sqrt_alternatingFormInner_add {α : RoughForm I M ℝ k}
    (hα : IsSmoothForm I n α) {ε : ℝ} (hε : 0 < ε) :
    ContMDiff I 𝓘(ℝ) n
      (fun x ↦ √(alternatingFormInner (TangentSpace I x) k (α x) (α x) + ε)) := by
  have h : ContMDiff I 𝓘(ℝ) n
      (fun x ↦ alternatingFormInner (TangentSpace I x) k (α x) (α x) + ε) := by
    simpa only [Pi.add_def] using
      (hα.contMDiff_alternatingFormInner hα).add (contMDiff_const (c := ε))
  exact h.sqrt fun x ↦ (add_pos_of_nonneg_of_pos (alternatingFormInner_self_nonneg _) hε).ne'

/-- For a `C^n` Riemannian metric, the continuous fibre metric `TauCeti.formMetric` on `k`-forms is
the underlying continuous metric of the `C^n` Riemannian metric
`TauCeti.alternatingFormRiemannianMetric` of the bundle of `k`-forms: both are the Gram inner
product. -/
theorem formMetric_eq_toContinuousRiemannianMetric
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    letI : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    formMetric I M k = (alternatingFormRiemannianMetric E I (TangentSpace I : M → Type _) n
      k).toContinuousRiemannianMetric := by
  let : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  ext x v w
  rw [formMetric_inner]
  exact (alternatingFormRiemannianMetric_inner (I := I) (n := n)
    (V := (TangentSpace I : M → Type _)) x v w).symm

/-- The Gram pairing of continuous real forms on a manifold with a continuous Riemannian metric is
continuous, without requiring orientability. -/
theorem IsSmoothForm.continuous_alternatingFormInner
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {α β : RoughForm I M ℝ k}
    (hα : IsSmoothForm I 0 α) (hβ : IsSmoothForm I 0 β) :
    Continuous fun x ↦ alternatingFormInner (TangentSpace I x) k (α x) (β x) := by
  have : IsManifold I ((0 : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  exact (hα.contMDiff_alternatingFormInner hβ).continuous

/-- The pointwise squared norm of a continuous real `k`-form, read as a field of `k`-vectors
through `TauCeti.alternatingFormEquiv`, is continuous when the Riemannian metric is continuous. -/
theorem IsSmoothForm.continuous_norm_alternatingFormEquiv_symm_sq
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {α : RoughForm I M ℝ k}
    (hα : IsSmoothForm I 0 α) :
    Continuous fun x ↦ ‖(alternatingFormEquiv (TangentSpace I x) k).symm (α x)‖ ^ 2 :=
  (hα.continuous_alternatingFormInner hα).congr fun x ↦ by
    rw [alternatingFormInner_apply, real_inner_self_eq_norm_sq]

/-- The pointwise norm of a continuous real `k`-form, read as a field of `k`-vectors through
`TauCeti.alternatingFormEquiv`, is continuous when the Riemannian metric is continuous. -/
theorem IsSmoothForm.continuous_norm_alternatingFormEquiv_symm
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {α : RoughForm I M ℝ k}
    (hα : IsSmoothForm I 0 α) :
    Continuous fun x ↦ ‖(alternatingFormEquiv (TangentSpace I x) k).symm (α x)‖ :=
  hα.continuous_norm_alternatingFormEquiv_symm_sq.sqrt.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)

/-- The `k`-vectors representing a continuous real `k`-form that vanishes off a compact set are
bounded in norm when the Riemannian metric is continuous. -/
theorem IsSmoothForm.exists_norm_alternatingFormEquiv_symm_le
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {α : RoughForm I M ℝ k}
    (hα : IsSmoothForm I 0 α) {K : Set M} (hK : IsCompact K) (hαK : ∀ x ∉ K, α x = 0) :
    ∃ C : ℝ≥0, ∀ x, ‖(alternatingFormEquiv (TangentSpace I x) k).symm (α x)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_range_of_support_subset_isCompact
    hα.continuous_norm_alternatingFormEquiv_symm hK <| Function.support_subset_iff'.2 fun x hx ↦ by
      rw [hαK x hx, map_zero, norm_zero]).bddAbove
  exact ⟨C.toNNReal, fun x ↦ (hC (Set.mem_range_self x)).trans (Real.le_coe_toNNReal C)⟩

/-- The comass of a continuous real form is bounded on each compact set when the Riemannian
metric is continuous. -/
theorem IsSmoothForm.exists_bound_norm_of_isCompact
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {α : RoughForm I M ℝ k}
    (hα : IsSmoothForm I 0 α) {K : Set M} (hK : IsCompact K) :
    ∃ C : ℝ≥0, ∀ x ∈ K, ‖α x‖ ≤ C := by
  have hcont := (hα.continuous_alternatingFormInner hα).sqrt
  obtain ⟨C, hC⟩ := hK.bddAbove_image hcont.continuousOn
  exact ⟨C.toNNReal, fun x hx ↦ (α x).norm_le_sqrt_alternatingFormInner_self.trans <|
    (hC (Set.mem_image_of_mem _ hx)).trans (Real.le_coe_toNNReal C)⟩

/-- A smooth two-form `ν` on a compact manifold with a continuous Riemannian metric is bounded:
`|ν(u, w)| ≤ C |u| |w|`. -/
theorem SmoothForm.exists_forall_abs_apply_le [CompactSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (ν : SmoothForm I M ℝ 2) :
    ∃ C ≥ 0, ∀ x (u w : TangentSpace I x), |ν.val x ![u, w]| ≤ C * ‖u‖ * ‖w‖ := by
  obtain ⟨C, hC⟩ := (ν.isSmoothForm.of_le bot_le).exists_bound_norm_of_isCompact isCompact_univ
  refine ⟨C, C.coe_nonneg, fun x u w ↦ ?_⟩
  simpa [Fin.prod_univ_two, mul_assoc] using (ν.val x).le_of_opNorm_le (hC x trivial) ![u, w]

section ModelSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Pulling a continuous alternating map on `F` back along `TauCeti.fromTangentSpaceₗᵢ x` gives the
same map, read on the tangent space at `x`. -/
@[simp]
theorem compContinuousLinearMap_fromTangentSpaceₗᵢ {ι G : Type*} [AddCommMonoid G]
    [Module ℝ G] [TopologicalSpace G] (x : F) (a : F [⋀^ι]→L[ℝ] G) :
    a.compContinuousLinearMap (fromTangentSpaceₗᵢ x).toLinearIsometry.toContinuousLinearMap = a :=
  ContinuousAlternatingMap.ext fun v ↦ by
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      Function.comp_def, fromTangentSpaceₗᵢ_apply]
    -- `NormedSpace.fromTangentSpace x` is the identity of the type synonym `TangentSpace`.
    rfl

/-- Pulling a continuous alternating map on a tangent space of `F` back along the inverse of
`TauCeti.fromTangentSpaceₗᵢ x` gives the same map, read on `F`. -/
@[simp]
theorem compContinuousLinearMap_fromTangentSpaceₗᵢ_symm {ι G : Type*} [AddCommMonoid G]
    [Module ℝ G] [TopologicalSpace G] (x : F) (a : TangentSpace 𝓘(ℝ, F) x [⋀^ι]→L[ℝ] G) :
    a.compContinuousLinearMap (fromTangentSpaceₗᵢ x).symm.toLinearIsometry.toContinuousLinearMap =
      a :=
  ContinuousAlternatingMap.ext fun v ↦ by
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      Function.comp_def, fromTangentSpaceₗᵢ_symm_apply]
    -- `NormedSpace.fromTangentSpace x` is the identity of the type synonym `TangentSpace`.
    rfl

/-- The Gram pairing of alternating forms on a tangent space of a real inner product space `F`,
for its standard Riemannian metric, is the Gram pairing `TauCeti.alternatingFormInner` of forms on
`F`. -/
@[simp]
theorem alternatingFormInner_tangentSpace_model [FiniteDimensional ℝ F] (x : F)
    (a c : TangentSpace 𝓘(ℝ, F) x [⋀^Fin k]→L[ℝ] ℝ) :
    alternatingFormInner (TangentSpace 𝓘(ℝ, F) x) k a c =
      alternatingFormInner F k (a : F [⋀^Fin k]→L[ℝ] ℝ) (c : F [⋀^Fin k]→L[ℝ] ℝ) := by
  -- The Gram pairing is natural under the isometry `fromTangentSpaceₗᵢ x`, along which pulling
  -- back does not change a form.
  have h := (fromTangentSpaceₗᵢ x).alternatingFormInner_compContinuousLinearMap
    (a : F [⋀^Fin k]→L[ℝ] ℝ) (c : F [⋀^Fin k]→L[ℝ] ℝ)
  -- That naturality pulls back along the continuous linear map of the underlying linear
  -- equivalence, which is the continuous linear map of the isometry.
  have hL : LinearMap.toContinuousLinearMap
      ((fromTangentSpaceₗᵢ x).toLinearEquiv : TangentSpace 𝓘(ℝ, F) x →ₗ[ℝ] F) =
        (fromTangentSpaceₗᵢ x).toLinearIsometry.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  rwa [hL, compContinuousLinearMap_fromTangentSpaceₗᵢ x (a : F [⋀^Fin k]→L[ℝ] ℝ),
    compContinuousLinearMap_fromTangentSpaceₗᵢ x (c : F [⋀^Fin k]→L[ℝ] ℝ)] at h

end ModelSpace

end TauCeti
