/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.Codifferential
public import TauCeti.Geometry.Manifold.DifferentialOperator.Dolbeault
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Dolbeault
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.AlternatingForm
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Complexification
import TauCeti.Geometry.Manifold.DifferentialOperator.Codifferential.Complexification
import TauCeti.Geometry.Manifold.DifferentialOperator.Codifferential.FormalAdjoint
import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Complexification
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.AlternatingForm.Complexification
import TauCeti.MeasureTheory.Function.LpSection.Dense

/-!
# The formal adjoint of the Dolbeault operator

Let `M` be an oriented Riemannian manifold of real dimension `2d` with a smooth almost complex
structure `J` that is skew-adjoint for the metric at every point, as an orthogonal one is. The
Hodge star defines the operator `∂bar* = -⋆ ∂ ⋆` on complex-valued forms
(`TauCeti.SmoothAlmostComplexStructure.delBarCodifferential`). It is read here on the smooth
sections of the complexified form bundles `ℂ ⊗ Λᵏ T*M`, the carrier on which differential and
pseudodifferential operators between complex bundles act, as
`TauCeti.SmoothAlmostComplexStructure.delBarCodifferentialSection`. If `M` is compact without
boundary, this file proves that it is the formal adjoint of `∂bar`:

`∫ ⟪∂bar u, v⟫ d(vol_g) = ∫ ⟪u, ∂bar* v⟫ d(vol_g)`

for the Hermitian metrics on `ℂ ⊗ Λᵏ T*M` complexifying the Gram metrics of real forms.

The proof does not use Stokes' theorem again. With `π^{p,q}` the projection onto the component of
type `(p,q)`, one has `∂bar = ∑ π^{p,q+1} d π^{p,q}` by definition, and
`∂bar* = ∑ π^{p,q} d* π^{p,q+1}` because the star intertwines the types. The projections `π^{p,q}`
are fibrewise orthogonal, and `d*` is the formal adjoint of `d`, so the two sums are formally
adjoint term by term. No integrability of `J` is needed.

## Main definitions

In the namespace `TauCeti.SmoothAlmostComplexStructure`:

* `typeProjectionSection`: the projection onto the component of type `(p,q)`, on sections.
* `delBarCodifferentialSection`: the operator `∂bar*`, on sections.

## Main results

In the namespace `TauCeti.SmoothAlmostComplexStructure`:

* `delBarSection_eq_sum_typeProjectionSection`,
  `delBarCodifferentialSection_eq_sum_typeProjectionSection`: `∂bar` and `∂bar*` as sums of type
  components of `d` and `d*`.
* `inner_typeProjectionSection_left_eq_right`: the type projections are fibrewise self-adjoint.
* `delBarCodifferentialSection_mem_differentialOperators_one`: `∂bar*` is a differential operator of
  order at most one.
* `delBarCodifferentialSection_comp_delBarCodifferentialSection`: `∂bar* ∘ ∂bar* = 0` for
  integrable `J`.
* `integral_inner_delBarSection`: `∂bar*` is the formal adjoint of `∂bar`.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, §5, (5.2)–(5.3).
* R. O. Wells, *Differential Analysis on Complex Manifolds*, 3rd ed., Springer GTM 65 (2008),
  Chapter V, §2 (the adjoint of `∂bar`).
* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Section 3.2.
-/

public section

noncomputable section

open Bundle ContMDiffSection MeasureTheory
open scoped ContDiff Manifold TensorProduct TauCeti.Complexification InnerProductSpace
  RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {m k l : ℕ}

/-- The Riemannian volume needs only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceDolbeault :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

namespace SmoothAlmostComplexStructure

variable (J : SmoothAlmostComplexStructure I M)

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (k) in
/-- The projection of the smooth sections of `ℂ ⊗ Λᵏ T*M` onto their component of type `(p,q)`:
the operator `TauCeti.SmoothAlmostComplexStructure.typeProjection` on complex-valued smooth forms,
read through `TauCeti.complexifiedFormSectionEquiv`. -/
def typeProjectionSection (p q : ℕ) :
    Module.End ℂ Cₛ^∞⟮I; Complexification (E [⋀^Fin k]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)⟯ :=
  (complexifiedFormSectionEquiv I M k).symm.toLinearMap ∘ₗ J.typeProjection p q ∘ₗ
    (complexifiedFormSectionEquiv I M k).toLinearMap

/-- The form of the type-`(p,q)` component of `σ` is the type-`(p,q)` component of the form
of `σ`. -/
@[simp]
theorem complexifiedFormSectionEquiv_typeProjectionSection (p q : ℕ)
    (σ : Cₛ^∞⟮I; Complexification (E [⋀^Fin k]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)⟯) :
    complexifiedFormSectionEquiv I M k (J.typeProjectionSection k p q σ) =
      J.typeProjection p q (complexifiedFormSectionEquiv I M k σ) := by
  simp [typeProjectionSection]

/-- **The type projections are fibrewise**: the value at `x` of the type-`(p,q)` component of `σ`,
read as a complex-valued form, is the type-`(p,q)` component of `σ x`. -/
theorem complexificationEquiv_typeProjectionSection_apply (p q : ℕ)
    (σ : Cₛ^∞⟮I; Complexification (E [⋀^Fin k]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)⟯) (x : M) :
    ContinuousAlternatingMap.complexificationEquiv (M := TangentSpace I x)
        (J.typeProjectionSection k p q σ x) =
      (J.toEndomorphism x).typeProjection p q
        (ContinuousAlternatingMap.complexificationEquiv (M := TangentSpace I x) (σ x)) := by
  rw [← complexifiedFormSectionEquiv_val_apply, ← complexifiedFormSectionEquiv_val_apply,
    complexifiedFormSectionEquiv_typeProjectionSection, coe_typeProjection]

/-- The type projections of sections are linear over the smooth functions, so they are differential
operators of order zero. -/
theorem typeProjectionSection_mem_differentialOperators_zero (p q : ℕ) :
    J.typeProjectionSection k p q ∈ differentialOperators ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯
      Cₛ^∞⟮I; Complexification (E [⋀^Fin k]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)⟯
      Cₛ^∞⟮I; Complexification (E [⋀^Fin k]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)⟯ 0 := by
  refine mem_differentialOperators_zero_iff.2 fun f σ ↦ ContMDiffSection.ext fun x ↦ ?_
  apply (ContinuousAlternatingMap.complexificationEquiv (M := TangentSpace I x)).injective
  simp only [ContMDiffSection.smul_apply_of_normedAlgebra, map_smul,
    complexificationEquiv_typeProjectionSection_apply]

/-- `∂bar` on sections is the sum over the types `(p,q)`, `p + q = k`, of the type-`(p,q+1)`
components of `d_ℂ` on the type-`(p,q)` components. -/
theorem delBarSection_eq_sum_typeProjectionSection :
    J.delBarSection k = ∑ pq ∈ Finset.antidiagonal k,
      J.typeProjectionSection (k + 1) pq.1 (pq.2 + 1) ∘ₗ
        complexifyLinearMap (mextDerivSection I M k) ∘ₗ J.typeProjectionSection k pq.1 pq.2 := by
  ext1 σ
  apply (complexifiedFormSectionEquiv I M (k + 1)).injective
  simp [LinearMap.sum_apply, map_sum, delBar_apply]

end SmoothAlmostComplexStructure

/-! ### The operator `∂bar*` on sections -/

namespace SmoothAlmostComplexStructure

variable (J : SmoothAlmostComplexStructure I M)

/-- **The operator `∂bar*`** `: Γ(ℂ ⊗ Λᵏ⁺¹ T*M) → Γ(ℂ ⊗ Λᵏ T*M)` on the smooth sections of the
complexified form bundles of an oriented Riemannian manifold of dimension `m = k + 1 + l` with a
smooth almost complex structure: the operator
`TauCeti.SmoothAlmostComplexStructure.delBarCodifferential`, which is `± ⋆ ∂ ⋆`, on complex-valued
smooth forms, read through `TauCeti.complexifiedFormSectionEquiv`. -/
def delBarCodifferentialSection (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) :
    Cₛ^∞⟮I; Complexification (E [⋀^Fin (k + 1)]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯ →ₗ[ℂ]
      Cₛ^∞⟮I; Complexification (E [⋀^Fin k]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)⟯ :=
  (complexifiedFormSectionEquiv I M k).symm.toLinearMap ∘ₗ J.delBarCodifferential o hkl ∘ₗ
    (complexifiedFormSectionEquiv I M (k + 1)).toLinearMap

/-- The form of the section `∂bar* σ` is `∂bar*` of the form of `σ`. -/
@[simp]
theorem complexifiedFormSectionEquiv_delBarCodifferentialSection
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m)
    (σ : Cₛ^∞⟮I; Complexification (E [⋀^Fin (k + 1)]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯) :
    complexifiedFormSectionEquiv I M k (J.delBarCodifferentialSection o hkl σ) =
      J.delBarCodifferential o hkl (complexifiedFormSectionEquiv I M (k + 1) σ) := by
  simp [delBarCodifferentialSection]

/-- **`∂bar* ∘ ∂bar* = 0` on sections** when the Nijenhuis tensor of `J` vanishes. -/
theorem delBarCodifferentialSection_comp_delBarCodifferentialSection {l' : ℕ}
    (hJ : J.nijenhuis = 0) (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m)
    (hkl' : k + 1 + 1 + l' = m) :
    J.delBarCodifferentialSection o hkl ∘ₗ J.delBarCodifferentialSection o hkl' = 0 := by
  ext1 σ
  apply (complexifiedFormSectionEquiv I M k).injective
  simp [J.delBarCodifferential_delBarCodifferential_of_nijenhuis_eq_zero hJ]

variable {d : ℕ} (o : Manifold.Orientation I M (Fin (2 * d))) (hkl : k + 1 + l = 2 * d)
  (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫)

include hJ in
/-- `∂bar*` on sections is the sum over the types `(p,q)`, `p + q = k`, of the type-`(p,q)`
components of `d*_ℂ` on the type-`(p,q+1)` components, for `J` skew-adjoint for the metric at every
point. -/
theorem delBarCodifferentialSection_eq_sum_typeProjectionSection :
    J.delBarCodifferentialSection o hkl = ∑ pq ∈ Finset.antidiagonal k,
      J.typeProjectionSection k pq.1 pq.2 ∘ₗ
        complexifyLinearMap (codifferentialSection o hkl) ∘ₗ
          J.typeProjectionSection (k + 1) pq.1 (pq.2 + 1) := by
  ext1 σ
  apply (complexifiedFormSectionEquiv I M k).injective
  simp [LinearMap.sum_apply, map_sum, J.delBarCodifferential_eq_sum_typeProjection o hkl hJ]

include hJ in
/-- **`∂bar*` is a complex differential operator of order at most one** between the complexified
form bundles, for `J` skew-adjoint for the metric at every point. -/
theorem delBarCodifferentialSection_mem_differentialOperators_one :
    J.delBarCodifferentialSection o hkl ∈ differentialOperators ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯
      Cₛ^∞⟮I; Complexification (E [⋀^Fin (k + 1)]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯
      Cₛ^∞⟮I; Complexification (E [⋀^Fin k]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)⟯ 1 := by
  rw [J.delBarCodifferentialSection_eq_sum_typeProjectionSection o hkl hJ]
  have hd := complexifyLinearMap_mem_differentialOperators
    (codifferentialSection_mem_differentialOperators_one o hkl)
  exact Submodule.sum_mem _ fun pq _ ↦ by
    simpa using comp_mem_differentialOperators
      (J.typeProjectionSection_mem_differentialOperators_zero pq.1 pq.2)
      (comp_mem_differentialOperators hd
        (J.typeProjectionSection_mem_differentialOperators_zero pq.1 (pq.2 + 1)))

include hJ in
/-- **The type projections are fibrewise orthogonal projections** for the Hermitian metric of
`ℂ ⊗ Λᵏ T*M` complexifying the Gram metric of forms, for `J` skew-adjoint for the metric at every
point. -/
theorem inner_typeProjectionSection_left_eq_right (p q : ℕ)
    (σ τ : Cₛ^∞⟮I; Complexification (E [⋀^Fin k]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)⟯) (x : M) :
    letI := (alternatingFormRiemannianMetric E I (fun x : M ↦ TangentSpace I x) ∞
      k).complexificationNormedAddCommGroup x
    letI := (alternatingFormRiemannianMetric E I (fun x : M ↦ TangentSpace I x) ∞
      k).complexificationInnerProductSpace x
    ⟪J.typeProjectionSection k p q σ x, τ x⟫_ℂ = ⟪σ x, J.typeProjectionSection k p q τ x⟫_ℂ := by
  refine (inner_complexification_alternatingFormRiemannianMetric x _ _).trans (.trans ?_
    (inner_complexification_alternatingFormRiemannianMetric x _ _).symm)
  exact (congrArg (fun α ↦ complexAlternatingFormInner (TangentSpace I x) k α _)
    (J.complexificationEquiv_typeProjectionSection_apply p q σ x)).trans
    ((complexAlternatingFormInner_typeProjection_left_eq_right (hJ x) (J.apply_apply x) p q _
      _).trans (congrArg (complexAlternatingFormInner (TangentSpace I x) k _)
        (J.complexificationEquiv_typeProjectionSection_apply p q τ x)).symm)

include hJ in
/-- **`∂bar*` is the Hermitian formal adjoint of `∂bar`.** On a compact oriented Riemannian manifold
without boundary, of real dimension `2d`, let `J` be a smooth almost complex structure that is
skew-adjoint for the metric at every point. For the Riemannian volume and the Hermitian metrics of
`ℂ ⊗ Λᵏ T*M` and `ℂ ⊗ Λᵏ⁺¹ T*M` complexifying the Gram metrics of forms,
`∫ ⟪∂bar u, v⟫ = ∫ ⟪u, ∂bar* v⟫` for all smooth sections `u` and `v`. No integrability of `J` is
needed. -/
theorem integral_inner_delBarSection [CompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [MeasurableSpace M] [BorelSpace M] :
    letI := (alternatingFormRiemannianMetric E I (fun x : M ↦ TangentSpace I x) ∞
      k).complexificationNormedAddCommGroup
    letI := (alternatingFormRiemannianMetric E I (fun x : M ↦ TangentSpace I x) ∞
      k).complexificationInnerProductSpace
    letI := (alternatingFormRiemannianMetric E I (fun x : M ↦ TangentSpace I x) ∞
      (k + 1)).complexificationNormedAddCommGroup
    letI := (alternatingFormRiemannianMetric E I (fun x : M ↦ TangentSpace I x) ∞
      (k + 1)).complexificationInnerProductSpace
    ∀ u v, ∫ x, ⟪J.delBarSection k u x, v x⟫_ℂ ∂riemannianVolume I M =
      ∫ x, ⟪u x, J.delBarCodifferentialSection o hkl v x⟫_ℂ ∂riemannianVolume I M := by
  have hD := LinearMap.isFormalAdjoint_iff_forall_integral_inner_complexifyLinearMap_eq.1
    (isFormalAdjoint_mextDerivSection_codifferentialSection_alternatingFormRiemannianMetric
      (I := I) (M := M) o hkl)
  rw [J.delBarSection_eq_sum_typeProjectionSection,
    J.delBarCodifferentialSection_eq_sum_typeProjectionSection o hkl hJ]
  have _ := I.secondCountableTopology
  have _ := ChartedSpace.secondCountable_of_sigmaCompact H M
  let _ := fun j x ↦ (alternatingFormRiemannianMetric E I (fun x : M ↦ TangentSpace I x) ∞
    j).complexificationNormedAddCommGroup x
  let _ := fun j x ↦ (alternatingFormRiemannianMetric E I (fun x : M ↦ TangentSpace I x) ∞
    j).complexificationInnerProductSpace x
  let _ : ∀ j (x : M), Module ℝ (ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin j]→L[ℝ] ℝ)) :=
    fun j x ↦ (NormedSpace.complexToReal
      (E := ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin j]→L[ℝ] ℝ))).toModule
  have _ (j : ℕ) : VectorBundle ℝ (Complexification (E [⋀^Fin j]→L[ℝ] ℝ))
      (fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin j]→L[ℝ] ℝ)) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have _ (j : ℕ) := (alternatingFormRiemannianMetric E I (fun x : M ↦ TangentSpace I x) ∞
    j).continuousFiberNorm_complexification
  -- The type projections are formally self-adjoint, since they are so fibrewise.
  have hπ (j p q : ℕ) (u v) :
      ∫ x, ⟪J.typeProjectionSection j p q u x, v x⟫_ℂ ∂riemannianVolume I M =
        ∫ x, ⟪u x, J.typeProjectionSection j p q v x⟫_ℂ ∂riemannianVolume I M :=
    integral_congr_ae (.of_forall fun x ↦ J.inner_typeProjectionSection_left_eq_right hJ p q u v x)
  intro u v
  have h := ContMDiffSection.integral_inner_sum_comp_comp (μ := riemannianVolume I M)
    (ι := Finset.antidiagonal k)
    (FX := fun _ ↦ Complexification (E [⋀^Fin k]→L[ℝ] ℝ))
    (X := fun _ x ↦ ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x))
    (FY := fun _ ↦ Complexification (E [⋀^Fin (k + 1)]→L[ℝ] ℝ))
    (Y := fun _ x ↦ ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x))
    (L := fun pq ↦ J.typeProjectionSection (k + 1) pq.val.1 (pq.val.2 + 1))
    (T := fun _ ↦ complexifyLinearMap (mextDerivSection I M k))
    (R := fun pq ↦ J.typeProjectionSection k pq.val.1 pq.val.2)
    (fun pq ↦ hπ (k + 1) pq.val.1 (pq.val.2 + 1)) (fun _ ↦ hD) (fun pq ↦ hπ k pq.val.1 pq.val.2) u v
  rwa [Finset.sum_coe_sort (Finset.antidiagonal k) fun pq ↦
      J.typeProjectionSection (k + 1) pq.1 (pq.2 + 1) ∘ₗ
        complexifyLinearMap (mextDerivSection I M k) ∘ₗ J.typeProjectionSection k pq.1 pq.2,
    Finset.sum_coe_sort (Finset.antidiagonal k) fun pq ↦
      J.typeProjectionSection k pq.1 pq.2 ∘ₗ complexifyLinearMap (codifferentialSection o hkl) ∘ₗ
        J.typeProjectionSection (k + 1) pq.1 (pq.2 + 1)] at h

end SmoothAlmostComplexStructure

end TauCeti
