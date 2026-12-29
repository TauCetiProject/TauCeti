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

/-!
# The formal adjoint of the Dolbeault operator

Let `M` be an oriented Riemannian manifold of real dimension `2d` with a smooth almost complex
structure `J` that is skew-adjoint for the metric at every point, as an orthogonal one is. The
Hodge star defines the operator `∂bar* = -⋆ ∂ ⋆` on complex-valued forms
(`TauCeti.SmoothAlmostComplexStructure.delBarCodifferential`). It is read here on the smooth
sections of the complexified form bundles `ℂ ⊗ Λᵏ T*M`, the carrier on which differential and
pseudodifferential operators between complex bundles act, as
`TauCeti.SmoothAlmostComplexStructure.delBarCodifferentialSection`. If `M` has no boundary, this
file proves that it is the formal adjoint of `∂bar`:

`∫ ⟪∂bar u, v⟫ d(vol_g) = ∫ ⟪u, ∂bar* v⟫ d(vol_g)`

for the Hermitian metrics on `ℂ ⊗ Λᵏ T*M` complexifying the Gram metrics of real forms, whenever
`u` or `v` has compact support. `M` need not be compact; if it is, the identity holds for all
smooth sections.

The proof does not use Stokes' theorem again. With `π^{p,q}` the projection onto the component of
type `(p,q)`, one has `∂bar = ∑ π^{p,q+1} d π^{p,q}` by definition, and
`∂bar* = ∑ π^{p,q} d* π^{p,q+1}` because the star intertwines the types. The projections `π^{p,q}`
are fibrewise orthogonal and do not enlarge supports, and `d*` is the formal adjoint of `d`, so the
two sums are formally adjoint term by term. Each term is integrable, since one of its two factors
has compact support. No integrability of `J` is needed.

## Main definitions

In the namespace `TauCeti.SmoothAlmostComplexStructure`:

* `delBarCodifferentialSection`: the operator `∂bar*`, on sections.

## Main results

In the namespace `TauCeti.SmoothAlmostComplexStructure`:

* `delBarCodifferentialSection_eq_sum_typeProjectionSection`: `∂bar*` as a sum of type components
  of `d*`, the counterpart of `delBarSection_eq_sum_typeProjectionSection` for `∂bar`.
* `inner_typeProjectionSection_left_eq_right`: the type projections are fibrewise self-adjoint.
* `delBarCodifferentialSection_mem_differentialOperators_one`: `∂bar*` is a differential operator of
  order at most one.
* `delBarCodifferentialSection_comp_delBarCodifferentialSection`: `∂bar* ∘ ∂bar* = 0` for
  integrable `J`.
* `integral_inner_delBarSection_of_isCompact_tsupport`: `∂bar*` is the formal adjoint of `∂bar`,
  on pairs of sections one of which has compact support.
* `integral_inner_delBarSection`: on a compact manifold, the same for all smooth sections.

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
  rw [inner_complexification_alternatingFormRiemannianMetric x,
    inner_complexification_alternatingFormRiemannianMetric x,
    J.complexificationEquiv_typeProjectionSection_apply,
    J.complexificationEquiv_typeProjectionSection_apply]
  exact complexAlternatingFormInner_typeProjection_left_eq_right (hJ x) (J.apply_apply x) p q _ _

include hJ in
/-- **`∂bar*` is the Hermitian formal adjoint of `∂bar`, on compactly supported sections.** On an
oriented Riemannian manifold without boundary, of real dimension `2d` and not necessarily compact,
let `J` be a smooth almost complex structure that is skew-adjoint for the metric at every point.
For the Riemannian volume and the Hermitian metrics of `ℂ ⊗ Λᵏ T*M` and `ℂ ⊗ Λᵏ⁺¹ T*M`
complexifying the Gram metrics of forms, `∫ ⟪∂bar u, v⟫ = ∫ ⟪u, ∂bar* v⟫` for all smooth sections
`u` and `v` one of which has compact support. No integrability of `J` is needed. -/
theorem integral_inner_delBarSection_of_isCompact_tsupport [T2Space M] [SigmaCompactSpace M]
    [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] :
    letI := (alternatingFormRiemannianMetric E I (fun x : M ↦ TangentSpace I x) ∞
      k).complexificationNormedAddCommGroup
    letI := (alternatingFormRiemannianMetric E I (fun x : M ↦ TangentSpace I x) ∞
      k).complexificationInnerProductSpace
    letI := (alternatingFormRiemannianMetric E I (fun x : M ↦ TangentSpace I x) ∞
      (k + 1)).complexificationNormedAddCommGroup
    letI := (alternatingFormRiemannianMetric E I (fun x : M ↦ TangentSpace I x) ∞
      (k + 1)).complexificationInnerProductSpace
    ∀ u v, IsCompact u.tsupport ∨ IsCompact v.tsupport →
      ∫ x, ⟪J.delBarSection k u x, v x⟫_ℂ ∂riemannianVolume I M =
        ∫ x, ⟪u x, J.delBarCodifferentialSection o hkl v x⟫_ℂ ∂riemannianVolume I M := by
  let g (j : ℕ) := alternatingFormRiemannianMetric E I (fun x : M ↦ TangentSpace I x) ∞ j
  let _ := fun j x ↦ (g j).complexificationNormedAddCommGroup x
  let _ := fun j x ↦ (g j).complexificationInnerProductSpace x
  -- `d` and `d*`, and so their complexifications, do not enlarge supports, nor do the type
  -- projections.
  have hd : ∀ s, (mextDerivSection I M k s).tsupport ⊆ s.tsupport :=
    tsupport_mextDerivSection_apply_subset
  have hd' : ∀ s, (codifferentialSection o hkl s).tsupport ⊆ s.tsupport :=
    tsupport_codifferentialSection_apply_subset o hkl
  have hdc {σ} (hσ : IsCompact σ.tsupport) :
      IsCompact (complexifyLinearMap (mextDerivSection I M k) σ).tsupport :=
    hσ.of_isClosed_subset (isClosed_tsupport _) (tsupport_complexifyLinearMap_apply_subset hd σ)
  have hdc' {σ} (hσ : IsCompact σ.tsupport) :
      IsCompact (complexifyLinearMap (codifferentialSection o hkl) σ).tsupport :=
    hσ.of_isClosed_subset (isClosed_tsupport _) (tsupport_complexifyLinearMap_apply_subset hd' σ)
  have hπ {j : ℕ} (p q : ℕ) {σ : Cₛ^∞⟮I; Complexification (E [⋀^Fin j]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin j]→L[ℝ] Trivial M ℝ x)⟯}
      (hσ : IsCompact σ.tsupport) : IsCompact (J.typeProjectionSection j p q σ).tsupport :=
    hσ.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_complexDifferentialOperators_section_apply_subset
        (J.typeProjectionSection_mem_differentialOperators_zero p q) σ)
  -- `d*_ℂ` is the Hermitian formal adjoint of `d_ℂ` when one of the supports is compact.
  have hD (a : Cₛ^∞⟮I; Complexification (E [⋀^Fin k]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)⟯)
      (b : Cₛ^∞⟮I; Complexification (E [⋀^Fin (k + 1)]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯)
      (hab : IsCompact a.tsupport ∨ IsCompact b.tsupport) :=
    (isFormalAdjoint_mextDerivSection_codifferentialSection_alternatingFormRiemannianMetric
      (I := I) (M := M) o hkl).integral_inner_complexifyLinearMap_of_tsupport_subset
      (μ := riemannianVolume I M) hd hd' hab
  intro u v huv
  rw [J.delBarSection_eq_sum_typeProjectionSection,
    J.delBarCodifferentialSection_eq_sum_typeProjectionSection o hkl hJ]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, ContMDiffSection.coe_sum,
    Finset.sum_apply, sum_inner, inner_sum]
  -- Each term pairs two smooth sections one of which has compact support, so it is integrable.
  rw [integral_finsetSum _ fun pq _ ↦ integrable_inner_complexification (g (k + 1))
      (huv.imp_left fun hu ↦ hπ _ _ (hdc (hπ _ _ hu))),
    integral_finsetSum _ fun pq _ ↦ integrable_inner_complexification (g k)
      (huv.imp_right fun hv ↦ hπ _ _ (hdc' (hπ _ _ hv)))]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  -- Move the outer type projection, then `d_ℂ`, then the inner type projection across.
  simp_rw [J.inner_typeProjectionSection_left_eq_right hJ pq.1 (pq.2 + 1)]
  rw [hD _ _ (huv.imp (hπ pq.1 pq.2) (hπ pq.1 (pq.2 + 1)))]
  simp_rw [← J.inner_typeProjectionSection_left_eq_right hJ pq.1 pq.2]

include hJ in
/-- **`∂bar*` is the Hermitian formal adjoint of `∂bar`.** On a compact oriented Riemannian manifold
without boundary, of real dimension `2d`, let `J` be a smooth almost complex structure that is
skew-adjoint for the metric at every point. For the Riemannian volume and the Hermitian metrics of
`ℂ ⊗ Λᵏ T*M` and `ℂ ⊗ Λᵏ⁺¹ T*M` complexifying the Gram metrics of forms,
`∫ ⟪∂bar u, v⟫ = ∫ ⟪u, ∂bar* v⟫` for all smooth sections `u` and `v`. No integrability of `J` is
needed. This is the case of `integral_inner_delBarSection_of_isCompact_tsupport` in which every
support is compact. -/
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
      ∫ x, ⟪u x, J.delBarCodifferentialSection o hkl v x⟫_ℂ ∂riemannianVolume I M :=
  fun u v ↦ J.integral_inner_delBarSection_of_isCompact_tsupport o hkl hJ u v
    (.inl (isClosed_tsupport u).isCompact)

end SmoothAlmostComplexStructure

end TauCeti
