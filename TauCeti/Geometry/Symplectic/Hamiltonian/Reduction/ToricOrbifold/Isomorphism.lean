/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.LocalMorphism
public import TauCeti.Geometry.Symplectic.Manifold.Quotient.OrbitSpaceMap

import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Geometry.Lie.Subgroup.NormalQuotient

/-!
# Isomorphisms of symplectic toric orbifolds

Let `(σ₁, π₁ : G₁ → T, μ₁)` and `(σ₂, π₂ : G₂ → T, μ₂)` present two symplectic toric orbifolds
`P₁ / K₁` and `P₂ / K₂` for the same torus `T`, where `Kᵢ` is the kernel of `πᵢ`
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation`). An *isomorphism* between them is a bijection
`φ : P₁ / K₁ ≃ P₂ / K₂` which is symplectic, that is, has smooth local lifts `P₁ → P₂` pulling `σ₂`
back to `σ₁` (`TauCeti.SmoothTwoForm.IsOrbitSpaceSymplecticMap`), commutes with the actions of `T`
on the orbit spaces and matches the moment maps
(`TauCeti.SmoothTwoForm.IsToricOrbifoldIso`). Maps `P₁ / K₁ → P₂ / K₂` with these properties which
need not be bijective, such as the inclusions of invariant open subsets, are *maps* of toric
orbifolds (`TauCeti.SmoothTwoForm.IsToricOrbifoldMap`).

The groups `G₁` and `G₂`, and the manifolds `P₁` and `P₂`, can be different, even in dimension: the
same orbifold is presented by Delzant's construction and by its bundle of unitary frames. So the
action of `T` is compared through representatives: if `π₁ g₁ = π₂ g₂`, then `φ` carries the class of
`g₁ • x₁` to the class of `g₂ • x₂` whenever it carries that of `x₁` to that of `x₂`.

This is the relation up to which Lerman and Tolman classify compact symplectic toric orbifolds. Here
we show that it is an equivalence relation, and that the invariants which enter the classification
do not change under it: the image of the moment map and, at each point, the order of the orbifold
isotropy group and the isotropy group of the torus. In particular the polytope and its labels, the
orders of the isotropy groups over the open facets, are invariants of the toric orbifold.

## Main definitions

* `TauCeti.SmoothTwoForm.IsToricOrbifoldMap`: equivariant symplectic maps of orbit spaces that match
  the moment maps.
* `TauCeti.SmoothTwoForm.IsToricOrbifoldIso`: equivariant symplectic bijections of orbit spaces that
  match the moment maps.

## Main results

* `TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.isTransverselySymplectic_ker`: the form of a
  toric orbifold presentation is transversely symplectic for the kernel of the homomorphism to `T`.
* `TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.finrank_eq_finrank_ker_add`: the dimension of
  the manifold of a presentation, from those of the kernel and of `T`.
* `TauCeti.SmoothTwoForm.IsToricOrbifoldMap.comp`: composites of maps of toric orbifolds.
* `TauCeti.SmoothTwoForm.IsToricOrbifoldMap.of_isSymplecticMap`,
  `TauCeti.SmoothTwoForm.isToricOrbifoldIso_of_isSymplecticMap`: a smooth symplectic map of the
  manifolds that matches the moment maps and is equivariant along a homomorphism of the extensions
  of `T` induces a map of toric orbifolds, which is an isomorphism if it is bijective.
* `TauCeti.SmoothTwoForm.isToricOrbifoldMap_iff_isToricOrbifoldMapOn_univ`,
  `TauCeti.SmoothTwoForm.isToricOrbifoldIso_iff_isToricOrbifoldMapOn_univ`: maps of toric orbifolds
  are the morphisms over all moment values, and isomorphisms are the bijective ones.
* `TauCeti.SmoothTwoForm.IsToricOrbifoldIso.isToricOrbifoldMapOn`,
  `TauCeti.SmoothTwoForm.IsToricOrbifoldIso.isToricOrbifoldIsoOn`: isomorphisms are morphisms, and
  isomorphisms, over every set of moment values.
* `TauCeti.SmoothTwoForm.IsToricOrbifoldMapOn.of_leftInverse`,
  `TauCeti.SmoothTwoForm.IsToricOrbifoldMapOn.exists_inverse`: a morphism over an open set `U` of
  moment values which is bijective over `U` has an inverse morphism over `U`.
* `TauCeti.SmoothTwoForm.IsToricOrbifoldIso.refl`,
  `TauCeti.SmoothTwoForm.IsToricOrbifoldIso.symm`, `TauCeti.SmoothTwoForm.IsToricOrbifoldIso.trans`:
  isomorphism is an equivalence relation.
* `TauCeti.SmoothTwoForm.IsToricOrbifoldIso.range_eq`: the moment images agree.
* `TauCeti.SmoothTwoForm.IsToricOrbifoldIso.natCard_stabilizer_ker_eq`: the orders of the orbifold
  isotropy groups agree.
* `TauCeti.SmoothTwoForm.IsToricOrbifoldIso.map_stabilizer_eq`: the isotropy groups of the torus on
  the orbit spaces agree.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Theorem 1.5.
-/

public section

noncomputable section

open Function Module MulAction Set
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### The kernel of a presentation -/

section Presentation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {ET HT : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [FiniteDimensional ℝ ET]
  [TopologicalSpace HT] {IT : ModelWithCorners ℝ ET HT}
  {T : Type*} [TopologicalSpace T] [ChartedSpace HT T] [CommGroup T] [LieGroup IT ∞ T]
  {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  [MulAction G P] [ContMDiffSMul I IP ∞ G P]
  {σ : SmoothTwoForm IP P} {π : G →* T} {μ : P → Dual ℝ (GroupLieAlgebra IT T)}

/-- **The form of a toric orbifold presentation is transversely symplectic** for the kernel `K` of
the homomorphism to the torus, with any structure of embedded Lie subgroup on `K`: it is the
pullback of a symplectic form on the orbifold `P / K`. -/
theorem IsToricOrbifoldPresentation.isTransverselySymplectic_ker
    (h : σ.IsToricOrbifoldPresentation I π μ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (d : Lie.EmbeddedLieSubgroupData I π.ker F) :
    letI := d.chartedSpace
    haveI := d.lieGroup
    haveI := d.contMDiffSMul (I'' := IP) (M := P)
    σ.IsTransverselySymplectic 𝓘(ℝ, F) π.ker :=
  letI := d.chartedSpace
  haveI := d.lieGroup
  haveI := d.contMDiffSMul (I'' := IP) (M := P)
  { isClosed := h.isClosed
    mpullback_smul := fun k ↦ h.mpullback_smul k
    ker_bilinFormAt := h.ker_bilinFormAt_eq_orbitTangent d
    isotropy_eq_bot := h.isotropy_ker_eq_bot d }

omit [FiniteDimensional ℝ ET] in
/-- **Dimensions of a presentation.** The manifold `P` of a toric orbifold presentation has the
dimension of the kernel `K` of the homomorphism to the torus plus `2 dim T`. -/
theorem IsToricOrbifoldPresentation.finrank_eq_finrank_ker_add
    (h : σ.IsToricOrbifoldPresentation I π μ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (d : Lie.EmbeddedLieSubgroupData I π.ker F) :
    finrank ℝ EP = finrank ℝ F + 2 * finrank ℝ ET := by
  have hP := h.finrank_eq
  have hK := Subgroup.finrank_add_finrank_of_ker_eq ⟨π, h.contMDiff_hom⟩ rfl h.surjective_hom
    h.surjective_groupLieAlgebraMap d
  omega

end Presentation

/-! ### Isomorphisms -/

variable {ET HT : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET]
  [TopologicalSpace HT] {IT : ModelWithCorners ℝ ET HT}
  {T : Type*} [TopologicalSpace T] [ChartedSpace HT T] [CommGroup T]
  {G₁ G₂ G₃ : Type*} [Group G₁] [Group G₂] [Group G₃]
  {E₁ H₁ P₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace P₁] [ChartedSpace H₁ P₁] [IsManifold I₁ ∞ P₁]
  [MulAction G₁ P₁]
  {E₂ H₂ P₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace P₂] [ChartedSpace H₂ P₂] [IsManifold I₂ ∞ P₂]
  [MulAction G₂ P₂]
  {E₃ H₃ P₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃]
  {I₃ : ModelWithCorners ℝ E₃ H₃} [TopologicalSpace P₃] [ChartedSpace H₃ P₃] [IsManifold I₃ ∞ P₃]
  [MulAction G₃ P₃]

/-- **Maps of symplectic toric orbifolds.** Let `(σᵢ, πᵢ : Gᵢ → T, μᵢ)`, for `i = 1, 2`, present two
symplectic toric orbifolds `Pᵢ / Kᵢ` for the torus `T`, where `Kᵢ` is the kernel of `πᵢ`. A map
`φ : P₁ / K₁ → P₂ / K₂` is a map of toric orbifolds when it is symplectic, `T`-equivariant and
matches the moment maps. For instance, the inclusion of a `T`-invariant open subset is one. -/
structure IsToricOrbifoldMap (σ₁ : SmoothTwoForm I₁ P₁) (π₁ : G₁ →* T)
    (μ₁ : P₁ → Dual ℝ (GroupLieAlgebra IT T)) (σ₂ : SmoothTwoForm I₂ P₂) (π₂ : G₂ →* T)
    (μ₂ : P₂ → Dual ℝ (GroupLieAlgebra IT T))
    (φ : Quotient (orbitRel π₁.ker P₁) → Quotient (orbitRel π₂.ker P₂)) : Prop where
  /-- Near every point the map has a smooth lift that pulls `σ₂` back to `σ₁`. -/
  isOrbitSpaceSymplecticMap : IsOrbitSpaceSymplecticMap σ₁ σ₂ φ
  /-- The map commutes with the actions of the torus on the orbit spaces. -/
  mk_smul {g₁ : G₁} {g₂ : G₂} (hg : π₁ g₁ = π₂ g₂) {x₁ : P₁} {x₂ : P₂}
    (hx : φ (Quotient.mk _ x₁) = Quotient.mk _ x₂) :
    φ (Quotient.mk _ (g₁ • x₁)) = Quotient.mk _ (g₂ • x₂)
  /-- The map matches the moment maps. -/
  apply_eq {x₁ : P₁} {x₂ : P₂} (hx : φ (Quotient.mk _ x₁) = Quotient.mk _ x₂) : μ₁ x₁ = μ₂ x₂

/-- **Isomorphisms of symplectic toric orbifolds.** Let `(σᵢ, πᵢ : Gᵢ → T, μᵢ)`, for `i = 1, 2`,
present two symplectic toric orbifolds `Pᵢ / Kᵢ` for the torus `T`, where `Kᵢ` is the kernel of
`πᵢ`. A bijection `φ : P₁ / K₁ ≃ P₂ / K₂` is an isomorphism of toric orbifolds when it is
symplectic, `T`-equivariant and matches the moment maps. -/
structure IsToricOrbifoldIso (σ₁ : SmoothTwoForm I₁ P₁) (π₁ : G₁ →* T)
    (μ₁ : P₁ → Dual ℝ (GroupLieAlgebra IT T)) (σ₂ : SmoothTwoForm I₂ P₂) (π₂ : G₂ →* T)
    (μ₂ : P₂ → Dual ℝ (GroupLieAlgebra IT T))
    (φ : Quotient (orbitRel π₁.ker P₁) ≃ Quotient (orbitRel π₂.ker P₂)) : Prop
    extends IsToricOrbifoldMap σ₁ π₁ μ₁ σ₂ π₂ μ₂ φ

variable {σ₁ : SmoothTwoForm I₁ P₁} {π₁ : G₁ →* T} {μ₁ : P₁ → Dual ℝ (GroupLieAlgebra IT T)}
  {σ₂ : SmoothTwoForm I₂ P₂} {π₂ : G₂ →* T} {μ₂ : P₂ → Dual ℝ (GroupLieAlgebra IT T)}
  {σ₃ : SmoothTwoForm I₃ P₃} {π₃ : G₃ →* T} {μ₃ : P₃ → Dual ℝ (GroupLieAlgebra IT T)}
  {φ : Quotient (orbitRel π₁.ker P₁) ≃ Quotient (orbitRel π₂.ker P₂)}
  {ψ : Quotient (orbitRel π₂.ker P₂) ≃ Quotient (orbitRel π₃.ker P₃)}

/-- A map of the orbit spaces is a map of toric orbifolds exactly when it is a morphism over the set
of all moment values. -/
theorem isToricOrbifoldMap_iff_isToricOrbifoldMapOn_univ
    {φ : Quotient (orbitRel π₁.ker P₁) → Quotient (orbitRel π₂.ker P₂)} :
    IsToricOrbifoldMap σ₁ π₁ μ₁ σ₂ π₂ μ₂ φ ↔ IsToricOrbifoldMapOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ univ φ where
  mp h :=
    { exists_lift := fun _ ↦ isOrbitSpaceSymplecticMap_iff.1 h.isOrbitSpaceSymplecticMap _
      mk_smul := fun hg _ _ _ hx ↦ h.mk_smul hg hx
      apply_eq := fun _ hx ↦ h.apply_eq hx }
  mpr h :=
    { isOrbitSpaceSymplecticMap :=
        isOrbitSpaceSymplecticMap_iff.2 fun _ ↦ h.exists_lift (mem_univ _)
      mk_smul := fun hg _ _ hx ↦ h.mk_smul hg (mem_univ _) hx
      apply_eq := fun hx ↦ h.apply_eq (mem_univ _) hx }

namespace IsToricOrbifoldMap

/-- **Maps from global lifts.** Let `f : P₁ → P₂` be a smooth map with `f^* σ₂ = σ₁` and
`μ₂ ∘ f = μ₁`, equivariant along a homomorphism `χ : G₁ → G₂` over the torus, where `μ₂` is
invariant. A map of the orbit spaces lifted by `f` is a map of toric orbifolds. -/
theorem of_isSymplecticMap {φ : Quotient (orbitRel π₁.ker P₁) → Quotient (orbitRel π₂.ker P₂)}
    (hμ₂ : ∀ (g : G₂) x, μ₂ (g • x) = μ₂ x)
    {f : P₁ → P₂} (hf : ContMDiff I₁ I₂ ∞ f) (hfσ : σ₁.IsSymplecticMap σ₂ f) (χ : G₁ →* G₂)
    (hχ : ∀ g, π₂ (χ g) = π₁ g) (hfχ : ∀ g x, f (g • x) = χ g • f x)
    (hfμ : ∀ x, μ₂ (f x) = μ₁ x) (hφ : ∀ x, φ (Quotient.mk _ x) = Quotient.mk _ (f x)) :
    IsToricOrbifoldMap σ₁ π₁ μ₁ σ₂ π₂ μ₂ φ :=
  isToricOrbifoldMap_iff_isToricOrbifoldMapOn_univ.2 (.of_isSymplecticMapOn hμ₂ isOpen_univ
    hf.contMDiffOn (isSymplecticMapOn_univ.2 hfσ) χ hχ (fun g x _ ↦ ⟨mem_univ _, hfχ g x⟩)
    (fun x _ ↦ hfμ x) (fun x _ ↦ hφ x) (subset_univ _))

/-- Composites of maps of toric orbifolds are maps of toric orbifolds. -/
theorem comp {φ : Quotient (orbitRel π₁.ker P₁) → Quotient (orbitRel π₂.ker P₂)}
    {ψ : Quotient (orbitRel π₂.ker P₂) → Quotient (orbitRel π₃.ker P₃)}
    (hψ : IsToricOrbifoldMap σ₂ π₂ μ₂ σ₃ π₃ μ₃ ψ) (hφ : IsToricOrbifoldMap σ₁ π₁ μ₁ σ₂ π₂ μ₂ φ)
    (hπ₂ : Surjective π₂) : IsToricOrbifoldMap σ₁ π₁ μ₁ σ₃ π₃ μ₃ (ψ ∘ φ) :=
  isToricOrbifoldMap_iff_isToricOrbifoldMapOn_univ.2
    ((isToricOrbifoldMap_iff_isToricOrbifoldMapOn_univ.1 hψ).comp
      (isToricOrbifoldMap_iff_isToricOrbifoldMapOn_univ.1 hφ) hπ₂)

end IsToricOrbifoldMap

/-- **Isomorphisms from global lifts.** Let `f : P₁ → P₂` be a smooth map with `f^* σ₂ = σ₁` and
`μ₂ ∘ f = μ₁`, equivariant along a homomorphism `χ : G₁ → G₂` over the torus, where `μ₂` is
invariant. A bijection of the orbit spaces lifted by `f` is an isomorphism of toric orbifolds. -/
theorem isToricOrbifoldIso_of_isSymplecticMap (hμ₂ : ∀ (g : G₂) x, μ₂ (g • x) = μ₂ x)
    {f : P₁ → P₂} (hf : ContMDiff I₁ I₂ ∞ f) (hfσ : σ₁.IsSymplecticMap σ₂ f) (χ : G₁ →* G₂)
    (hχ : ∀ g, π₂ (χ g) = π₁ g) (hfχ : ∀ g x, f (g • x) = χ g • f x)
    (hfμ : ∀ x, μ₂ (f x) = μ₁ x) (hφ : ∀ x, φ (Quotient.mk _ x) = Quotient.mk _ (f x)) :
    IsToricOrbifoldIso σ₁ π₁ μ₁ σ₂ π₂ μ₂ φ :=
  ⟨.of_isSymplecticMap hμ₂ hf hfσ χ hχ hfχ hfμ hφ⟩

/-- **Isomorphisms are the bijective morphisms.** A bijection of the orbit spaces is an isomorphism
of toric orbifolds exactly when it is a morphism over the set of all moment values. -/
theorem isToricOrbifoldIso_iff_isToricOrbifoldMapOn_univ :
    IsToricOrbifoldIso σ₁ π₁ μ₁ σ₂ π₂ μ₂ φ ↔ IsToricOrbifoldMapOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ univ φ :=
  ⟨fun h ↦ isToricOrbifoldMap_iff_isToricOrbifoldMapOn_univ.1 h.toIsToricOrbifoldMap,
    fun h ↦ ⟨isToricOrbifoldMap_iff_isToricOrbifoldMapOn_univ.2 h⟩⟩

namespace IsToricOrbifoldIso

/-- An isomorphism of toric orbifolds is a morphism over every set of moment values. -/
theorem isToricOrbifoldMapOn (hφ : IsToricOrbifoldIso σ₁ π₁ μ₁ σ₂ π₂ μ₂ φ)
    (U : Set (Dual ℝ (GroupLieAlgebra IT T))) : IsToricOrbifoldMapOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ U φ :=
  (isToricOrbifoldIso_iff_isToricOrbifoldMapOn_univ.1 hφ).mono (subset_univ U)

/-- The identity is an automorphism of a toric orbifold whose moment map is invariant. -/
protected theorem refl (σ₁ : SmoothTwoForm I₁ P₁) (π₁ : G₁ →* T)
    (hμ₁ : ∀ (g : G₁) x, μ₁ (g • x) = μ₁ x) :
    IsToricOrbifoldIso σ₁ π₁ μ₁ σ₁ π₁ μ₁ (Equiv.refl _) :=
  isToricOrbifoldIso_of_isSymplecticMap hμ₁ contMDiff_id (isSymplecticMap_id σ₁) (MonoidHom.id G₁)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) fun _ ↦ rfl

/-- Composites of isomorphisms of toric orbifolds are isomorphisms. -/
protected theorem trans (hφ : IsToricOrbifoldIso σ₁ π₁ μ₁ σ₂ π₂ μ₂ φ)
    (hψ : IsToricOrbifoldIso σ₂ π₂ μ₂ σ₃ π₃ μ₃ ψ) (hπ₂ : Surjective π₂) :
    IsToricOrbifoldIso σ₁ π₁ μ₁ σ₃ π₃ μ₃ (φ.trans ψ) :=
  ⟨hψ.toIsToricOrbifoldMap.comp hφ.toIsToricOrbifoldMap hπ₂⟩

/-- **The moment image is an invariant of the toric orbifold.** -/
theorem range_eq (hφ : IsToricOrbifoldIso σ₁ π₁ μ₁ σ₂ π₂ μ₂ φ) : range μ₁ = range μ₂ := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x₁, rfl⟩
    obtain ⟨x₂, hx₂⟩ := Quotient.exists_rep (φ (Quotient.mk _ x₁))
    exact ⟨x₂, (hφ.apply_eq hx₂.symm).symm⟩
  · rintro _ ⟨x₂, rfl⟩
    obtain ⟨x₁, hx₁⟩ := Quotient.exists_rep (φ.symm (Quotient.mk _ x₂))
    exact ⟨x₁, hφ.apply_eq ((φ.symm_apply_eq.1 hx₁.symm).symm)⟩

/-- **The isotropy groups of the torus are invariants of the toric orbifold.** The isotropy group in
`T` of the class of `x` in `P / K` is the image of the stabilizer of `x` in `G`. -/
theorem map_stabilizer_eq (hφ : IsToricOrbifoldIso σ₁ π₁ μ₁ σ₂ π₂ μ₂ φ) (hπ₁ : Surjective π₁)
    (hπ₂ : Surjective π₂) {x₁ : P₁} {x₂ : P₂} (hx : φ (Quotient.mk _ x₁) = Quotient.mk _ x₂) :
    (stabilizer G₁ x₁).map π₁ = (stabilizer G₂ x₂).map π₂ := by
  ext t
  obtain ⟨g₁, rfl⟩ := hπ₁ t
  obtain ⟨g₂, hg⟩ := hπ₂ (π₁ g₁)
  rw [π₁.apply_mem_map_stabilizer_iff, ← hg, π₂.apply_mem_map_stabilizer_iff,
    ← hφ.mk_smul hg.symm hx, ← hx, φ.apply_eq_iff_eq]

end IsToricOrbifoldIso

/-! ### Isomorphisms between presentations -/

variable {EG₁ HG₁ : Type*} [NormedAddCommGroup EG₁] [NormedSpace ℝ EG₁] [FiniteDimensional ℝ EG₁]
  [TopologicalSpace HG₁] {J₁ : ModelWithCorners ℝ EG₁ HG₁} [TopologicalSpace G₁]
  [ChartedSpace HG₁ G₁] [LieGroup J₁ ∞ G₁] [ContMDiffSMul J₁ I₁ ∞ G₁ P₁]
  {EG₂ HG₂ : Type*} [NormedAddCommGroup EG₂] [NormedSpace ℝ EG₂] [FiniteDimensional ℝ EG₂]
  [TopologicalSpace HG₂] {J₂ : ModelWithCorners ℝ EG₂ HG₂} [TopologicalSpace G₂]
  [ChartedSpace HG₂ G₂] [LieGroup J₂ ∞ G₂] [ContMDiffSMul J₂ I₂ ∞ G₂ P₂]
  [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] [LieGroup IT ∞ T]

variable [FiniteDimensional ℝ ET] [J₁.Boundaryless] [J₂.Boundaryless] [I₁.Boundaryless]

namespace IsToricOrbifoldMapOn

variable {U : Set (Dual ℝ (GroupLieAlgebra IT T))}
  {φ : Quotient (orbitRel π₁.ker P₁) → Quotient (orbitRel π₂.ker P₂)}

/-- **Inverses of morphisms of toric orbifolds are morphisms.** Let `φ` be a morphism of toric
orbifolds over `U`, where the preimage of `U` in `P₁` is open, which maps the part of `P₁ / K₁` over
`U` onto the part of `P₂ / K₂` over `U`. A map `ψ` which inverts `φ` over `U` is a morphism over
`U`. That it has smooth local lifts uses that both orbifolds have dimension `2 dim T`. -/
theorem of_leftInverse (hφ : IsToricOrbifoldMapOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ U φ)
    (h₁ : σ₁.IsToricOrbifoldPresentation J₁ π₁ μ₁) (h₂ : σ₂.IsToricOrbifoldPresentation J₂ π₂ μ₂)
    (hU : IsOpen (μ₁ ⁻¹' U)) {ψ : Quotient (orbitRel π₂.ker P₂) → Quotient (orbitRel π₁.ker P₁)}
    (hψ : ∀ x, μ₁ x ∈ U → ψ (φ (Quotient.mk _ x)) = Quotient.mk _ x)
    (hsurj : ∀ y, μ₂ y ∈ U → ∃ x, μ₁ x ∈ U ∧ φ (Quotient.mk _ x) = Quotient.mk _ y) :
    IsToricOrbifoldMapOn σ₂ π₂ μ₂ σ₁ π₁ μ₁ U ψ := by
  have := h₁.properSMul_ker
  have : T2Space G₁ := J₁.t2Space_of_lieGroup ∞
  have : T2Space G₂ := J₂.t2Space_of_lieGroup ∞
  -- The kernels are embedded Lie subgroups, of codimension `dim T`.
  let d₁ := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := J₁) h₁.isClosed_ker
  let d₂ := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := J₂) h₂.isClosed_ker
  have := d₁.finiteDimensional
  have := d₂.finiteDimensional
  let _ := d₁.chartedSpace
  let _ := d₂.chartedSpace
  have := d₁.lieGroup
  have := d₂.lieGroup
  have := d₁.contMDiffSMul (I'' := I₁) (M := P₁)
  have := d₂.contMDiffSMul (I'' := I₂) (M := P₂)
  -- If `ψ` maps the class of `y` over `U` to that of `x`, then `φ` maps the class of `x` to it.
  have key {y : P₂} {x : P₁} (hy : μ₂ y ∈ U) (hyx : ψ (Quotient.mk _ y) = Quotient.mk _ x) :
      μ₁ x ∈ U ∧ φ (Quotient.mk _ x) = Quotient.mk _ y := by
    obtain ⟨z, hz, hzy⟩ := hsurj y hy
    have hzx : Quotient.mk (orbitRel π₁.ker P₁) z = Quotient.mk _ x :=
      (hψ z hz).symm.trans ((congrArg ψ hzy).trans hyx)
    refine ⟨?_, hzx ▸ hzy⟩
    obtain ⟨k, rfl⟩ := MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.1 hzx
    rwa [Subgroup.smul_def, h₁.apply_smul_eq]
  refine ⟨fun {y} hy ↦ ?_, fun {g₂ g₁} hg y x hy hyx ↦ ?_, fun hy hyx ↦ ?_⟩
  · obtain ⟨x, hx, hxy⟩ := hsurj y hy
    obtain ⟨W, hW, hxW, f, hf, hfσ, hfφ⟩ := hφ.exists_lift hx
    exact exists_contMDiffOn_isSymplecticMapOn_of_leftInverse
      (h₁.isTransverselySymplectic_ker d₁) (h₂.isTransverselySymplectic_ker d₂)
      (by rw [h₁.finrank_eq_finrank_ker_add d₁, h₂.finrank_eq_finrank_ker_add d₂]; omega)
      (hW.inter hU) ⟨hxW, hx⟩ (hf.mono inter_subset_left) (hfσ.mono inter_subset_left)
      (fun z hz ↦ hfφ z hz.1) (fun z hz ↦ hψ z hz.2) hxy
  · obtain ⟨hx, hxy⟩ := key hy hyx
    rw [← hφ.mk_smul hg.symm hx hxy]
    exact hψ _ (by rwa [h₁.apply_smul_eq])
  · obtain ⟨hx, hxy⟩ := key hy hyx
    exact (hφ.apply_eq hx hxy).symm

/-- **Bijective morphisms over an open set of moment values are invertible.** Let `φ` be a morphism
of toric orbifolds over `U`, where the preimage of `U` in `P₁` is open, which maps the part of
`P₁ / K₁` over `U` bijectively onto the part of `P₂ / K₂` over `U`. Then `φ` is an isomorphism over
`U`: it has an inverse `ψ` over `U` which is a morphism. -/
theorem exists_inverse [Nonempty P₁] (hφ : IsToricOrbifoldMapOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ U φ)
    (h₁ : σ₁.IsToricOrbifoldPresentation J₁ π₁ μ₁) (h₂ : σ₂.IsToricOrbifoldPresentation J₂ π₂ μ₂)
    (hU : IsOpen (μ₁ ⁻¹' U)) (hinj : InjOn φ (Quotient.mk _ '' (μ₁ ⁻¹' U)))
    (hsurj : ∀ y, μ₂ y ∈ U → ∃ x, μ₁ x ∈ U ∧ φ (Quotient.mk _ x) = Quotient.mk _ y) :
    ∃ ψ : Quotient (orbitRel π₂.ker P₂) → Quotient (orbitRel π₁.ker P₁),
      IsToricOrbifoldIsoOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ U φ ψ := by
  have : Nonempty (Quotient (orbitRel π₁.ker P₁)) := .map (Quotient.mk _) ‹_›
  have hψ (x) (hx : μ₁ x ∈ U) :
      invFunOn φ (Quotient.mk _ '' (μ₁ ⁻¹' U)) (φ (Quotient.mk _ x)) = Quotient.mk _ x :=
    hinj.leftInvOn_invFunOn (mem_image_of_mem _ hx)
  refine ⟨_, hφ, hφ.of_leftInverse h₁ h₂ hU hψ hsurj, hψ _, fun {y} hy ↦ ?_⟩
  obtain ⟨x, hx, hxy⟩ := hsurj y hy
  rw [← hxy, hψ x hx]

end IsToricOrbifoldMapOn

namespace IsToricOrbifoldIso

/-- **The inverse of an isomorphism of toric orbifolds is an isomorphism.** That it has smooth local
lifts uses that both orbifolds have dimension `2 dim T`. -/
protected theorem symm (hφ : IsToricOrbifoldIso σ₁ π₁ μ₁ σ₂ π₂ μ₂ φ)
    (h₁ : σ₁.IsToricOrbifoldPresentation J₁ π₁ μ₁)
    (h₂ : σ₂.IsToricOrbifoldPresentation J₂ π₂ μ₂) :
    IsToricOrbifoldIso σ₂ π₂ μ₂ σ₁ π₁ μ₁ φ.symm :=
  isToricOrbifoldIso_iff_isToricOrbifoldMapOn_univ.2 <|
    (isToricOrbifoldIso_iff_isToricOrbifoldMapOn_univ.1 hφ).of_leftInverse h₁ h₂ isOpen_univ
      (fun _ _ ↦ φ.symm_apply_apply _) fun y _ ↦ by
        obtain ⟨x, hx⟩ := Quotient.exists_rep (φ.symm (Quotient.mk _ y))
        exact ⟨x, mem_univ _, by rw [hx, φ.apply_symm_apply]⟩

/-- An isomorphism of toric orbifolds and its inverse are an isomorphism over every set of moment
values. -/
theorem isToricOrbifoldIsoOn (hφ : IsToricOrbifoldIso σ₁ π₁ μ₁ σ₂ π₂ μ₂ φ)
    (h₁ : σ₁.IsToricOrbifoldPresentation J₁ π₁ μ₁)
    (h₂ : σ₂.IsToricOrbifoldPresentation J₂ π₂ μ₂) (U : Set (Dual ℝ (GroupLieAlgebra IT T))) :
    IsToricOrbifoldIsoOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ U φ φ.symm :=
  ⟨hφ.isToricOrbifoldMapOn U, (hφ.symm h₁ h₂).isToricOrbifoldMapOn U,
    fun _ ↦ φ.symm_apply_apply _, fun _ ↦ φ.apply_symm_apply _⟩

/-- **The orders of the orbifold isotropy groups are invariants of the toric orbifold.** The
isotropy group of the orbifold `P / K` at the class of `x` is the stabilizer of `x` in the kernel
`K` of the homomorphism to the torus. In particular the labels of the moment polytope, the orders of
these groups over its open facets, are invariants. This is
`TauCeti.SmoothTwoForm.IsOrbitSpaceSymplecticMap.natCard_stabilizer_eq` for the kernels. -/
theorem natCard_stabilizer_ker_eq [I₂.Boundaryless] (hφ : IsToricOrbifoldIso σ₁ π₁ μ₁ σ₂ π₂ μ₂ φ)
    (h₁ : σ₁.IsToricOrbifoldPresentation J₁ π₁ μ₁)
    (h₂ : σ₂.IsToricOrbifoldPresentation J₂ π₂ μ₂) {x₁ : P₁} {x₂ : P₂}
    (hx : φ (Quotient.mk _ x₁) = Quotient.mk _ x₂) :
    Nat.card (stabilizer π₁.ker x₁) = Nat.card (stabilizer π₂.ker x₂) := by
  have := h₁.properSMul_ker
  have := h₂.properSMul_ker
  have : T2Space G₁ := J₁.t2Space_of_lieGroup ∞
  have : T2Space G₂ := J₂.t2Space_of_lieGroup ∞
  -- The kernels are embedded Lie subgroups, of codimension `dim T`.
  let d₁ := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := J₁) h₁.isClosed_ker
  let d₂ := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := J₂) h₂.isClosed_ker
  have := d₁.finiteDimensional
  have := d₂.finiteDimensional
  let _ := d₁.chartedSpace
  let _ := d₂.chartedSpace
  have := d₁.lieGroup
  have := d₂.lieGroup
  have := d₁.contMDiffSMul (I'' := I₁) (M := P₁)
  have := d₂.contMDiffSMul (I'' := I₂) (M := P₂)
  exact hφ.isOrbitSpaceSymplecticMap.natCard_stabilizer_eq (h₁.isTransverselySymplectic_ker d₁)
    (h₂.isTransverselySymplectic_ker d₂)
    (by rw [h₁.finrank_eq_finrank_ker_add d₁, h₂.finrank_eq_finrank_ker_add d₂]; omega)
    h₁.dense_setOf_stabilizer_ker_eq_bot h₂.dense_setOf_stabilizer_ker_eq_bot hx

end IsToricOrbifoldIso

end TauCeti.SmoothTwoForm
