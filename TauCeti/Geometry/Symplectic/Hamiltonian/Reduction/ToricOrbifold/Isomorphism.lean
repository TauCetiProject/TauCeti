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
* `TauCeti.SmoothTwoForm.IsToricOrbifoldMap.comp`: composites of maps of toric orbifolds.
* `TauCeti.SmoothTwoForm.IsToricOrbifoldMap.of_isSymplecticMap`,
  `TauCeti.SmoothTwoForm.isToricOrbifoldIso_of_isSymplecticMap`: a smooth symplectic map of the
  manifolds that matches the moment maps and is equivariant along a homomorphism of the extensions
  of `T` induces a map of toric orbifolds, which is an isomorphism if it is bijective.
* `TauCeti.SmoothTwoForm.isToricOrbifoldMap_iff_isToricOrbifoldMapOn_univ`,
  `TauCeti.SmoothTwoForm.isToricOrbifoldIso_iff_isToricOrbifoldMapOn_univ`: maps of toric orbifolds
  are the morphisms over all moment values, and isomorphisms are the bijective ones.
* `TauCeti.SmoothTwoForm.IsToricOrbifoldIso.isToricOrbifoldMapOn`: isomorphisms are morphisms over
  every set of moment values.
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
    IsToricOrbifoldMap σ₁ π₁ μ₁ σ₂ π₂ μ₂ φ where
  isOrbitSpaceSymplecticMap := hfσ.isOrbitSpaceSymplecticMap hf fun x ↦ (hφ x).symm
  mk_smul {g₁ g₂} hg {x₁ x₂} hx := by
    rw [hφ] at hx ⊢
    rw [hfχ]
    exact Quotient.sound (π₂.ker.orbitRel_smul_smul_of_inv_mul_mem (by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hχ, hg, inv_mul_cancel]) (Quotient.exact hx))
  apply_eq {x₁ x₂} hx := by
    rw [hφ] at hx
    obtain ⟨k, rfl⟩ := MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.1 hx
    rw [← hfμ, Subgroup.smul_def, hμ₂]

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

namespace IsToricOrbifoldIso

variable [FiniteDimensional ℝ ET] [J₁.Boundaryless] [J₂.Boundaryless] [I₁.Boundaryless]
  [I₂.Boundaryless]

/-- Transverse symplectic geometry of a symplectic bijection between the orbit spaces of two toric
orbifold presentations: its inverse is symplectic and it preserves the orders of the isotropy
groups. -/
private theorem isOrbitSpaceSymplecticMap_symm_and_natCard_eq
    (hφ : IsOrbitSpaceSymplecticMap σ₁ σ₂ φ) (h₁ : σ₁.IsToricOrbifoldPresentation J₁ π₁ μ₁)
    (h₂ : σ₂.IsToricOrbifoldPresentation J₂ π₂ μ₂) :
    IsOrbitSpaceSymplecticMap σ₂ σ₁ φ.symm ∧
      ∀ {x₁ : P₁} {x₂ : P₂}, φ (Quotient.mk _ x₁) = Quotient.mk _ x₂ →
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
  have hP₁ := h₁.finrank_eq
  have hP₂ := h₂.finrank_eq
  have hK₁ := Subgroup.finrank_add_finrank_of_ker_eq ⟨π₁, h₁.contMDiff_hom⟩ rfl h₁.surjective_hom
    h₁.surjective_groupLieAlgebraMap d₁
  have hK₂ := Subgroup.finrank_add_finrank_of_ker_eq ⟨π₂, h₂.contMDiff_hom⟩ rfl h₂.surjective_hom
    h₂.surjective_groupLieAlgebraMap d₂
  have hσ₁ := h₁.isTransverselySymplectic_ker d₁
  have hσ₂ := h₂.isTransverselySymplectic_ker d₂
  exact ⟨hφ.symm hσ₁ hσ₂ (by omega), hφ.natCard_stabilizer_eq hσ₁ hσ₂ (by omega)
    h₁.dense_setOf_stabilizer_ker_eq_bot h₂.dense_setOf_stabilizer_ker_eq_bot⟩

/-- **The inverse of an isomorphism of toric orbifolds is an isomorphism.** That it has smooth local
lifts uses that both orbifolds have dimension `2 dim T`. -/
protected theorem symm (hφ : IsToricOrbifoldIso σ₁ π₁ μ₁ σ₂ π₂ μ₂ φ)
    (h₁ : σ₁.IsToricOrbifoldPresentation J₁ π₁ μ₁)
    (h₂ : σ₂.IsToricOrbifoldPresentation J₂ π₂ μ₂) :
    IsToricOrbifoldIso σ₂ π₂ μ₂ σ₁ π₁ μ₁ φ.symm where
  isOrbitSpaceSymplecticMap :=
    (isOrbitSpaceSymplecticMap_symm_and_natCard_eq hφ.isOrbitSpaceSymplecticMap h₁ h₂).1
  mk_smul hg _ _ hx := φ.symm_apply_eq.2 (hφ.mk_smul hg.symm (φ.symm_apply_eq.1 hx).symm).symm
  apply_eq hx := (hφ.apply_eq (φ.symm_apply_eq.1 hx).symm).symm

/-- **The orders of the orbifold isotropy groups are invariants of the toric orbifold.** The
isotropy group of the orbifold `P / K` at the class of `x` is the stabilizer of `x` in the kernel
`K` of the homomorphism to the torus. In particular the labels of the moment polytope, the orders of
these groups over its open facets, are invariants. This is
`TauCeti.SmoothTwoForm.IsOrbitSpaceSymplecticMap.natCard_stabilizer_eq` for the kernels. -/
theorem natCard_stabilizer_ker_eq (hφ : IsToricOrbifoldIso σ₁ π₁ μ₁ σ₂ π₂ μ₂ φ)
    (h₁ : σ₁.IsToricOrbifoldPresentation J₁ π₁ μ₁)
    (h₂ : σ₂.IsToricOrbifoldPresentation J₂ π₂ μ₂) {x₁ : P₁} {x₂ : P₂}
    (hx : φ (Quotient.mk _ x₁) = Quotient.mk _ x₂) :
    Nat.card (stabilizer π₁.ker x₁) = Nat.card (stabilizer π₂.ker x₂) :=
  (isOrbitSpaceSymplecticMap_symm_and_natCard_eq hφ.isOrbitSpaceSymplecticMap h₁ h₂).2 hx

end IsToricOrbifoldIso

end TauCeti.SmoothTwoForm
