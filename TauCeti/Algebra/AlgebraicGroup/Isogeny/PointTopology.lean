/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.FieldTheory.Galois.OpenSubgroup
public import TauCeti.Topology.Algebra.Group.Covering
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.RingTheory.Finite.FiberPoints
import TauCeti.Topology.Algebra.PointTopology.Integral
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Isogenies are covering maps on points, and Galois representations lift through them

Let `f : G₂ → G₁` be an isogeny of affine groups over a commutative ring `k`, and let `K` be an
algebraically closed normed field over `k`, for instance an algebraic closure of `ℚ_ℓ`. For the
topology of pointwise convergence, the homomorphism `G₂(K) → G₁(K)` is a covering map with finite
kernel (`TauCeti.CommHopfAlgCat.IsIsogeny.isQuotientCoveringMap_mapDomain`). It is proper because
the coordinate map of `f` is integral, and surjective because `f` is faithfully flat, so it is a
quotient map; its kernel is finite, hence discrete. The field `K` need not be complete, `f` need not
be separable, and its kernel need not be central.

A continuous homomorphism from a nonarchimedean group to the target of a covering homomorphism lifts
on an open subgroup. For Galois groups this gives the following. Let `L / F` be a field extension
and `σ : Gal(L/F) → G₁(K)` a continuous homomorphism. Then there is a finite extension `E` of `F` in
`L` such that the restriction of `σ` to `Gal(L/E)` lifts to a continuous homomorphism with values in
`G₂(K)` (`TauCeti.CommHopfAlgCat.IsIsogeny.exists_intermediateField_lift`), and any two such lifts
agree after a further finite extension (`BialgHom.exists_intermediateField_lift_eq`). In general `σ`
itself has no lift: for the central isogeny `SL₂ → PGL₂` the obstruction is a class in
`H²(Gal(L/F), {±1})`.

By `TauCeti.CommHopfAlgCat.IsIsogeny.coordinateMap` this applies to the isogeny `D_sc ⋊ Γ → D ⋊ Γ`
from the L-group of the adjoint group of a semisimple group `G` to the L-group of `G`, where `D` is
the dual group of `G`, `D_sc` is its simply connected cover, and `Γ` is a finite Galois group.

## Main results

* `BialgHom.finite_ker_mapDomain` and `BialgHom.isLocallyInjective_mapDomain`: a finite homomorphism
  has finite kernel on points and is locally injective on them.
* `TauCeti.CommHopfAlgCat.IsIsogeny.isQuotientCoveringMap_mapDomain` and
  `TauCeti.CommHopfAlgCat.IsIsogeny.isLocalHomeomorph_mapDomain`: isogenies are covering maps on
  points.
* `TauCeti.CommHopfAlgCat.IsIsogeny.exists_openSubgroup_lift`: lifting over an open subgroup of a
  nonarchimedean group.
* `TauCeti.CommHopfAlgCat.IsIsogeny.exists_intermediateField_lift` and
  `BialgHom.exists_intermediateField_lift_eq`: existence and uniqueness of lifts of Galois
  representations after a finite extension.

## References

* D. Ciubotaru, M. Harris, *Geometric local parameters and the purity of discrete series*, proof of
  Theorem 5.4 and footnote 6, which lifts an ℓ-adic parameter to the L-group of the adjoint group
  over a finite extension.
-/

public section

open Topology WithConv TauCeti.PointTopology

namespace BialgHom

variable {k H₁ H₂ K : Type*} [CommRing k] [CommRing H₁] [Bialgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [CommRing K] [IsDomain K] [Algebra k K] {φ : H₁ →ₐc[k] H₂}

/-- A finite homomorphism from a commutative bialgebra to a commutative Hopf algebra induces a
homomorphism with finite kernel on points with values in a domain. -/
theorem finite_ker_mapDomain (hφ : φ.toAlgHom.Finite) : Finite (mapDomain (A := K) φ).ker := by
  refine Set.Finite.to_subtype (((hφ.finite_setOf_comp_eq
    ((Algebra.ofId k K).comp (Bialgebra.counitAlgHom k H₁))).preimage
      ofConv_injective.injOn).subset fun x hx ↦ ?_)
  simpa [mapDomain_apply, AlgHom.convOne_def] using congrArg ofConv (MonoidHom.mem_ker.1 hx)

/-- A finite homomorphism from a commutative bialgebra to a commutative Hopf algebra induces a
locally injective homomorphism on points with values in a Hausdorff topological domain. -/
theorem isLocallyInjective_mapDomain [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    (hφ : φ.toAlgHom.Finite) : IsLocallyInjective (mapDomain (A := K) φ) :=
  have := finite_ker_mapDomain (K := K) hφ
  MonoidHom.isLocallyInjective_of_isDiscrete_ker _ (Set.toFinite _).isDiscrete

/-- **Uniqueness of lifts after a finite extension.** Let `σ₁'` and `σ₂'` be continuous lifts
through a finite homomorphism, for instance an isogeny, of the restrictions of `σ` to `Gal(L/E₁)`
and `Gal(L/E₂)`, for finite extensions `E₁` and `E₂` of `F` in `L`. Then `σ₁'` and `σ₂'` agree on
`Gal(L/E)` for a finite extension `E` containing `E₁` and `E₂`. -/
theorem exists_intermediateField_lift_eq [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    {F L : Type*} [Field F] [Field L] [Algebra F L] (hφ : φ.toAlgHom.Finite)
    {σ : Gal(L/F) → WithConv (H₁ →ₐ[k] K)} {E₁ E₂ : IntermediateField F L}
    [FiniteDimensional F E₁] [FiniteDimensional F E₂]
    {σ₁' : E₁.fixingSubgroup →ₜ* WithConv (H₂ →ₐ[k] K)}
    {σ₂' : E₂.fixingSubgroup →ₜ* WithConv (H₂ →ₐ[k] K)}
    (h₁ : ∀ γ, mapDomain φ (σ₁' γ) = σ γ)
    (h₂ : ∀ γ, mapDomain φ (σ₂' γ) = σ γ) :
    ∃ E : IntermediateField F L, FiniteDimensional F E ∧ ∃ (hE₁ : E₁ ≤ E) (hE₂ : E₂ ≤ E),
      ∀ γ : E.fixingSubgroup,
        σ₁' (Subgroup.inclusion (E₁.fixingSubgroup_antitone hE₁) γ) =
          σ₂' (Subgroup.inclusion (E₂.fixingSubgroup_antitone hE₂) γ) := by
  let E₀ := E₁ ⊔ E₂
  have hE₁ : E₀.fixingSubgroup ≤ E₁.fixingSubgroup := E₁.fixingSubgroup_antitone le_sup_left
  have hE₂ : E₀.fixingSubgroup ≤ E₂.fixingSubgroup := E₂.fixingSubgroup_antitone le_sup_right
  let ψ₁ := σ₁'.toMonoidHom.comp (Subgroup.inclusion hE₁)
  let ψ₂ := σ₂'.toMonoidHom.comp (Subgroup.inclusion hE₂)
  have hopen : IsOpen (ψ₁.eqLocus ψ₂ : Set E₀.fixingSubgroup) :=
    (isLocallyInjective_mapDomain (K := K) hφ).isOpen_eqLocus
      (σ₁'.continuous_toFun.comp (continuous_inclusion hE₁))
      (σ₂'.continuous_toFun.comp (continuous_inclusion hE₂))
      (funext fun γ ↦ (h₁ (Subgroup.inclusion hE₁ γ)).trans (h₂ (Subgroup.inclusion hE₂ γ)).symm)
  -- the open subgroup of `Gal(L/E₀)` on which the lifts agree contains some `Gal(L/E₃)`
  obtain ⟨E₃, _, hE₃⟩ := (krullTopology_mem_nhds_one_iff F L _).mp
    ((E₀.fixingSubgroup_isOpen.isOpenMap_subtypeVal _ hopen).mem_nhds ⟨1, one_mem _, rfl⟩)
  refine ⟨E₀ ⊔ E₃, inferInstance, le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left,
    fun γ ↦ ?_⟩
  obtain ⟨δ, hδ, hδγ⟩ := hE₃ (E₃.fixingSubgroup_antitone le_sup_right γ.property)
  obtain rfl : δ = Subgroup.inclusion (E₀.fixingSubgroup_antitone le_sup_left) γ :=
    Subtype.ext hδγ
  exact hδ

end BialgHom

namespace TauCeti.CommHopfAlgCat.IsIsogeny

universe u v

variable {k : Type u} [CommRing k] {H₁ H₂ : _root_.CommHopfAlgCat.{v} k} {f : H₁ ⟶ H₂}
  {K : Type*} [NormedField K] [IsAlgClosed K] [Algebra k K]

/-- **Isogenies are covering maps on points.** On points with values in an algebraically closed
normed field, an isogeny is the quotient covering map by its finite kernel. -/
theorem isQuotientCoveringMap_mapDomain (hf : IsIsogeny f) :
    IsQuotientCoveringMap (BialgHom.mapDomain (A := K) f.hom)
      (BialgHom.mapDomain (A := K) f.hom).ker := by
  have hproper := f.hom.isProperMap_mapDomain_of_isIntegral (K := K) hf.finite.to_isIntegral
  have := BialgHom.finite_ker_mapDomain (K := K) hf.finite
  exact (hproper.isClosedMap.isQuotientMap hproper.continuous
    (hf.mapPointsFunctor_app_surjective K)).isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
      (Set.toFinite _).isDiscrete

/-- An isogeny is a local homeomorphism on points with values in an algebraically closed normed
field. -/
theorem isLocalHomeomorph_mapDomain (hf : IsIsogeny f) :
    IsLocalHomeomorph (BialgHom.mapDomain (A := K) f.hom) :=
  hf.isQuotientCoveringMap_mapDomain.isLocalHomeomorph

/-- A continuous homomorphism from a nonarchimedean group, for instance a profinite group, to the
points of the target of an isogeny lifts through the isogeny on an open subgroup. -/
theorem exists_openSubgroup_lift (hf : IsIsogeny f) {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [NonarchimedeanGroup Γ] (σ : Γ →ₜ* WithConv (H₁ →ₐ[k] K)) :
    ∃ (U : OpenSubgroup Γ) (σ' : U →ₜ* WithConv (H₂ →ₐ[k] K)),
      ∀ u : U, BialgHom.mapDomain f.hom (σ' u) = σ u :=
  MonoidHom.exists_openSubgroup_lift_of_isLocalHomeomorph hf.isLocalHomeomorph_mapDomain σ

section Galois

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- **Lifting a Galois representation through an isogeny after a finite extension.** Let `σ` be a
continuous homomorphism from `Gal(L/F)` to the points of the target of an isogeny, with values in an
algebraically closed normed field. Then there is a finite extension `E` of `F` in `L` such that the
restriction of `σ` to `Gal(L/E)` lifts to a continuous homomorphism to the points of the source.

When `L` is a separable closure of `F`, the group `E.fixingSubgroup` is the absolute Galois group of
`E` by `IntermediateField.fixingSubgroupEquivAbsoluteGaloisGroup`. -/
theorem exists_intermediateField_lift (hf : IsIsogeny f)
    (σ : Gal(L/F) →ₜ* WithConv (H₁ →ₐ[k] K)) :
    ∃ E : IntermediateField F L, FiniteDimensional F E ∧
      ∃ σ' : E.fixingSubgroup →ₜ* WithConv (H₂ →ₐ[k] K),
        ∀ γ : E.fixingSubgroup, BialgHom.mapDomain f.hom (σ' γ) = σ γ := by
  obtain ⟨U, σ', hσ'⟩ := hf.exists_openSubgroup_lift σ
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff F L U).mp U.mem_nhds_one
  exact ⟨E, hE, σ'.comp ⟨Subgroup.inclusion hEU, continuous_inclusion hEU⟩, fun γ ↦ hσ' _⟩

end Galois

end TauCeti.CommHopfAlgCat.IsIsogeny
