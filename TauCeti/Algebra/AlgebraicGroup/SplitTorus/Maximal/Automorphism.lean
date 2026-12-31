/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Character
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal

/-!
# Automorphisms of a group with a split maximal torus

Let `T` be a parametrized split maximal torus (`TauCeti.SplitMaximalTorus`) of an affine group `G`
over a ring `R`. This file defines two subgroups of the automorphism group of `G`: the automorphisms
which preserve `T`, and those which restrict to the identity on `T`. An automorphism of the first
kind acts on the character lattice of `T`, and the second group is the kernel of this action.

A rational point of `G` which normalizes `T` gives an automorphism of the first kind by conjugation.
Its action on the characters is the one that defines the Weyl group (`BialgHom.weylGroup`). A
rational point of `T` gives an automorphism of the second kind.

Automorphisms are taken on the coordinate Hopf algebra `H` of `G`, so the group `Aut H` is the
opposite of the group of automorphisms of `G`. The product `σ * τ` in `Aut H` is the composite of
coordinate maps `σ ∘ τ`, and it corresponds to the composite `φ ∘ ψ` of lattice actions.

## Main declarations

* `TauCeti.SplitMaximalTorus.stabilizerAut`: the subgroup of the automorphisms which preserve `T`.
  Over a base with connected spectrum they are the automorphisms which preserve the closed subgroup
  (`TauCeti.SplitMaximalTorus.mem_stabilizerAut_iff_comapOfSurjective_eq`).
* `TauCeti.SplitMaximalTorus.characterAction`: their action on the character lattice, determined by
  `TauCeti.SplitMaximalTorus.comapOfIso_eq_reindex_characterAction`.
* `TauCeti.SplitMaximalTorus.fixingAut`: the subgroup of the automorphisms which are the identity on
  `T`, with `TauCeti.SplitMaximalTorus.ker_characterAction`.
* `TauCeti.SplitMaximalTorus.comapOfIso_eq_comapOfIso_iff`: two isomorphisms have the same
  restriction to `T` exactly when they differ by such an automorphism.
* `TauCeti.SplitMaximalTorus.comapOfIso_innerConjugationIso_inv_eq_reindex`: the automorphism given
  by a point which normalizes `T`.

## References

* B. Conrad, *Reductive Group Schemes* (2014), §7.1.
* J. S. Milne, *Algebraic Groups* (2017), §21.1.
-/

public section

open CategoryTheory

namespace TauCeti.SplitMaximalTorus

universe u

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
  (T : SplitMaximalTorus R H r)

/-- **The automorphisms of a group which preserve a split maximal torus**, as a subgroup of the
automorphism group of the coordinate Hopf algebra: the automorphisms which transport the
parametrized torus to one of its reparametrizations by an automorphism of the character lattice. -/
def stabilizerAut : Subgroup (Aut H) where
  carrier := {σ | ∃ φ, T.comapOfIso σ.asIso = T.reindex φ}
  one_mem' := ⟨AddEquiv.refl _, by rw [Aut.one_asIso, comapOfIso_refl, reindex_refl]⟩
  mul_mem' := fun ⟨φ, hφ⟩ ⟨ψ, hψ⟩ ↦ ⟨ψ.trans φ, by
    rw [Aut.mul_asIso, comapOfIso_trans_eq_reindex hφ hψ]⟩
  inv_mem' := fun ⟨φ, hφ⟩ ↦ ⟨φ.symm, by rw [Aut.inv_asIso, comapOfIso_symm_eq_reindex hφ]⟩

/-- An automorphism preserves `T` if it transports `T` to a reparametrization of `T`. -/
@[simp]
theorem mem_stabilizerAut_iff {σ : Aut H} :
    σ ∈ T.stabilizerAut ↔ ∃ φ, T.comapOfIso σ.asIso = T.reindex φ := Iff.rfl

/-- Over a base with connected spectrum, an automorphism preserves `T` exactly when it preserves the
closed subgroup which `T` parametrizes. -/
theorem mem_stabilizerAut_iff_comapOfSurjective_eq [ConnectedSpace (PrimeSpectrum R)] {σ : Aut H} :
    σ ∈ T.stabilizerAut ↔ T.definingIdeal.comapOfSurjective σ.asIso.hom.hom
      (ConcreteCategory.bijective_of_isIso σ.asIso.hom).2 = T.definingIdeal := by
  rw [mem_stabilizerAut_iff, ← definingIdeal_comapOfIso, eq_comm,
    definingIdeal_eq_iff_exists_reindex_eq]
  exact exists_congr fun φ ↦ eq_comm

/-- **The automorphisms of a group which restrict to the identity on a split maximal torus.** -/
def fixingAut : Subgroup (Aut H) where
  carrier := {σ | T.comapOfIso σ.asIso = T}
  one_mem' := by rw [Set.mem_ofPred_eq, Aut.one_asIso, comapOfIso_refl]
  mul_mem' {σ τ} hσ hτ := by
    rw [Set.mem_ofPred_eq] at hσ hτ ⊢
    rw [Aut.mul_asIso, ← comapOfIso_comapOfIso, hσ, hτ]
  inv_mem' {σ} hσ := by
    rw [Set.mem_ofPred_eq] at hσ ⊢
    nth_rw 1 [Aut.inv_asIso, ← hσ, comapOfIso_comapOfIso, Iso.symm_self_id, comapOfIso_refl]

/-- An automorphism is the identity on `T` if it transports the parametrized torus to itself. -/
@[simp]
theorem mem_fixingAut_iff {σ : Aut H} : σ ∈ T.fixingAut ↔ T.comapOfIso σ.asIso = T := Iff.rfl

/-- An automorphism which is the identity on `T` preserves `T`. -/
theorem fixingAut_le_stabilizerAut : T.fixingAut ≤ T.stabilizerAut := fun _ hσ ↦
  ⟨.refl _, (T.mem_fixingAut_iff.mp hσ).trans T.reindex_refl.symm⟩

/-- **Two isomorphisms have the same restriction to a split maximal torus** exactly when they differ
by an automorphism which is the identity on this torus. -/
theorem comapOfIso_eq_comapOfIso_iff {L : CommHopfAlgCat.{u} R} [Algebra.FiniteType R L]
    {f g : L ≅ H} :
    T.comapOfIso f = T.comapOfIso g ↔ ∃ σ ∈ T.fixingAut, f = g ≪≫ σ.asIso := by
  constructor
  · refine fun h ↦ ⟨.of (g.symm ≪≫ f), ?_, (Iso.self_symm_id_assoc g f).symm⟩
    rw [mem_fixingAut_iff]
    exact (comapOfIso_comapOfIso ..).symm.trans (by
      rw [h, comapOfIso_comapOfIso, Iso.symm_self_id, comapOfIso_refl])
  · rintro ⟨σ, hσ, rfl⟩
    rw [← comapOfIso_comapOfIso, T.mem_fixingAut_iff.mp hσ]

section CharacterAction

private theorem exists_reindex_eq (σ : T.stabilizerAut) :
    ∃ φ, T.comapOfIso (σ : Aut H).asIso = T.reindex φ :=
  T.mem_stabilizerAut_iff.mp σ.property

variable [Nontrivial R]

/-- **The action on the character lattice** of the automorphisms which preserve a split maximal
torus. The lattice automorphism of `σ` is the unique `φ` with `T.comapOfIso σ = T.reindex φ`
(`TauCeti.SplitMaximalTorus.toAdd_characterAction_eq_iff`). -/
noncomputable def characterAction :
    T.stabilizerAut →* Multiplicative (AddAut (ULift.{u} (Fin r) →₀ ℤ)) :=
  MonoidHom.mk' (fun σ ↦ .ofAdd (T.exists_reindex_eq σ).choose) fun σ τ ↦ by
    rw [← ofAdd_add, AddAut.add_def]
    refine congrArg Multiplicative.ofAdd (T.reindex_injective ?_)
    rw [← (T.exists_reindex_eq (σ * τ)).choose_spec, Subgroup.coe_mul, Aut.mul_asIso]
    exact comapOfIso_trans_eq_reindex (T.exists_reindex_eq σ).choose_spec
      (T.exists_reindex_eq τ).choose_spec

/-- An automorphism which preserves `T` transports `T` to its reparametrization by the action on
characters. -/
theorem comapOfIso_eq_reindex_characterAction (σ : T.stabilizerAut) :
    T.comapOfIso (σ : Aut H).asIso = T.reindex (T.characterAction σ).toAdd :=
  (T.exists_reindex_eq σ).choose_spec

/-- The lattice automorphism of `σ` is characterized by the reparametrization of `T` to which `σ`
transports it. -/
theorem toAdd_characterAction_eq_iff {σ : T.stabilizerAut} {φ : AddAut (ULift.{u} (Fin r) →₀ ℤ)} :
    (T.characterAction σ).toAdd = φ ↔ T.comapOfIso (σ : Aut H).asIso = T.reindex φ := by
  rw [comapOfIso_eq_reindex_characterAction, reindex_inj]

/-- **The kernel of the action on the characters** consists of the automorphisms which are the
identity on `T`. -/
theorem ker_characterAction :
    T.characterAction.ker = T.fixingAut.subgroupOf T.stabilizerAut := by
  ext σ
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_fixingAut_iff, ← toAdd_eq_zero,
    toAdd_characterAction_eq_iff, AddAut.zero_def, reindex_refl]

end CharacterAction

section Inner

/-- The inner automorphism of a rational point of `T` is the identity on `T`. -/
theorem innerAut_mapDomain_mem_fixingAut
    (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] R)) :
    H.innerAut (BialgHom.mapDomain T.coordinateMap.hom t) ∈ T.fixingAut := by
  rw [mem_fixingAut_iff, CommHopfAlgCat.innerAut_asIso, ← map_inv, comapOfIso_innerConjugationIso]

/-- **Conjugation by a rational point `g` of the normalizer of `T`.** The automorphism `x ↦ g⁻¹ x g`
of the group acts on the characters of `T` through `BialgHom.normalizerCharacterHom`. -/
theorem comapOfIso_innerConjugationIso_inv_eq_reindex [ConnectedSpace (PrimeSpectrum R)]
    (g : BialgHom.normalizerPoints (X := Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
      T.coordinateMap.hom T.surjective) :
    T.comapOfIso (H.innerConjugationIso (g : WithConv (H →ₐ[R] R))⁻¹) =
      T.reindex (AddEquiv.toMultiplicative.symm (BialgHom.normalizerCharacterHom
        (X := Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) T.coordinateMap.hom T.surjective g)) := by
  ext1
  apply _root_.CommHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  rw [comapOfIso_coordinateMap, reindex_coordinateMap, CommHopfAlgCat.hom_comp,
    CommHopfAlgCat.hom_comp, BialgHom.comp_toAlgHom, BialgHom.comp_toAlgHom,
    CommHopfAlgCat.innerConjugationIso_hom_toAlgHom, SplitTorus.hom_characterCoordinateRingIso_hom,
    Equiv.apply_symm_apply]
  exact BialgHom.normalizerCharacterHom_comp _ _ g

end Inner

end TauCeti.SplitMaximalTorus
