/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Character
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Equiv
import TauCeti.RingTheory.Idempotents.Connected.Spectrum

/-!
# Automorphisms of a group with a split maximal torus

Let `T` be a parametrized split maximal torus (`TauCeti.SplitMaximalTorus`) of an affine group `G`
over a ring `R`. This file defines two subgroups of the automorphism group of `G`: the automorphisms
which preserve the closed subgroup `T`, and those which restrict to the identity on `T`. If the
spectrum of `R` is connected, then an automorphism of the first kind acts on the character lattice
of `T`, and the second group is the kernel of this action. Over a disconnected base the action on
the characters can differ between the components, so it need not be given by one automorphism of the
lattice.

Conjugation by a rational point of `G` is an automorphism of the first kind exactly when the point
normalizes `T`. Over a base with connected spectrum, its action on the characters is the one that
defines the Weyl group (`BialgHom.weylGroup`). A rational point of `T` gives an automorphism of the
second kind.

Automorphisms are taken on the coordinate Hopf algebra `H` of `G`, so the group `Aut H` is the
opposite of the group of automorphisms of `G`. The product `σ * τ` in `Aut H` is the composite of
coordinate maps `σ ∘ τ`, and it corresponds to the composite `φ ∘ ψ` of lattice actions.

## Main declarations

* `TauCeti.SplitMaximalTorus.stabilizerAut`: the subgroup of the automorphisms which preserve `T`.
  Over a base with connected spectrum they are the automorphisms which transport `T` to one of its
  reparametrizations (`TauCeti.SplitMaximalTorus.mem_stabilizerAut_iff_exists_eq_reindex`).
* `TauCeti.SplitMaximalTorus.characterAction`: their action on the character lattice, over a base
  with connected spectrum, determined by
  `TauCeti.SplitMaximalTorus.comapOfIso_eq_reindex_characterAction`.
* `TauCeti.SplitMaximalTorus.hom_comp_coordinateMap`: the restriction to `T` of an automorphism
  which preserves `T` is given by its action on the characters.
* `TauCeti.SplitMaximalTorus.fixingAut`: the subgroup of the automorphisms which are the identity on
  `T`, with `TauCeti.SplitMaximalTorus.ker_characterAction`.
* `TauCeti.SplitMaximalTorus.comapOfIso_eq_comapOfIso_iff`: two isomorphisms have the same
  restriction to `T` exactly when they differ by such an automorphism.
* `TauCeti.SplitMaximalTorus.innerAut_mem_stabilizerAut_iff`: conjugation by a point preserves `T`
  exactly when the point normalizes `T`.
* `TauCeti.SplitMaximalTorus.characterAction_innerAut`: the action on the characters of conjugation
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
automorphism group of the coordinate Hopf algebra: the automorphisms which transport the torus to a
torus with the same closed subgroup. -/
def stabilizerAut : Subgroup (Aut H) where
  carrier := {σ | (T.comapOfIso σ.asIso).definingIdeal = T.definingIdeal}
  one_mem' := by rw [Set.mem_ofPred_eq, Aut.one_asIso, comapOfIso_refl]
  mul_mem' {σ τ} hσ hτ := by
    rw [Set.mem_ofPred_eq] at hσ hτ ⊢
    rw [Aut.mul_asIso, ← comapOfIso_comapOfIso, definingIdeal_comapOfIso, hσ,
      ← definingIdeal_comapOfIso, hτ]
  inv_mem' {σ} hσ := by
    rw [Set.mem_ofPred_eq] at hσ ⊢
    calc (T.comapOfIso σ⁻¹.asIso).definingIdeal
      _ = ((T.comapOfIso σ.asIso).comapOfIso σ.asIso.symm).definingIdeal := by
        rw [Aut.inv_asIso, definingIdeal_comapOfIso T, definingIdeal_comapOfIso (T.comapOfIso _),
          hσ]
      _ = T.definingIdeal := by rw [comapOfIso_comapOfIso, Iso.symm_self_id, comapOfIso_refl]

/-- An automorphism preserves `T` if it transports `T` to a torus with the same closed subgroup. -/
@[simp]
theorem mem_stabilizerAut_iff {σ : Aut H} :
    σ ∈ T.stabilizerAut ↔ (T.comapOfIso σ.asIso).definingIdeal = T.definingIdeal := Iff.rfl

/-- Over a base with connected spectrum, an automorphism preserves `T` exactly when it transports
the parametrized torus to one of its reparametrizations by an automorphism of the character
lattice. -/
theorem mem_stabilizerAut_iff_exists_eq_reindex [ConnectedSpace (PrimeSpectrum R)] {σ : Aut H} :
    σ ∈ T.stabilizerAut ↔ ∃ φ, T.comapOfIso σ.asIso = T.reindex φ := by
  rw [mem_stabilizerAut_iff, eq_comm, definingIdeal_eq_iff_exists_reindex_eq]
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
    simpa only [Aut.inv_asIso, AddEquiv.refl_symm, reindex_refl] using
      comapOfIso_symm_eq_reindex (φ := .refl _) (hσ.trans T.reindex_refl.symm)

/-- An automorphism is the identity on `T` if it transports the parametrized torus to itself. -/
@[simp]
theorem mem_fixingAut_iff {σ : Aut H} : σ ∈ T.fixingAut ↔ T.comapOfIso σ.asIso = T := Iff.rfl

/-- An automorphism is the identity on `T` exactly when restricting functions to `T` after applying
its coordinate map is restricting them to `T`. -/
theorem mem_fixingAut_iff_coordinateMap_comp_eq {σ : Aut H} :
    σ ∈ T.fixingAut ↔ T.coordinateMap.hom.comp σ.asIso.hom.hom = T.coordinateMap.hom := by
  rw [mem_fixingAut_iff, SplitMaximalTorus.ext_iff, comapOfIso_coordinateMap,
    _root_.CommHopfAlgCat.hom_ext_iff, CommHopfAlgCat.hom_comp]

/-- An automorphism which is the identity on `T` preserves `T`. -/
theorem fixingAut_le_stabilizerAut : T.fixingAut ≤ T.stabilizerAut := fun _ hσ ↦
  T.mem_stabilizerAut_iff.mpr (congrArg definingIdeal (T.mem_fixingAut_iff.mp hσ))

/-- The differential of an automorphism which is the identity on `T` preserves the weight spaces
of `T`. -/
theorem dualCotangentMap_mem_adjointWeightSpace_of_mem_fixingAut
    [Module.Projective R (Bialgebra.CotangentSpace R H)] {T : SplitMaximalTorus R H r} {σ : Aut H}
    (hσ : σ ∈ T.fixingAut)
    {α : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)} {x : Module.Dual R (Bialgebra.CotangentSpace R H)}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom α) :
    Derivation.dualCotangentMap σ.asIso.hom.hom x ∈
      Derivation.adjointWeightSpace T.coordinateMap.hom α := by
  have h := BialgHom.dualCotangentMap_mem_adjointWeightSpace σ.asIso.hom.hom _ α hx
  rwa [T.mem_fixingAut_iff_coordinateMap_comp_eq.mp hσ] at h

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

variable [ConnectedSpace (PrimeSpectrum R)]

private theorem exists_reindex_eq (σ : T.stabilizerAut) :
    ∃ φ, T.comapOfIso (σ : Aut H).asIso = T.reindex φ :=
  T.mem_stabilizerAut_iff_exists_eq_reindex.mp σ.property

/-- **The action on the character lattice** of the automorphisms which preserve a split maximal
torus, over a base with connected spectrum. The lattice automorphism of `σ` is the unique `φ` with
`T.comapOfIso σ = T.reindex φ` (`TauCeti.SplitMaximalTorus.toAdd_characterAction_eq_iff`). -/
noncomputable def characterAction :
    T.stabilizerAut →* Multiplicative (AddAut (ULift.{u} (Fin r) →₀ ℤ)) :=
  have : Nontrivial R := nontrivial_of_connectedSpace_primeSpectrum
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
  have : Nontrivial R := nontrivial_of_connectedSpace_primeSpectrum
  rw [comapOfIso_eq_reindex_characterAction, reindex_inj]

/-- **The restriction to `T` of an automorphism which preserves `T`** is the automorphism of the
torus given by its action on the characters. -/
@[reassoc (attr := simp)]
theorem hom_comp_coordinateMap (σ : T.stabilizerAut) :
    (σ : Aut H).asIso.hom ≫ T.coordinateMap =
      T.coordinateMap ≫
        (SplitTorus.characterCoordinateRingIso R (T.characterAction σ).toAdd).hom := by
  rw [← comapOfIso_coordinateMap, comapOfIso_eq_reindex_characterAction, reindex_coordinateMap]

/-- **The kernel of the action on the characters** consists of the automorphisms which are the
identity on `T`. -/
theorem ker_characterAction :
    T.characterAction.ker = T.fixingAut.subgroupOf T.stabilizerAut := by
  ext σ
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_fixingAut_iff, ← toAdd_eq_zero,
    toAdd_characterAction_eq_iff, AddAut.zero_def, reindex_refl]

end CharacterAction

section Inner

/-- A conjugation identifying two parametrized tori up to reindexing induces that
reindexing on their character groups. -/
theorem isConjugationEquiv_of_comapOfIso_eq_reindex
    (T S : SplitMaximalTorus R H r) (g : WithConv (H →ₐ[R] R))
    (φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ))
    (hT : T.comapOfIso (H.innerConjugationIso g) = S.reindex φ) :
    S.coordinateMap.hom.IsConjugationEquiv T.coordinateMap.hom (φ.toMultiplicative) := by
  rw [BialgHom.isConjugationEquiv_iff]
  refine ⟨g, ?_⟩
  have h := congrArg (fun U ↦ U.coordinateMap.hom.toAlgHom) hT
  rw [SplitMaximalTorus.comapOfIso_coordinateMap, SplitMaximalTorus.reindex_coordinateMap,
    _root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_comp,
    SplitTorus.hom_characterCoordinateRingIso_hom, BialgHom.comp_toAlgHom,
    BialgHom.comp_toAlgHom, _root_.CommHopfAlgCat.innerConjugationIso_hom_toAlgHom,
    MonoidAlgebra.domCongrBialgEquiv_toAlgHom] at h
  exact h

/-- **Conjugation by a rational point preserves `T`** exactly when the point normalizes `T`. -/
theorem innerAut_mem_stabilizerAut_iff {g : WithConv (H →ₐ[R] R)} :
    H.innerAut g ∈ T.stabilizerAut ↔
      g ∈ BialgHom.normalizerPoints (X := Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
        T.coordinateMap.hom T.surjective := by
  rw [← inv_mem_iff, ← map_inv, mem_stabilizerAut_iff, CommHopfAlgCat.innerAut_asIso, inv_inv,
    definingIdeal_comapOfIso_innerConjugationIso, definingIdeal_eq_kerOfSurjective,
    BialgHom.mem_normalizerPoints]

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
  simp only [comapOfIso_coordinateMap, reindex_coordinateMap, CommHopfAlgCat.hom_comp,
    BialgHom.comp_toAlgHom, CommHopfAlgCat.innerConjugationIso_hom_toAlgHom,
    SplitTorus.hom_characterCoordinateRingIso_hom,
    Equiv.apply_symm_apply, MonoidAlgebra.domCongrBialgEquiv_toAlgHom]
  exact BialgHom.normalizerCharacterHom_comp _ _ g

/-- **The action on the characters of the inner automorphism of a point `g` which normalizes `T`**
is the value at `g` of `BialgHom.normalizerCharacterHom`. -/
@[simp]
theorem characterAction_innerAut [ConnectedSpace (PrimeSpectrum R)]
    (g : BialgHom.normalizerPoints (X := Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
      T.coordinateMap.hom T.surjective) :
    T.characterAction ⟨H.innerAut g, T.innerAut_mem_stabilizerAut_iff.mpr g.property⟩ =
      .ofAdd (AddEquiv.toMultiplicative.symm (BialgHom.normalizerCharacterHom
        (X := Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) T.coordinateMap.hom T.surjective g)) := by
  refine Multiplicative.toAdd.injective (T.toAdd_characterAction_eq_iff.mpr ?_)
  rw [Subgroup.coe_mk, CommHopfAlgCat.innerAut_asIso, toAdd_ofAdd]
  exact T.comapOfIso_innerConjugationIso_inv_eq_reindex g

end Inner

end TauCeti.SplitMaximalTorus
