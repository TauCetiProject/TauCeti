/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Reindex
import TauCeti.Algebra.AlgebraicGroup.Pinning.Uniqueness

/-!
# The group of pinned automorphisms

Let `P` be a pinning (`TauCeti.Pinning`) of a smooth reductive group `G` over a ring with connected
spectrum, with its parametrized split maximal torus `T`. An automorphism `σ` of `G` is *pinned* if
it preserves `T`, the Borel subgroup of `P` and the set of simple root vectors. In terms of
transport and reindexing of pinnings this is the equation `P.comapOfIso σ = P.reindex φ` for some
automorphism `φ` of the character lattice of `T`, the lattice action of `σ`.

This file defines the group of pinned automorphisms and its action on the character lattice. The
action permutes the simple roots and the positive roots, and the differentials of pinned
automorphisms permute the simple root vectors accordingly.
Over a domain of characteristic zero the action is faithful, by the uniqueness of isomorphisms of
pinned groups (`TauCeti.Pinning.comapOfIso_injective`): a pinned automorphism is determined by its
restriction to `T`.

Automorphisms are taken on the coordinate Hopf algebra `H` of `G`, so the group `Aut H` is the
opposite of the group of automorphisms of `G`. The product `σ * τ` in `Aut H` is the composite of
coordinate maps `σ ∘ τ`, and it corresponds to the composite `φ ∘ ψ` of lattice actions.

## Main declarations

* `TauCeti.Pinning.pinnedAut`: the subgroup of pinned automorphisms.
* `TauCeti.Pinning.characterAction`: the action of pinned automorphisms on the character lattice,
  determined by `TauCeti.Pinning.comapOfIso_eq_reindex_characterAction`.
* `TauCeti.Pinning.hom_comp_torus_coordinateMap`: the restriction of a pinned automorphism to the
  torus is given by its action on the characters.
* `TauCeti.Pinning.comapOfSurjective_borel`: a pinned automorphism preserves the Borel subgroup.
* `TauCeti.Pinning.isPositiveRoot_characterAction_iff` and
  `TauCeti.Pinning.isSimpleRoot_characterAction_iff`: it preserves the positive roots and the simple
  roots.
* `TauCeti.Pinning.dualCotangentMap_rootVector`: the differential of a pinned automorphism
  permutes the simple root vectors.
* `TauCeti.Pinning.characterAction_injective_of_comapOfIso_injective`: the action on characters is
  faithful if automorphisms are determined by the pinning to which they transport `P`.
* `TauCeti.Pinning.characterAction_injective`: over a domain of characteristic zero, a pinned
  automorphism is determined by its action on characters.
* `TauCeti.Pinning.pinnedAutBaseChange`: base change of pinned automorphisms. It does not change the
  action on characters (`TauCeti.Pinning.characterAction_pinnedAutBaseChange`), is trivial along the
  identity (`TauCeti.Pinning.conjAut_pinnedAutBaseChange_self`) and composes in stages
  (`TauCeti.Pinning.conjAut_pinnedAutBaseChange_pinnedAutBaseChange`).

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 6.1.1 and Theorem 6.1.17.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 23.25 and Remark 23.26.
-/

public section

open CategoryTheory

namespace TauCeti.Pinning

universe u

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.Smooth R H]
  [ConnectedSpace (PrimeSpectrum R)] {r : ℕ} (P : Pinning R H r)

/-- **The group of pinned automorphisms** of a pinned group, as a subgroup of the automorphism group
of the coordinate Hopf algebra: the automorphisms which transport the pinning to one of its
reindexings by an automorphism of the character lattice. -/
def pinnedAut : Subgroup (Aut H) where
  carrier := {σ | ∃ φ, P.comapOfIso σ.asIso = P.reindex φ}
  one_mem' := ⟨AddEquiv.refl _, by rw [Aut.one_asIso, comapOfIso_refl, reindex_refl]⟩
  mul_mem' := fun ⟨φ, hφ⟩ ⟨ψ, hψ⟩ ↦ ⟨ψ.trans φ, by
    rw [Aut.mul_asIso, comapOfIso_trans_eq_reindex hφ hψ]⟩
  inv_mem' := fun ⟨φ, hφ⟩ ↦ ⟨φ.symm, by rw [Aut.inv_asIso, comapOfIso_symm_eq_reindex hφ]⟩

/-- An automorphism is pinned if it transports `P` to a reindexing of `P`. -/
@[simp]
theorem mem_pinnedAut_iff {σ : Aut H} :
    σ ∈ P.pinnedAut ↔ ∃ φ, P.comapOfIso σ.asIso = P.reindex φ := Iff.rfl

private theorem exists_reindex_eq (σ : P.pinnedAut) :
    ∃ φ, P.comapOfIso (σ : Aut H).asIso = P.reindex φ :=
  P.mem_pinnedAut_iff.mp σ.property

/-- **The action of the pinned automorphisms on the character lattice** of the split maximal torus.
The lattice automorphism of `σ` is the unique `φ` with `P.comapOfIso σ = P.reindex φ`
(`TauCeti.Pinning.toAdd_characterAction_eq_iff`). -/
noncomputable def characterAction :
    P.pinnedAut →* Multiplicative (AddAut (ULift.{u} (Fin r) →₀ ℤ)) :=
  MonoidHom.mk' (fun σ ↦ .ofAdd (P.exists_reindex_eq σ).choose) fun σ τ ↦ by
    rw [← ofAdd_add, AddAut.add_def]
    refine congrArg Multiplicative.ofAdd (P.reindex_injective ?_)
    rw [← (P.exists_reindex_eq (σ * τ)).choose_spec, Subgroup.coe_mul, Aut.mul_asIso]
    exact comapOfIso_trans_eq_reindex (P.exists_reindex_eq σ).choose_spec
      (P.exists_reindex_eq τ).choose_spec

/-- A pinned automorphism transports the pinning to its reindexing by the action on characters. -/
theorem comapOfIso_eq_reindex_characterAction (σ : P.pinnedAut) :
    P.comapOfIso (σ : Aut H).asIso = P.reindex (P.characterAction σ).toAdd :=
  (P.exists_reindex_eq σ).choose_spec

/-- The lattice automorphism of a pinned automorphism `σ` is characterized by the reindexing of the
pinning to which `σ` transports it. -/
theorem toAdd_characterAction_eq_iff {σ : P.pinnedAut} {φ : AddAut (ULift.{u} (Fin r) →₀ ℤ)} :
    (P.characterAction σ).toAdd = φ ↔ P.comapOfIso (σ : Aut H).asIso = P.reindex φ := by
  rw [comapOfIso_eq_reindex_characterAction, reindex_inj]

/-- **The restriction of a pinned automorphism to the torus** is the automorphism of the torus
given by its action on the characters. -/
@[reassoc (attr := simp)]
theorem hom_comp_torus_coordinateMap (σ : P.pinnedAut) :
    (σ : Aut H).asIso.hom ≫ P.torus.coordinateMap =
      P.torus.coordinateMap ≫
        (SplitTorus.characterCoordinateRingIso R (P.characterAction σ).toAdd).hom :=
  hom_comp_coordinateMap_of_comapOfIso_eq_reindex (P.comapOfIso_eq_reindex_characterAction σ)

/-- **A pinned automorphism preserves the Borel subgroup of the pinning.** -/
@[simp]
theorem comapOfSurjective_borel (σ : P.pinnedAut) :
    P.borel.comapOfSurjective (σ : Aut H).asIso.hom.hom
      (ConcreteCategory.bijective_of_isIso (σ : Aut H).asIso.hom).2 = P.borel :=
  comapOfSurjective_borel_of_comapOfIso_eq_reindex (P.comapOfIso_eq_reindex_characterAction σ)

/-- Pinned automorphisms permute the positive roots. -/
@[simp]
theorem isPositiveRoot_characterAction_iff (σ : P.pinnedAut) (α : ULift.{u} (Fin r) →₀ ℤ) :
    P.torus.IsPositiveRoot P.borel ((P.characterAction σ).toAdd α) ↔
      P.torus.IsPositiveRoot P.borel α := by
  have h := SplitMaximalTorus.isPositiveRoot_comapOfIso_iff P.torus P.borel (σ : Aut H).asIso
    ((P.characterAction σ).toAdd α)
  rw [← comapOfIso_torus, ← comapOfIso_borel, comapOfIso_eq_reindex_characterAction,
    reindex_torus, reindex_borel, SplitMaximalTorus.isPositiveRoot_reindex_iff,
    AddEquiv.symm_apply_apply] at h
  exact h.symm

/-- Pinned automorphisms permute the simple roots. -/
@[simp]
theorem isSimpleRoot_characterAction_iff (σ : P.pinnedAut) (α : ULift.{u} (Fin r) →₀ ℤ) :
    P.torus.IsSimpleRoot P.borel ((P.characterAction σ).toAdd α) ↔
      P.torus.IsSimpleRoot P.borel α := by
  rw [← isSimpleRoot_symm_iff_of_comapOfIso_eq_reindex (P.comapOfIso_eq_reindex_characterAction σ),
    AddEquiv.symm_apply_apply]

/-- **The differential of a pinned automorphism permutes the simple root vectors**: the differential
of the coordinate map sends the root vector of a simple root `β` to the root vector of the simple
root which the action on characters carries to `β`. -/
@[simp↓]
theorem dualCotangentMap_rootVector (σ : P.pinnedAut)
    (β : {β // P.torus.IsSimpleRoot P.borel β}) :
    Derivation.dualCotangentMap (σ : Aut H).asIso.hom.hom (P.rootVector β) =
      P.rootVector ⟨(P.characterAction σ).toAdd.symm β.val,
        (P.isSimpleRoot_characterAction_iff σ _).mp
          (by rw [AddEquiv.apply_symm_apply]; exact β.property)⟩ :=
  dualCotangentMap_rootVector_of_comapOfIso_eq_reindex
    (P.comapOfIso_eq_reindex_characterAction σ) β

/-- If an automorphism is determined by the pinning to which it transports `P`, then a pinned
automorphism is determined by its action on the characters of the split maximal torus. -/
theorem characterAction_injective_of_comapOfIso_injective {H : CommHopfAlgCat.{u} R}
    [Algebra.Smooth R H] (P : Pinning R H r)
    (hP : Function.Injective fun e : H ≅ H ↦ P.comapOfIso e) :
    Function.Injective P.characterAction := by
  intro σ τ h
  refine Subtype.ext (Aut.isoEquiv.injective (hP ?_))
  exact (P.comapOfIso_eq_reindex_characterAction σ).trans
    (h ▸ (P.comapOfIso_eq_reindex_characterAction τ).symm)

/-- **A pinned automorphism is determined by its action on the characters of the split maximal
torus**, over a domain of characteristic zero. -/
theorem characterAction_injective [IsDomain R] [CharZero R] :
    Function.Injective P.characterAction :=
  P.characterAction_injective_of_comapOfIso_injective P.comapOfIso_injective

section BaseChange

variable (S : Type u) [CommRing S] [Algebra R S] [ConnectedSpace (PrimeSpectrum S)]

/-- The base change of a pinned automorphism transports the base change of the pinning to its
reindexing by the action on characters. -/
private theorem baseChange_comapOfIso_eq_reindex_characterAction (σ : P.pinnedAut) :
    (P.baseChange S).comapOfIso
        (CommHopfAlgCat.baseChangeAction S P.pinnedAut.subtype σ).asIso =
      (P.baseChange S).reindex (P.characterAction σ).toAdd := by
  rw [← baseChange_reindex, ← comapOfIso_eq_reindex_characterAction, baseChange_comapOfIso]
  exact congrArg (P.baseChange S).comapOfIso (Iso.ext (by simp))

/-- **Base change of pinned automorphisms** along any map `R → S` to a ring with connected
spectrum: scalar extension of the coordinate maps. -/
noncomputable def pinnedAutBaseChange : P.pinnedAut →* (P.baseChange S).pinnedAut :=
  (CommHopfAlgCat.baseChangeAction S P.pinnedAut.subtype).codRestrict _ fun σ ↦
    (P.baseChange S).mem_pinnedAut_iff.mpr
      ⟨_, P.baseChange_comapOfIso_eq_reindex_characterAction S σ⟩

/-- As an automorphism of the coordinate ring, the base change of a pinned automorphism is given by
the base change of the action of the group of pinned automorphisms. -/
@[simp]
theorem coe_pinnedAutBaseChange (σ : P.pinnedAut) :
    (P.pinnedAutBaseChange S σ : Aut (CommHopfAlgCat.baseChange (K := S) H)) =
      CommHopfAlgCat.baseChangeAction S P.pinnedAut.subtype σ :=
  (rfl)

/-- **Base change does not change the action of a pinned automorphism on the characters.** -/
@[simp]
theorem characterAction_pinnedAutBaseChange (σ : P.pinnedAut) :
    (P.baseChange S).characterAction (P.pinnedAutBaseChange S σ) = P.characterAction σ :=
  Multiplicative.toAdd.injective <| (P.baseChange S).toAdd_characterAction_eq_iff.mpr <|
    P.baseChange_comapOfIso_eq_reindex_characterAction S σ

/-- If pinned automorphisms are determined by their action on the characters, then they are
determined by their base change to any ring with connected spectrum. The map `R → S` need not be
injective. -/
theorem pinnedAutBaseChange_injective (h : Function.Injective P.characterAction) :
    Function.Injective (P.pinnedAutBaseChange S) := fun σ τ hστ ↦ h <| by
  rw [← characterAction_pinnedAutBaseChange P S, hστ, characterAction_pinnedAutBaseChange]

/-- **Base change of pinned automorphisms along the identity is trivial**: the base change of `σ`
along `R → R` corresponds to `σ` under the identification `R ⊗[R] H ≅ H`. -/
-- Apply before `coe_pinnedAutBaseChange` rewrites the base change of `σ`.
@[simp↓]
theorem conjAut_pinnedAutBaseChange_self (σ : P.pinnedAut) :
    (CommHopfAlgCat.baseChangeSelfIso H).conjAut
        (P.pinnedAutBaseChange R σ : Aut (CommHopfAlgCat.baseChange (K := R) H)) =
      (σ : Aut H) := by
  refine Aut.ext (Iso.ext (_root_.CommHopfAlgCat.hom_ext (BialgHom.ext fun h ↦ ?_)))
  simp only [Iso.conjAut_apply, Iso.trans_hom, Iso.symm_hom, coe_pinnedAutBaseChange,
    CommHopfAlgCat.baseChangeAction_asIso_hom, Subgroup.coe_subtype]
  rw [_root_.CommHopfAlgCat.comp_apply, CommHopfAlgCat.baseChangeSelfIso_inv_apply,
    _root_.CommHopfAlgCat.comp_apply, CommHopfAlgCat.baseChangeMap_apply_tmul,
    CommHopfAlgCat.baseChangeSelfIso_hom_apply, one_smul]

/-- **Base change of pinned automorphisms composes in stages.** For a tower `R → S → S'` the base
change of `σ` to `S` and then to `S'` corresponds to its base change to `S'` under the tower
identification `S' ⊗[S] (S ⊗[R] H) ≅ S' ⊗[R] H`. -/
theorem conjAut_pinnedAutBaseChange_pinnedAutBaseChange (S' : Type u) [CommRing S'] [Algebra R S']
    [Algebra S S'] [IsScalarTower R S S'] [ConnectedSpace (PrimeSpectrum S')] (σ : P.pinnedAut) :
    (CommHopfAlgCat.baseChangeTowerIso R S' H).conjAut
        ((P.baseChange S).pinnedAutBaseChange S' (P.pinnedAutBaseChange S σ) :
          Aut (CommHopfAlgCat.baseChange (K := S') (CommHopfAlgCat.baseChange (K := S) H))) =
      (P.pinnedAutBaseChange S' σ : Aut (CommHopfAlgCat.baseChange (K := S') H)) := by
  refine Aut.ext (Iso.ext ?_)
  simp [Iso.conjAut_apply]

end BaseChange

end TauCeti.Pinning
