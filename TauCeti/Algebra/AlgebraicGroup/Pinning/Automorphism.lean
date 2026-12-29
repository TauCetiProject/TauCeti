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
* `TauCeti.Pinning.isPositiveRoot_characterAction_iff` and
  `TauCeti.Pinning.isSimpleRoot_characterAction_iff`: it preserves the positive roots and the simple
  roots.
* `TauCeti.Pinning.dualCotangentMap_rootVector`: the differential of a pinned automorphism
  permutes the simple root vectors.
* `TauCeti.Pinning.characterAction_injective`: over a domain of characteristic zero, a pinned
  automorphism is determined by its action on characters.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 6.1.1 and Theorem 6.1.17.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 23.25 and Remark 23.26.
-/

public section

open CategoryTheory

namespace TauCeti.Pinning

universe u

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
  [Algebra.Smooth R H] [ConnectedSpace (PrimeSpectrum R)] {r : ℕ} (P : Pinning R H r)

variable {P} in
/-- If `σ` and `τ` are pinned with lattice actions `φ` and `ψ`, then `τ ≪≫ σ` is pinned with lattice
action `ψ.trans φ`. This is `comapOfIso_trans_eq_rescale_reindex` without multipliers. -/
theorem comapOfIso_trans_eq_reindex {σ τ : H ≅ H}
    {φ ψ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)}
    (hσ : P.comapOfIso σ = P.reindex φ) (hτ : P.comapOfIso τ = P.reindex ψ) :
    P.comapOfIso (τ ≪≫ σ) = P.reindex (ψ.trans φ) := by
  rw [← comapOfIso_comapOfIso, hσ, comapOfIso_reindex, hτ, reindex_reindex]

variable {P} in
/-- If `σ` is pinned with lattice action `φ`, then its inverse is pinned with lattice action
`φ.symm`. -/
theorem comapOfIso_symm_eq_reindex {σ : H ≅ H}
    {φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)}
    (hσ : P.comapOfIso σ = P.reindex φ) : P.comapOfIso σ.symm = P.reindex φ.symm := by
  have h := congrArg (fun Q : Pinning R H r ↦ (Q.comapOfIso σ.symm).reindex φ.symm) hσ
  simpa only [comapOfIso_comapOfIso, comapOfIso_reindex, reindex_reindex, Iso.symm_self_id,
    comapOfIso_refl, AddEquiv.self_trans_symm, reindex_refl] using h.symm

/-- **The group of pinned automorphisms** of a pinned group, as a subgroup of the automorphism group
of the coordinate Hopf algebra: the automorphisms which transport the pinning to one of its
reindexings by an automorphism of the character lattice. -/
def pinnedAut : Subgroup (Aut H) where
  carrier := {σ | ∃ φ, P.comapOfIso σ.asIso = P.reindex φ}
  one_mem' := ⟨AddEquiv.refl _, P.comapOfIso_refl.trans P.reindex_refl.symm⟩
  mul_mem' := fun ⟨_, hφ⟩ ⟨_, hψ⟩ ↦ ⟨_, comapOfIso_trans_eq_reindex hφ hψ⟩
  inv_mem' := fun ⟨_, hφ⟩ ↦ ⟨_, comapOfIso_symm_eq_reindex hφ⟩

/-- An automorphism is pinned if it transports `P` to a reindexing of `P`. -/
theorem mem_pinnedAut_iff {σ : Aut H} :
    σ ∈ P.pinnedAut ↔ ∃ φ, P.comapOfIso σ.asIso = P.reindex φ := Iff.rfl

private theorem exists_reindex_eq (σ : P.pinnedAut) :
    ∃ φ, P.comapOfIso (σ : Aut H).asIso = P.reindex φ :=
  P.mem_pinnedAut_iff.mp σ.property

/-- **The action of the pinned automorphisms on the character lattice** of the split maximal torus.
The lattice automorphism of `σ` is the unique `φ` with `P.comapOfIso σ = P.reindex φ`
(`TauCeti.Pinning.toAdd_characterAction_eq_iff`). -/
noncomputable def characterAction :
    P.pinnedAut →* Multiplicative (AddAut (ULift.{u} (Fin r) →₀ ℤ)) where
  toFun σ := .ofAdd (P.exists_reindex_eq σ).choose
  map_one' := congrArg Multiplicative.ofAdd <| P.reindex_injective <|
    (P.exists_reindex_eq 1).choose_spec.symm.trans <| P.comapOfIso_refl.trans P.reindex_refl.symm
  map_mul' σ τ := congrArg Multiplicative.ofAdd <| P.reindex_injective <|
    (P.exists_reindex_eq (σ * τ)).choose_spec.symm.trans <| comapOfIso_trans_eq_reindex
      (P.exists_reindex_eq σ).choose_spec (P.exists_reindex_eq τ).choose_spec

/-- A pinned automorphism transports the pinning to its reindexing by the action on characters. -/
theorem comapOfIso_eq_reindex_characterAction (σ : P.pinnedAut) :
    P.comapOfIso (σ : Aut H).asIso = P.reindex (P.characterAction σ).toAdd :=
  (P.exists_reindex_eq σ).choose_spec

/-- The lattice automorphism of a pinned automorphism `σ` is characterized by the reindexing of the
pinning to which `σ` transports it. -/
theorem toAdd_characterAction_eq_iff {σ : P.pinnedAut} {φ : AddAut (ULift.{u} (Fin r) →₀ ℤ)} :
    (P.characterAction σ).toAdd = φ ↔ P.comapOfIso (σ : Aut H).asIso = P.reindex φ := by
  rw [comapOfIso_eq_reindex_characterAction, P.reindex_injective.eq_iff]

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
  rw [← P.isSimpleRoot_comapOfIso_iff (σ : Aut H).asIso, comapOfIso_eq_reindex_characterAction,
    isSimpleRoot_reindex_iff, AddEquiv.symm_apply_apply]

/-- **The differential of a pinned automorphism permutes the simple root vectors**: if the
action on characters carries a simple root `α` to `β`, then the differential of the coordinate map
sends the root vector of `β` to the root vector of `α`. -/
theorem dualCotangentMap_rootVector (σ : P.pinnedAut)
    (α : {α // P.torus.IsSimpleRoot P.borel α}) :
    Derivation.dualCotangentMap (σ : Aut H).asIso.hom.hom
        (P.rootVector ⟨(P.characterAction σ).toAdd α.val,
          (P.isSimpleRoot_characterAction_iff σ _).mpr α.property⟩) =
      P.rootVector α := by
  have hα := (P.isSimpleRoot_characterAction_iff σ _).mpr α.property
  have h := rootVector_congr (P.comapOfIso_eq_reindex_characterAction σ) _
    ((P.isSimpleRoot_comapOfIso_iff _ _).mpr hα)
    ((P.isSimpleRoot_reindex_iff _ _).mpr (by rw [AddEquiv.symm_apply_apply]; exact α.property))
  rw [comapOfIso_rootVector, reindex_rootVector] at h
  exact h.trans (congrArg P.rootVector (Subtype.ext (AddEquiv.symm_apply_apply _ _)))

/-- **A pinned automorphism is determined by its action on the characters of the split maximal
torus**, over a domain of characteristic zero. -/
theorem characterAction_injective [IsDomain R] [CharZero R] :
    Function.Injective P.characterAction := by
  intro σ τ h
  refine Subtype.ext (Aut.isoEquiv.injective (P.comapOfIso_injective ?_))
  exact (P.comapOfIso_eq_reindex_characterAction σ).trans
    (h ▸ (P.comapOfIso_eq_reindex_characterAction τ).symm)

end TauCeti.Pinning
