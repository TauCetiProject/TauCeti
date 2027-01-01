/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular

import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift

/-!
# Lifting parahoric cosets along local homomorphisms

Let `φ : A →+* B` be a homomorphism of local commutative rings such that every residue class of `B`
contains an element of the image of `φ`, for instance the completion map of a discrete valuation
ring. Then `φ` is local, and every matrix in `GL_n(B)` agrees modulo the maximal ideal with the
image of a matrix in `GL_n(A)` (`Matrix.GeneralLinearGroup.exists_map_residue_map_eq`), although `φ`
need not be surjective. Since the parahoric subgroups are the preimages of the block triangular
subgroups over the residue fields, `φ` identifies the parahoric cosets of `GL_n(A)` with those of
`GL_n(B)`.

## Main definitions

* `TauCeti.parahoricCosetsEquivOfResidueSurjective`: the bijection of parahoric cosets
  `GL_n(A) / P_τ(A) ≃ GL_n(B) / P_τ(B)`.

## Main results

* `TauCeti.comap_map_parahoricSubgroup_maximalIdeal`: the preimage of `P_τ(B)` in `GL_n(A)` is
  `P_τ(A)`.
-/

public noncomputable section

open IsLocalRing Matrix

namespace TauCeti

variable {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
  {n : Type*} [Fintype n] [DecidableEq n] (φ : A →+* B)

/-- A ring homomorphism between local rings meeting every residue class of the target is local. -/
private theorem isLocalHom_of_residue_comp_surjective
    (hφ : Function.Surjective ((residue B).comp φ)) : IsLocalHom φ :=
  have := IsLocalHom.of_surjective _ hφ
  isLocalHom_of_comp φ (residue B)

/-- For a local homomorphism `φ : A →+* B`, the preimage in `GL n A` of the parahoric subgroup
modulo the maximal ideal of `B` is the parahoric subgroup modulo the maximal ideal of `A`. -/
theorem comap_map_parahoricSubgroup_maximalIdeal [IsLocalHom φ] {α : Type*} [LinearOrder α]
    (τ : n → α) :
    (parahoricSubgroup τ (maximalIdeal B)).comap (GeneralLinearGroup.map φ) =
      parahoricSubgroup τ (maximalIdeal A) := by
  ext g
  simp only [Subgroup.mem_comap, mem_parahoricSubgroup, GeneralLinearGroup.val_map_apply,
    Matrix.map_apply, mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]

omit [IsLocalRing A] in
private theorem surjective_mk_map [IsLocalHom φ] (hφ : Function.Surjective ((residue B).comp φ))
    {α : Type*} [LinearOrder α] (τ : n → α) :
    Function.Surjective fun g : GL n A ↦
      (QuotientGroup.mk (GeneralLinearGroup.map φ g) :
        GL n B ⧸ parahoricSubgroup τ (maximalIdeal B)) := by
  intro b
  obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective b
  obtain ⟨g, hg⟩ := GeneralLinearGroup.exists_map_residue_map_eq φ hφ g'
  refine ⟨g, QuotientGroup.eq.mpr ?_⟩
  rw [← comap_generalLinearGroupMap_residue_blockTriangularGroup]
  exact MonoidHom.ker_le_comap _ _ ((MonoidHom.eq_iff _).mp hg.symm)

/-- A homomorphism `φ : A →+* B` of local rings meeting every residue class of `B` induces a
bijection of parahoric cosets. -/
def parahoricCosetsEquivOfResidueSurjective (hφ : Function.Surjective ((residue B).comp φ))
    {α : Type*} [LinearOrder α] (τ : n → α) :
    GL n A ⧸ parahoricSubgroup τ (maximalIdeal A) ≃
      GL n B ⧸ parahoricSubgroup τ (maximalIdeal B) :=
  have := isLocalHom_of_residue_comp_surjective φ hφ
  (Subgroup.quotientEquivOfEq (comap_map_parahoricSubgroup_maximalIdeal φ τ).symm).trans <|
    QuotientGroup.congrComapOfSurjectiveMk (GeneralLinearGroup.map φ) _ (surjective_mk_map φ hφ τ)

/-- `parahoricCosetsEquivOfResidueSurjective` sends the coset of `g` to the coset of its image. -/
@[simp]
theorem parahoricCosetsEquivOfResidueSurjective_mk (hφ : Function.Surjective ((residue B).comp φ))
    {α : Type*} [LinearOrder α] (τ : n → α) (g : GL n A) :
    parahoricCosetsEquivOfResidueSurjective φ hφ τ (QuotientGroup.mk g) =
      QuotientGroup.mk (GeneralLinearGroup.map φ g) := by
  rw [parahoricCosetsEquivOfResidueSurjective, Equiv.trans_apply, Subgroup.quotientEquivOfEq_mk,
    QuotientGroup.congrComapOfSurjectiveMk_mk]

end TauCeti
