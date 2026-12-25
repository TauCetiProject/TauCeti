/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Group
public import TauCeti.RepresentationTheory.InvariantForm.SelfAdjoint

/-!
# The representations of the isometry group of a lattice

Let `L` be an integral lattice in a rational vector space `V`. Its isometry group
`Isometry L L` acts on `V` by rational linear maps preserving the form of `L`. This file records
this action as a representation and defines the representation of the quotient of the isometry
group by `{±1}` on the endomorphisms of `V` that are self-adjoint for the form.

The isometry `-1` is central and acts by a scalar, so it acts trivially by conjugation on the
endomorphisms of `V`. The conjugation action of the isometry group on the self-adjoint
endomorphisms, `g • A = g ∘ A ∘ g⁻¹`, therefore descends to the quotient by `{±1}`. For a
nondegenerate form, `A ↦ B(A ·, ·)` identifies the self-adjoint endomorphisms with the symmetric
bilinear forms on `V`, so this is the symmetric square of `V` as a representation of the
quotient. For the Leech lattice the quotient is the Conway group `Co₁` and the representation
has dimension `300`.

## Main declarations

* `TauCeti.IntegralLattice.Isometry.representation`: the representation of the isometry group
  on the ambient rational vector space.
* `TauCeti.IntegralLattice.Isometry.isInvariantForm_representation`: the form of the lattice is
  invariant for it.
* `TauCeti.IntegralLattice.Isometry.linHom_representation_apply`: the action on endomorphisms
  is conjugation by the ambient linear equivalence of an isometry.
* `TauCeti.IntegralLattice.Isometry.selfAdjointRepresentation`: the representation of the
  quotient of the isometry group by `{±1}` on the self-adjoint endomorphisms.
-/

public section

namespace TauCeti.IntegralLattice.Isometry

open TauCeti.Representation

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- **The representation of the isometry group of a lattice** on the ambient rational vector
space: an isometry acts by its ambient linear map. -/
noncomputable def representation (L : IntegralLattice V) : Representation ℚ (Isometry L L) V :=
  (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp L.form.isometryGroup.subtype).comp
    (toIsometryGroup L)

variable {L : IntegralLattice V}

/-- The representation of the isometry group on the ambient space is the action of the
isometries. -/
@[simp]
theorem representation_apply (g : Isometry L L) (x : V) : representation L g x = g x := by
  simp [representation]

variable (L) in
/-- The form of a lattice is invariant for the representation of its isometry group. -/
theorem isInvariantForm_representation : IsInvariantForm (representation L) L.form :=
  isInvariantForm_iff.mpr fun g x y ↦ by
    rw [representation_apply, representation_apply, g.map_app]

/-- The conjugation action of the isometry group on the endomorphisms of the ambient space is
conjugation by the ambient linear equivalence of an isometry. -/
theorem linHom_representation_apply (g : Isometry L L) (A : Module.End ℚ V) :
    (representation L).linHom (representation L) g A = (g : V ≃ₗ[ℚ] V).conj A :=
  LinearMap.ext fun x ↦ by
    simp [Representation.linHom_apply, LinearEquiv.conj_apply_apply, inv_apply, coe_symm]

/-- The isometries `±1` act trivially by conjugation on the self-adjoint endomorphisms. -/
instance instIsTrivialSelfAdjointRepresentationCompZpowersNeg (L : IntegralLattice V) :
    Representation.IsTrivial ((isInvariantForm_representation L).selfAdjointRepresentation.comp
      (Subgroup.zpowers (neg L)).subtype) where
  out g := LinearMap.ext fun A ↦ Subtype.ext <| LinearMap.ext fun x ↦ by
    have hinv : (neg L)⁻¹ = neg L := inv_eq_of_mul_eq_one_right (neg_mul_neg L)
    rcases mem_zpowers_neg_iff.mp g.property with h | h <;> simp [h, hinv]

variable (L) in
/-- **The representation of the isometry group modulo `{±1}` on the self-adjoint
endomorphisms.** The quotient of the isometry group of a lattice by `{±1}` acts on the
endomorphisms of the ambient space that are self-adjoint for the form by conjugation: the class
of an isometry `g` maps `A` to `g ∘ A ∘ g⁻¹`. For a nondegenerate form this is the symmetric
square of the ambient space; for the Leech lattice it is the representation of dimension `300`
of `Co₁`. -/
noncomputable def selfAdjointRepresentation :
    Representation ℚ (Isometry L L ⧸ Subgroup.zpowers (neg L)) L.form.selfAdjointSubmodule :=
  (isInvariantForm_representation L).selfAdjointRepresentation.ofQuotient
    (Subgroup.zpowers (neg L))

/-- The class of an isometry acts on the self-adjoint endomorphisms as the isometry does. -/
@[simp]
theorem selfAdjointRepresentation_mk (g : Isometry L L) :
    selfAdjointRepresentation L (g : Isometry L L ⧸ Subgroup.zpowers (neg L)) =
      (isInvariantForm_representation L).selfAdjointRepresentation g :=
  LinearMap.ext fun A ↦ Representation.ofQuotient_coe_apply _ _ g A

/-- The class of an isometry `g` maps a self-adjoint endomorphism `A` to its conjugate
`g ∘ A ∘ g⁻¹`. -/
theorem coe_selfAdjointRepresentation_mk_apply (g : Isometry L L)
    (A : L.form.selfAdjointSubmodule) :
    (selfAdjointRepresentation L (g : Isometry L L ⧸ Subgroup.zpowers (neg L)) A :
      Module.End ℚ V) = (g : V ≃ₗ[ℚ] V).conj A := by
  rw [selfAdjointRepresentation_mk, IsInvariantForm.coe_selfAdjointRepresentation_apply,
    linHom_representation_apply]

end TauCeti.IntegralLattice.Isometry
