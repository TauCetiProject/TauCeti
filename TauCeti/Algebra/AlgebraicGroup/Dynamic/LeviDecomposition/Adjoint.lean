/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Lie
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Adjoint
public import TauCeti.RepresentationTheory.Intertwining.Transport

/-!
# The adjoint action of a parabolic on the differential kernel

The kernel of the dynamic limit is normal in the parabolic. Its Lie algebra
can be viewed either in derivations of the parabolic coordinate ring or in
the ambient Lie algebra. We transport its adjoint action to the Lie ideal
in the latter description.
-/

public noncomputable section

open TauCeti TauCeti.Cocharacter WithConv Derivation

namespace BialgHom

universe u

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
  (l : H →ₐc[R] LaurentPolynomial R) {B : Type*} [CommRing B] [Algebra R B]

local notation "P" => parabolicDefiningHopfIdeal l
local notation "N" => CommHopfAlgCat.kernelHopfIdeal (parabolicLimitToLeviCoordinateMap l)

/-- The Lie algebra of the kernel of the Levi projection, in the parabolic Lie algebra. -/
def unipotentLieIdealEquiv :
    (N).lieSubalgebra (B := B) ≃ₗ[B] unipotentLieIdeal (B := B) l := by
  let e := (HopfIdeal.quotientLieEquiv (B := B) P).toLinearEquiv
  refine e.ofSubmodules (N).lieSubalgebra.toSubmodule (unipotentLieIdeal l).toSubmodule ?_
  refine Submodule.ext fun x ↦ ?_
  rw [Submodule.mem_map_equiv]
  change (HopfIdeal.quotientLieEquiv P).symm x ∈ (N).lieSubalgebra ↔ x ∈ unipotentLieIdeal l
  rw [mem_unipotentLieIdeal, kernelHopfIdeal_parabolicLimitToLeviCoordinateMap,
    CommHopfAlgCat.hom_mkQuotient, HopfIdeal.quotientLieEquiv_symm_mem_lieSubalgebra_map_iff]

@[simp]
theorem coe_unipotentLieIdealEquiv_apply (x : (N).lieSubalgebra (B := B)) :
    (l.unipotentLieIdealEquiv x).val = HopfIdeal.quotientLieEquiv P x.val := by
  rw [unipotentLieIdealEquiv, LinearEquiv.ofSubmodules_apply]
  rfl

@[simp]
theorem coe_unipotentLieIdealEquiv_symm_apply (x : unipotentLieIdeal (B := B) l) :
    (l.unipotentLieIdealEquiv.symm x).val = (HopfIdeal.quotientLieEquiv P).symm x.val := by
  rw [unipotentLieIdealEquiv, LinearEquiv.ofSubmodules_symm_apply]
  rfl

variable (B) in
/-- The adjoint action of the parabolic on the Lie ideal of the dynamic unipotent subgroup. -/
def unipotentAdjoint : Representation B (WithConv (l.parabolicGroup →ₐ[R] B))
    (unipotentLieIdeal (B := B) l) :=
  ((CommHopfAlgCat.isNormal_kernelHopfIdeal
    (parabolicLimitToLeviCoordinateMap l)).adjointRepresentation B).transport
      l.unipotentLieIdealEquiv

/-- In derivation coordinates the parabolic acts by the usual adjoint representation. -/
@[simp]
theorem coe_unipotentAdjoint_apply (p : WithConv (l.parabolicGroup →ₐ[R] B))
    (v : unipotentLieIdeal (B := B) l) :
    (l.unipotentAdjoint B p v).val = HopfIdeal.quotientLieEquiv P
      (adjointRepresentation R l.parabolicGroup B p
        ((HopfIdeal.quotientLieEquiv P).symm v.val)) := by
  rw [unipotentAdjoint, Representation.transport_apply, coe_unipotentLieIdealEquiv_apply,
    HopfIdeal.IsNormal.coe_adjointRepresentation_apply, coe_unipotentLieIdealEquiv_symm_apply]

end BialgHom
