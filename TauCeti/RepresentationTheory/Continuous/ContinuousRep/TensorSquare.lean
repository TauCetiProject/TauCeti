/-
Copyright (c) 2027 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.ExteriorPower
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Operations
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.SymmetricPower
public import TauCeti.RepresentationTheory.Tensor.Square

/-!
# The tensor square of a continuous representation

When two is invertible, the binary tensor square splits continuously into the product of the
quotient symmetric square and the exterior square. The algebraic splitting is
`Representation.tprodSelfEquivSymmetricExterior`. The module topologies make the splitting
and its inverse continuous.

* `TauCeti.ContinuousRep.tprodSelfIsoSymmetricExterior` is the continuous splitting.
* `TauCeti.ContinuousRep.tprodSelfIsoSymmetricExterior_tmul` computes it on pure tensors.
-/

public section

open scoped TensorProduct

namespace TauCeti.ContinuousRep

variable {Γ M : Type*} {A : Type}
  [Monoid Γ] [TopologicalSpace Γ]
  [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [Invertible (2 : A)]
  [AddCommGroup M] [Module A M] [TopologicalSpace M] [IsModuleTopology A M] [Module.Finite A M]
  [TopologicalSpace (M ⊗[A] M)] [IsModuleTopology A (M ⊗[A] M)]
  [TopologicalSpace (Sym[A]^2M)] [IsModuleTopology A (Sym[A]^2M)]
  [TopologicalSpace (⋀[A]^2 M)] [IsModuleTopology A (⋀[A]^2 M)]

/-- When two is invertible, the binary tensor square of a continuous representation is
continuously isomorphic to the product of its quotient symmetric square and exterior square. -/
noncomputable def tprodSelfIsoSymmetricExterior (ρ : ContinuousRep Γ A M) :
    Iso (ρ.tprod ρ) ((ρ.symmetricPower 2).prod (ρ.exteriorPower 2)) :=
  Iso.ofEquiv <| .mk ρ.toRepresentation.tprodSelfEquivSymmetricExterior.toLinearEquiv
    fun g ↦ by
      simpa only [Representation.Equiv.toLinearEquiv_toLinearMap, toRepresentation_tprod,
        toRepresentation_prod, toRepresentation_symmetricPower, toRepresentation_exteriorPower]
        using ρ.toRepresentation.tprodSelfEquivSymmetricExterior.toIntertwiningMap.isIntertwining' g

/-- The continuous splitting has the same underlying linear equivalence as the algebraic
splitting of the binary tensor square. -/
@[simp]
theorem tprodSelfIsoSymmetricExterior_toLinearEquiv (ρ : ContinuousRep Γ A M) :
    ρ.tprodSelfIsoSymmetricExterior.toContinuousLinearEquiv.toLinearEquiv =
      ρ.toRepresentation.tprodSelfEquivSymmetricExterior.toLinearEquiv := by
  apply LinearEquiv.ext
  intro x
  rw [ContinuousLinearEquiv.coe_toLinearEquiv, Iso.coe_toContinuousLinearEquiv,
    tprodSelfIsoSymmetricExterior, Iso.ofEquiv_apply]
  simp

/-- A pure tensor is sent to its quotient symmetric class and its wedge. -/
@[simp]
theorem tprodSelfIsoSymmetricExterior_tmul (ρ : ContinuousRep Γ A M) (x y : M) :
    ρ.tprodSelfIsoSymmetricExterior (x ⊗ₜ[A] y) =
      (SymmetricPower.tprod A ![x, y], _root_.exteriorPower.ιMulti A 2 ![x, y]) := by
  rw [← Iso.coe_toContinuousLinearEquiv, ← ContinuousLinearEquiv.coe_toLinearEquiv,
    tprodSelfIsoSymmetricExterior_toLinearEquiv, Representation.Equiv.toLinearEquiv_apply]
  exact ρ.toRepresentation.tprodSelfEquivSymmetricExterior_tmul x y


/-- The inverse splitting adds the symmetric and antisymmetric representatives and
identifies the degree-two tensor power with the binary tensor square. -/
@[simp]
theorem tprodSelfIsoSymmetricExterior_symm_apply (ρ : ContinuousRep Γ A M)
    (z : (Sym[A]^2M) × (⋀[A]^2 M)) :
    ρ.tprodSelfIsoSymmetricExterior.symm z =
      (TauCeti.tensorProductEquivTensorSquare A M).symm
        (SymmetricPower.toTensorSquare A M z.1 + _root_.exteriorPower.toTensorSquare A M z.2) := by
  rw [← Iso.coe_toContinuousLinearEquiv, Iso.toContinuousLinearEquiv_symm,
    ← ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.toLinearEquiv_symm,
    tprodSelfIsoSymmetricExterior_toLinearEquiv, Representation.Equiv.coe_symm]
  exact ρ.toRepresentation.tprodSelfEquivSymmetricExterior_symm_apply z

end TauCeti.ContinuousRep
