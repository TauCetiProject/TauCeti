/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.Descent
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.AlgEquiv
public import TauCeti.LinearAlgebra.RootSystem.WeightAction
public import TauCeti.LinearAlgebra.RootSystem.Weyl.BasedAut

/-!
# Galois action on the points of a torus from a based root datum

Given an action on a based root datum over a field, act on torus points over its
algebraic closure. For a character `x` and a point `t`, evaluate `σ • t` at `x`
by applying `σ` to the value of `t` at `σ⁻¹ • x`. This does not require a
realization of the root datum by a reductive group.

See Buzzard–Gee, _The conjectural connections between automorphic representations
and Galois representations_, §2.1.
-/

public noncomputable section

universe u

namespace MonoidHom

variable {k : Type u} [Field k] {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} {b : P.Base}

/-- Transport torus points by the Galois actions on scalars and on the character lattice. -/
def torusPointAction (a : Field.absoluteGaloisGroup k →* b.basedAut) :
    Field.absoluteGaloisGroup k →* MulAut (Multiplicative X →* (AlgebraicClosure k)ˣ) :=
  let e := Field.absoluteGaloisGroup.toAlgEquiv (k := k)
  let ρ := (P.weightRepresentation (b.basedAut.subtype.comp a)).comp e.symm.toMonoidHom
  (Representation.diagonalizablePointsAction ρ).comp e.toMonoidHom

/-- The action is induced by the weight representation via the scalar action
on points of a diagonalizable group. -/
theorem torusPointAction_def (a : Field.absoluteGaloisGroup k →* b.basedAut) :
    a.torusPointAction =
      let e := Field.absoluteGaloisGroup.toAlgEquiv (k := k)
      let ρ := (P.weightRepresentation (b.basedAut.subtype.comp a)).comp e.symm.toMonoidHom
      (Representation.diagonalizablePointsAction ρ).comp e.toMonoidHom :=
  (rfl)

/-- Apply the inverse action to the character and the direct action to its value. -/
@[simp]
theorem torusPointAction_apply (a : Field.absoluteGaloisGroup k →* b.basedAut)
    (σ : Field.absoluteGaloisGroup k) (t : Multiplicative X →* (AlgebraicClosure k)ˣ) (x : X) :
    (a.torusPointAction σ t (.ofAdd x) : AlgebraicClosure k) =
      Field.absoluteGaloisGroup.toAlgEquiv σ (t (.ofAdd ((a σ).val.weightEquiv.symm x))) := by
  simp only [torusPointAction_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    Representation.coe_diagonalizablePointsAction_apply, toAdd_ofAdd, map_inv,
    MulEquiv.symm_apply_apply, RootPairing.weightRepresentation_apply, Subgroup.coe_subtype]
  rw [← RootPairing.Equiv.weightHom_apply_eq_smul, RootPairing.Equiv.weightHom_apply,
    RootPairing.Equiv.weightEquiv_inv, LinearEquiv.coe_inv]

end MonoidHom
