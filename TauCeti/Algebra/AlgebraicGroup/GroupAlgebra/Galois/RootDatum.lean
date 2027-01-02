/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.Descent
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.AlgEquiv
public import TauCeti.LinearAlgebra.RootSystem.EquivComp
public import TauCeti.LinearAlgebra.RootSystem.WeightAction
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# Galois action on the points of a torus from a root datum

Given an action on a root datum over a field, act on torus points over its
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
  {P : RootDatum ι X Y}

/-- Transport torus points by the Galois actions on scalars and on the character lattice. -/
def torusPointAction (a : Field.absoluteGaloisGroup k →* P.Aut) :
    Field.absoluteGaloisGroup k →* MulAut (Multiplicative X →* (AlgebraicClosure k)ˣ) :=
  let e := Field.absoluteGaloisGroup.toAlgEquiv (k := k)
  let ρ := (P.weightRepresentation a).comp e.symm.toMonoidHom
  (Representation.diagonalizablePointsAction ρ).comp e.toMonoidHom

/-- The action is induced by the weight representation via the scalar action
on points of a diagonalizable group. -/
theorem torusPointAction_def (a : Field.absoluteGaloisGroup k →* P.Aut) :
    a.torusPointAction =
      let e := Field.absoluteGaloisGroup.toAlgEquiv (k := k)
      let ρ := (P.weightRepresentation a).comp e.symm.toMonoidHom
      (Representation.diagonalizablePointsAction ρ).comp e.toMonoidHom :=
  (rfl)

/-- Apply the inverse action to the character and the direct action to its value. -/
@[simp]
theorem torusPointAction_apply (a : Field.absoluteGaloisGroup k →* P.Aut)
    (σ : Field.absoluteGaloisGroup k) (t : Multiplicative X →* (AlgebraicClosure k)ˣ) (x : X) :
    (a.torusPointAction σ t (.ofAdd x) : AlgebraicClosure k) =
      Field.absoluteGaloisGroup.toAlgEquiv σ (t (.ofAdd ((a σ).weightEquiv.symm x))) := by
  simp only [torusPointAction_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    Representation.coe_diagonalizablePointsAction_apply, toAdd_ofAdd, map_inv,
    MulEquiv.symm_apply_apply, RootPairing.weightRepresentation_apply]
  rw [← RootPairing.Equiv.weightHom_apply_eq_smul, RootPairing.Equiv.weightHom_apply,
    RootPairing.Equiv.weightEquiv_inv, LinearEquiv.coe_inv]

/-- Transport of torus points along an equivalence of root data commutes with the action
of each Galois element whose actions correspond under the equivalence. -/
theorem torusPointAction_comp_weightEquiv_symm
    {ι' X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y'] {Q : RootDatum ι' X' Y'}
    (a : Field.absoluteGaloisGroup k →* P.Aut) (b : Field.absoluteGaloisGroup k →* Q.Aut)
    (e : P.Equiv Q) (σ : Field.absoluteGaloisGroup k) (h : e.autCongr (a σ) = b σ)
    (t : Multiplicative X →* (AlgebraicClosure k)ˣ) :
    b.torusPointAction σ (t.comp e.weightEquiv.symm.toAddEquiv.toMultiplicative.toMonoidHom) =
      (a.torusPointAction σ t).comp e.weightEquiv.symm.toAddEquiv.toMultiplicative.toMonoidHom := by
  let φ := Field.absoluteGaloisGroup.toAlgEquiv (k := k)
  refine Representation.diagonalizablePointsAction_comp_of_apply
    ((Q.weightRepresentation b).comp φ.symm.toMonoidHom)
    ((P.weightRepresentation a).comp φ.symm.toMonoidHom)
    e.weightEquiv.symm.toLinearMap (φ σ) ?_ t
  intro x
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_inv,
    MulEquiv.symm_apply_apply, RootPairing.weightRepresentation_apply, ← h,
    LinearEquiv.coe_toLinearMap, ← RootPairing.Equiv.weightHom_apply_eq_smul,
    RootPairing.Equiv.weightHom_apply,
    LinearEquiv.coe_inv, RootPairing.Equiv.weightEquiv_autCongr, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm, LinearEquiv.symm_apply_apply]

end MonoidHom
