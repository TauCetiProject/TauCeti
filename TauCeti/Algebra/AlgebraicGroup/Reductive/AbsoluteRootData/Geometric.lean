/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Profinite
public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.Descent
public import TauCeti.LinearAlgebra.RootSystem.DualAction.Based
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Point.Galois
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Points
public import TauCeti.Algebra.AlgebraicGroup.Reductive.GeometricModel
import TauCeti.Algebra.Group.Subgroup.Finite

/-!
# The based Galois action of a reductive group

An absolute based root datum is supplied with its geometric realization.
The compatibility test uses a single conjugator for the torus and Borel
for each σ. It allows inner forms and makes no descent assumption on
the chosen pinning. The finite action uses restriction to a finite
Galois extension in the chosen algebraic closure.
A finite Galois level need only split the action on the based root datum.
The scalar action on geometric points still uses the full absolute Galois group.
In particular the chosen torus need not descend to the ground field.

The construction complements `TauCeti.AbsoluteRootData` in
`TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Basic`, which starts with
a maximal torus over the ground field. Here the Borel and torus come from a geometric
pinning. Inner conjugation must transport the pair simultaneously. No choice of a
conjugating element belongs to the resulting data.

See Buzzard–Gee, _The conjectural connections between automorphic representations
and Galois representations_, §2.1.
-/

public section

noncomputable section

universe u v w z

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

namespace TauCeti.LanglandsDual

variable {k : Type u} [Field k]

/-- A geometric realization of the absolute based root datum of a connected
reductive group. The finite Galois extension is required to split the based
action. The same conjugator transports the Borel and all points of its torus. -/
structure AbsoluteRootData (G : ReductiveCommHopfAlgCat.{u} k) where
  /-- A model of the geometric fiber. -/
  fiber : G.GeometricModel
  /-- Indices for the absolute roots and their corresponding coroots. -/
  index : Type v
  /-- The character lattice of the geometric maximal torus. -/
  character : Type w
  /-- The cocharacter lattice paired with the absolute character lattice. -/
  cocharacter : Type z
  [charAdd : AddCommGroup character]
  [cocharAdd : AddCommGroup cocharacter]
  /-- The absolute root datum, including its pairing and the roots and coroots. -/
  pairing : RootDatum index character cocharacter
  /-- The base of simple roots selected by the Borel subgroup. -/
  base : pairing.Base
  /-- The dimension of the maximal torus, including the central directions. -/
  rank : ℕ
  /-- The geometric pinning specifying the torus and Borel subgroup. -/
  pinning : Pinning (AlgebraicClosure k) fiber.obj rank
  /-- The realization of the based root datum on the pinned torus. -/
  model : pinning.torus.RootModel pinning.borel base
  /-- A finite Galois extension through which the based action factors. -/
  splittingField : FiniteGaloisIntermediateField k (AlgebraicClosure k)
  /-- The action of the finite Galois group by automorphisms preserving the base. -/
  splittingAction : Gal(splittingField/k) →* base.basedAut
  /-- For each Galois element a single inner automorphism recovers both the chosen Borel
  and the prescribed action on the chosen torus. -/
  compatible : ∀ σ : Field.absoluteGaloisGroup k,
    ∃ g : WithConv (fiber.obj →ₐ[AlgebraicClosure k] AlgebraicClosure k),
      (∀ x, x ∈ pinning.borelPoints ↔
        g * fiber.identify.geometricAction σ x * g⁻¹ ∈ pinning.borelPoints) ∧
      ∀ t, g * fiber.identify.geometricAction σ (model.torusPoints t) * g⁻¹ =
        model.torusPoints
          ((splittingAction.comp (AlgEquiv.restrictNormalHom splittingField)).torusPointAction σ t)

namespace AbsoluteRootData

attribute [instance] charAdd cocharAdd

variable {G : ReductiveCommHopfAlgCat.{u} k} (A : AbsoluteRootData.{u, v, w, z} G)

/-- The geometric action transported back to the based root datum. -/
def galoisAction : Field.absoluteGaloisGroup k →* A.base.basedAut :=
  A.splittingAction.comp (AlgEquiv.restrictNormalHom A.splittingField)

theorem galoisAction_def :
    A.galoisAction =
      A.splittingAction.comp (AlgEquiv.restrictNormalHom A.splittingField) :=
  (rfl)

/-- The based action factors through a finite Galois group, so its image is finite. -/
theorem galoisAction_finite : Set.Finite (Set.range A.galoisAction) := by
  rw [← MonoidHom.coe_range, ← Set.finite_coe_iff, SetLike.coe_sort_coe, A.galoisAction_def]
  exact MonoidHom.finite_range_comp (AlgEquiv.restrictNormalHom A.splittingField) A.splittingAction

/-- The based action has open kernel for the Krull topology. -/
theorem isOpen_ker_galoisAction :
    IsOpen (A.galoisAction.ker : Set (Field.absoluteGaloisGroup k)) := by
  rw [A.galoisAction_def]
  exact (isOpen_discrete (A.splittingAction.ker : Set _)).preimage
    (InfiniteGalois.restrictNormalHom_continuous A.splittingField.toIntermediateField)

/-- The based action on the Langlands dual datum. -/
def dualGaloisAction : Field.absoluteGaloisGroup k →* A.base.flip.basedAut :=
  A.base.dualGaloisAction A.galoisAction

theorem dualGaloisAction_def :
    A.dualGaloisAction = A.base.dualGaloisAction A.galoisAction :=
  (rfl)

/-- Passing to the dual commutes with restriction to the chosen finite Galois level. -/
theorem dualGaloisAction_factor :
    A.dualGaloisAction =
      (A.base.dualGaloisAction A.splittingAction).comp
        (AlgEquiv.restrictNormalHom A.splittingField) :=
  A.base.dualGaloisAction_comp _ _

/-- Only finitely many based automorphisms occur in the dual action. -/
theorem dualGaloisAction_finite : Set.Finite (Set.range A.dualGaloisAction) := by
  rw [← MonoidHom.coe_range, ← Set.finite_coe_iff, SetLike.coe_sort_coe,
    A.dualGaloisAction_factor]
  exact MonoidHom.finite_range_comp (AlgEquiv.restrictNormalHom A.splittingField)
    (A.base.dualGaloisAction A.splittingAction)

/-- The kernel of the based action on the dual datum is open for the Krull topology. -/
theorem isOpen_ker_dualGaloisAction :
    IsOpen (A.dualGaloisAction.ker : Set (Field.absoluteGaloisGroup k)) := by
  have h : A.dualGaloisAction = (A.base.basedAutFlip : _ →* _).comp A.galoisAction := by
    rw [A.dualGaloisAction_def]
    exact MonoidHom.ext fun σ ↦ A.base.dualGaloisAction_apply _ σ
  rw [h, MonoidHom.ker_mulEquiv_comp]
  exact A.isOpen_ker_galoisAction

/-- Simultaneous Galois transport preserves evaluation of a character
on a cocharacter. -/
@[simp↓]
theorem pairing_invariant (σ : Field.absoluteGaloisGroup k)
    (x : A.character) (y : A.cocharacter) :
    A.pairing.toLinearMap
      (A.pairing.weightRepresentation (A.base.basedAut.subtype.comp A.galoisAction) σ x)
      (A.pairing.flip.weightRepresentation
        (A.base.flip.basedAut.subtype.comp A.dualGaloisAction) σ y) =
      A.pairing.toLinearMap x y := by
  rw [dualGaloisAction_def, RootPairing.Base.subtype_comp_dualGaloisAction,
    RootPairing.weightRepresentation_dualGaloisAction]
  exact A.pairing.toLinearMap_weightRepresentation_dualGaloisRepresentation _ σ x y

end AbsoluteRootData

end TauCeti.LanglandsDual
