/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Profinite
public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.Descent
public import TauCeti.LinearAlgebra.RootSystem.DualAction.Based
public import TauCeti.Algebra.AlgebraicGroup.Pinning.RootModel.TorusEmbedding
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.AlgEquiv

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

open CategoryTheory

namespace TauCeti.LanglandsDual

universe u

variable {k : Type u} [Field k] {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} {b : P.Base}

/-- Transport torus points by the Galois actions on scalars and on the character lattice. -/
def torusPointAction (a : Field.absoluteGaloisGroup k →* b.basedAut) :
    Field.absoluteGaloisGroup k →* MulAut (Multiplicative X →* (AlgebraicClosure k)ˣ) :=
  let e := Field.absoluteGaloisGroup.toAlgEquiv (k := k)
  let ρ := (P.weightRepresentation (b.basedAut.subtype.comp a)).comp e.symm.toMonoidHom
  (Representation.diagonalizablePointsAction ρ).comp e.toMonoidHom

/-- Apply the inverse action to the character and the direct action to its value. -/
theorem torusPointAction_apply (a : Field.absoluteGaloisGroup k →* b.basedAut)
    (σ : Field.absoluteGaloisGroup k) (t : Multiplicative X →* (AlgebraicClosure k)ˣ) (x : X) :
    (torusPointAction a σ t (.ofAdd x) : AlgebraicClosure k) =
      Field.absoluteGaloisGroup.toAlgEquiv σ (t (.ofAdd ((a σ).val.weightEquiv.symm x))) := by
  simp [torusPointAction]
  rfl

section

variable {G : _root_.CommHopfAlgCat.{u} k}
  {H : _root_.CommHopfAlgCat.{u} (AlgebraicClosure k)}

/-- The Galois action before correcting the chosen Borel pair by inner conjugation. -/
def geometricAction (e : H ≅ CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G) :
    Field.absoluteGaloisGroup k →*
      MulAut (WithConv (H →ₐ[AlgebraicClosure k] AlgebraicClosure k)) :=
  (BialgEquiv.scalarActionOnPoints (k := k) (K := AlgebraicClosure k) (A := G)
    (_root_.CommHopfAlgCat.ofIso e.symm) (AlgebraicClosure k)).comp
      Field.absoluteGaloisGroup.toAlgEquiv.toMonoidHom

/-- On functions defined over the base field the geometric action acts on values. -/
theorem geometricAction_apply (e : H ≅ CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G)
    (σ : Field.absoluteGaloisGroup k) (x : WithConv (H →ₐ[AlgebraicClosure k] AlgebraicClosure k))
    (a : G) :
    (geometricAction e σ x).ofConv (e.inv (TensorProduct.tmul k (1 : AlgebraicClosure k) a)) =
      Field.absoluteGaloisGroup.toAlgEquiv σ
        (x.ofConv (e.inv (TensorProduct.tmul k (1 : AlgebraicClosure k) a))) := by
  have he : _root_.CommHopfAlgCat.ofIso e.symm (TensorProduct.tmul k (1 : AlgebraicClosure k) a) =
      e.inv (TensorProduct.tmul k (1 : AlgebraicClosure k) a) :=
    _root_.CommHopfAlgCat.ofIso_apply e.symm _
  rw [← he, geometricAction, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  exact BialgEquiv.scalarActionOnPoints_apply_one_tmul (k := k) (K := AlgebraicClosure k) (A := G)
      (_root_.CommHopfAlgCat.ofIso e.symm) (Field.absoluteGaloisGroup.toAlgEquiv σ) x a

end

/-- Base points of the Borel selected by a pinning. -/
abbrev borelPoints {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
    {H : _root_.CommHopfAlgCat.{u} R} [Algebra.Smooth R H] {r : ℕ} (p : Pinning R H r) :
    Subgroup (WithConv (H →ₐ[R] R)) :=
  CommHopfAlgCat.quotientPointsSubgroup H p.borel (CommAlgCat.of R R)

/-- A coordinate Hopf algebra for the geometric fiber, identified with
the scalar extension of the given group. -/
structure GeometricModel (G : ReductiveCommHopfAlgCat.{u} k) where
  /-- A coordinate Hopf algebra for the group over the algebraic closure. -/
  obj : _root_.CommHopfAlgCat.{u} (AlgebraicClosure k)
  /-- The identification of this model with the original group after scalar extension. -/
  identify : obj ≅ CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G.obj.obj

/-- The geometric fiber is smooth in every presentation. -/
instance GeometricModel.smooth {G : ReductiveCommHopfAlgCat.{u} k} (M : GeometricModel G) :
    Algebra.Smooth (AlgebraicClosure k) M.obj := by
  let : Algebra.Smooth k G.obj.obj := G.property.smooth
  let : Algebra.Smooth (AlgebraicClosure k)
      (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G.obj.obj) :=
    Algebra.Smooth.baseChange k G.obj.obj (AlgebraicClosure k)
  exact Algebra.Smooth.of_equiv (_root_.CommHopfAlgCat.ofIso M.identify.symm).toAlgEquiv

/-- A geometric realization of the absolute based root datum of a connected
reductive group. The finite Galois extension is required to split the based
action. The same conjugator transports the Borel and all points of its torus. -/
structure AbsoluteRootData (G : ReductiveCommHopfAlgCat.{u} k) where
  /-- A model of the geometric fiber. -/
  fiber : GeometricModel G
  /-- Indices for the absolute roots and their corresponding coroots. -/
  index : Type
  /-- The character lattice of the geometric maximal torus. -/
  character : Type
  /-- The cocharacter lattice paired with the absolute character lattice. -/
  cocharacter : Type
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
      (∀ x, x ∈ borelPoints pinning ↔
        g * geometricAction fiber.identify σ x * g⁻¹ ∈ borelPoints pinning) ∧
      ∀ t, g * geometricAction fiber.identify σ (model.torusPoints t) * g⁻¹ =
        model.torusPoints (torusPointAction (k := k)
          (splittingAction.comp (AlgEquiv.restrictNormalHom splittingField)) σ t)

namespace AbsoluteRootData

attribute [instance] charAdd cocharAdd

variable {G : ReductiveCommHopfAlgCat.{u} k} (A : AbsoluteRootData G)

/-- The geometric action transported back to the based root datum. -/
def galoisAction : Field.absoluteGaloisGroup k →* A.base.basedAut :=
  A.splittingAction.comp (AlgEquiv.restrictNormalHom A.splittingField)

theorem galoisAction_def :
    A.galoisAction =
      A.splittingAction.comp (AlgEquiv.restrictNormalHom A.splittingField) :=
  (rfl)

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
  rw [A.dualGaloisAction_factor]
  exact (Set.finite_range (A.base.dualGaloisAction A.splittingAction)).subset
    (Set.range_comp_subset_range
      (AlgEquiv.restrictNormalHom A.splittingField :
        Field.absoluteGaloisGroup k →* Gal(A.splittingField/k))
      (A.base.dualGaloisAction A.splittingAction))

/-- The kernel of the based action on the dual datum is open for the Krull topology. -/
theorem dualGaloisAction_open :
    IsOpen (A.dualGaloisAction.ker : Set (Field.absoluteGaloisGroup k)) := by
  rw [A.dualGaloisAction_factor]
  exact (isOpen_discrete ((A.base.dualGaloisAction A.splittingAction).ker :
    Set Gal(A.splittingField/k))).preimage
    (InfiniteGalois.restrictNormalHom_continuous A.splittingField.toIntermediateField)

/-- Simultaneous Galois transport preserves evaluation of a character
on a cocharacter. -/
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
