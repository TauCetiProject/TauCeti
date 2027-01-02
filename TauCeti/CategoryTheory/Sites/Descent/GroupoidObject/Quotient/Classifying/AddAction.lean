/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.AddAction
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Classifying
public import TauCeti.CategoryTheory.Sites.GroupoidObject.AddAction.Point

/-!
# The quotient of a point by an additive group object is a classifying stack

Let `C` be a cartesian monoidal category with a subcanonical topology `J`, and let `E` be an
additive group object of `C`. Its functor of points `T ↦ (T ⟶ E)`, written multiplicatively, is a
sheaf of groups `h_E` (`CategoryTheory.GrothendieckTopology.yonedaAddGrpObjToGrp`). For an action
of `E` on a terminal object `P`, necessarily trivial, this file identifies the quotient stack
`[P/E]` of `TauCeti.Stack.quotient` with the classifying stack `B h_E = TauCeti.Stack.classifying`
of the sheaf of groups `h_E`.

Forgetting the point of `P` gives a morphism from the action groupoid of `E` on any `P` to the
action groupoid of `h_E` on the point
(`TauCeti.CategoryTheory.AddModObj.actionGroupoid.toPointHom`), hence a morphism `[P/E] ⟶ B h_E`,
which sends the image of a point of `P` to the trivial torsor. If `P` is terminal, the two action
groupoids are isomorphic, so the induced morphisms of quotient stacks are inverse to each other up
to the isomorphisms `TauCeti.Stack.quotient.mapId` and `TauCeti.Stack.quotient.mapComp`
(`TauCeti.Stack.quotient.mapEquivalenceOfInverse`). So, beyond subcanonicity of `J`, `[P/E]` need
not be assumed to be a stack, in contrast with the criterion `TauCeti.Stack.quotient.mapEquivalence`
for local equivalences.

For the additive group `𝔾_a` of the affine line over a scheme `S` and the fppf topology on schemes
over `S`, this says that the quotient of a point by the trivial action of `𝔾_a` is `B𝔾_a`.

## Main declarations

* `TauCeti.CategoryTheory.AddModObj.actionGroupoid.mapToPointHomUnitObjIso J E P`: the morphism
  `[P/E] ⟶ B h_E` induced by `toPointHom J E P` sends the image of a point of `P` to the trivial
  torsor.
* `TauCeti.CategoryTheory.AddModObj.actionGroupoid.quotientEquivalenceClassifying J E hP`: the
  equivalence `[P/E] ≃ B h_E` of pseudofunctors, for a terminal object `P`.

## References

* K. Behrend and B. Fantechi, *The intrinsic normal cone*, Invent. Math. 128 (1997), §1.
* [Stacks Project, Section 78.20](https://stacks.math.columbia.edu/tag/044O)
-/

public noncomputable section

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Bicategory
open scoped AddMonObj

namespace TauCeti.CategoryTheory.AddModObj.actionGroupoid

open Sheaf.MulActionSheaf TauCeti.CategoryTheory.GroupoidObject Pseudofunctor
open scoped Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] (J : GrothendieckTopology C)
  [J.Subcanonical] (E : C) {P : C} [AddGrpObj E] [AddModObj E P] [HasPullbacks C]

variable (P) in
/-- The morphism `[P/E] ⟶ B h_E` induced by `toPointHom J E P` sends the image of a point of `P`
over `U` to the trivial torsor over `U`. -/
def mapToPointHomUnitObjIso (U : C) (x : GroupoidObject.Fiber (actionGroupoid E P) (op U)) :
    ((Stack.quotient.map J (toPointHom J E P)).app (.mk (op U))).toFunctor.obj
        (((Stack.quotient.unit J (actionGroupoid E P)).app (.mk (op U))).toFunctor.obj x) ≅
      Stack.classifying.trivial J (J.yonedaAddGrpObjToGrp E) U :=
  (Cat.Hom.toNatIso (StrongTrans.isoApp (Stack.quotient.unitCompMapIso J (toPointHom J E P))
    (.mk (op U)))).app x ≪≫
    -- the point sheaf has a unique section, so the image of `x` is the unique point over `U`
    eqToIso (congrArg ((Stack.quotient.unit J _).app (.mk (op U))).toFunctor.obj
      (GroupoidObject.Fiber.ext (Subsingleton.elim _ _)))

variable (P) in
/-- The isomorphism `mapToPointHomUnitObjIso J E P U x` is the component at `x` of the isomorphism
`Stack.quotient.unitCompMapIso J (toPointHom J E P)` of strong transformations, followed by the
identification of the image of `x` with the unique point of the point sheaf over `U`. -/
lemma mapToPointHomUnitObjIso_hom (U : C) (x : GroupoidObject.Fiber (actionGroupoid E P) (op U)) :
    (mapToPointHomUnitObjIso J E P U x).hom =
      ((Cat.Hom.toNatIso (StrongTrans.isoApp (Stack.quotient.unitCompMapIso J (toPointHom J E P))
        (.mk (op U)))).app x).hom ≫
        eqToHom (congrArg ((Stack.quotient.unit J _).app (.mk (op U))).toFunctor.obj
          (GroupoidObject.Fiber.ext (Subsingleton.elim _ _))) :=
  (rfl)

variable (hP : IsTerminal P)

/-- **The quotient of a point by an additive group object is a classifying stack.** For an action
of an additive group object `E` on a terminal object `P`, the quotient stack `[P/E]` is equivalent
to the classifying stack of the sheaf of groups of points of `E`. -/
def quotientEquivalenceClassifying :
    Bicategory.Equivalence (Stack.quotient J (actionGroupoid E P))
      (Stack.classifying J (J.yonedaAddGrpObjToGrp E)) :=
  Stack.quotient.mapEquivalenceOfInverse J (toPointHom J E P) (ofPointHom J E hP)
    (toPointHom_comp_ofPointHom J E hP) (ofPointHom_comp_toPointHom J E hP)

/-- The equivalence `[P/E] ≃ B h_E` is induced by `toPointHom J E P`. -/
@[simp]
lemma quotientEquivalenceClassifying_hom :
    (quotientEquivalenceClassifying J E hP).hom = Stack.quotient.map J (toPointHom J E P) :=
  Stack.quotient.mapEquivalenceOfInverse_hom ..

/-- The inverse equivalence `B h_E ≃ [P/E]` is induced by `ofPointHom J E hP`. -/
@[simp]
lemma quotientEquivalenceClassifying_inv :
    (quotientEquivalenceClassifying J E hP).inv = Stack.quotient.map J (ofPointHom J E hP) :=
  Stack.quotient.mapEquivalenceOfInverse_inv ..

end TauCeti.CategoryTheory.AddModObj.actionGroupoid
