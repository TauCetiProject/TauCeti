/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.AddAction
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Classifying
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.GrpObj

/-!
# The quotient of a point by an additive group object is a classifying stack

Let `C` be a cartesian monoidal category with a subcanonical topology `J`, and let `E` be an
additive group object of `C`. Its functor of points `T ↦ (T ⟶ E)`, written multiplicatively, is a
sheaf of groups `h_E` (`CategoryTheory.GrothendieckTopology.yonedaAddGrpObjToGrp`). For an action
of `E` on a terminal object `P`, necessarily trivial, this file identifies the quotient stack
`[P/E]` of `TauCeti.Stack.quotient` with the classifying stack `B h_E = TauCeti.Stack.classifying`
of the sheaf of groups `h_E`.

Forgetting the point of `P` gives a morphism from the action groupoid of `E` on any `P` to the
action groupoid of `h_E` on the point, hence a morphism `[P/E] ⟶ B h_E`, which sends the image of a
point of `P` to the trivial torsor. If `P` is terminal, the two action groupoids are isomorphic: an
arrow of the action groupoid of `E` on `P` over `T` is a morphism `T ⟶ E ⊗ P`, that is, a point of
`E` over `T`, and an arrow of the action groupoid of `h_E` on the point is a section of `h_E` over
`T`, which is again a point of `E` over `T`; both compose by addition of points. The induced
morphisms of quotient stacks are inverse to each other up to the isomorphisms
`TauCeti.Stack.quotient.mapId` and `TauCeti.Stack.quotient.mapComp`, so no hypothesis on the
topology is needed, in contrast with the criterion `TauCeti.Stack.quotient.mapEquivalence` for
local equivalences.

For the additive group `𝔾_a` of the affine line over a scheme `S` and the fppf topology on schemes
over `S`, this says that the quotient of a point by the trivial action of `𝔾_a` is `B𝔾_a`.

## Main declarations

* `TauCeti.CategoryTheory.AddModObj.actionGroupoid.toPointHom J E P`: the morphism from the action
  groupoid of `E` on `P` to the action groupoid of the sheaf of points of `E` on the point. If `P`
  is terminal, it is an isomorphism, with inverse
  `TauCeti.CategoryTheory.AddModObj.actionGroupoid.ofPointHom J E hP`.
* `TauCeti.CategoryTheory.AddModObj.actionGroupoid.mapToPointHomUnitObjIso J E P`: the induced
  morphism `[P/E] ⟶ B h_E` sends the image of a point of `P` to the trivial torsor.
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
open GrothendieckTopology (yonedaAddGrpObjToGrpObjEquiv)
open scoped Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] (J : GrothendieckTopology C)
  [J.Subcanonical] (E : C) {P : C} [AddGrpObj E] [AddModObj E P]

variable (P) in
/-- The morphism from the action groupoid of `E` acting on `P` to the action groupoid of the sheaf
of points of `E` on the point: an arrow `(e, p)` goes to the section `e`. If `P` is terminal, it is
an isomorphism, with inverse `ofPointHom J E hP`. -/
def toPointHom : Hom (actionGroupoid E P) (point (J.yonedaAddGrpObjToGrp E)).actionGroupoid where
  homX := { app _ := ↾fun _ ↦ PUnit.unit }
  homR :=
    { app _ := ↾fun r ↦ (Multiplicative.ofAdd (r ≫ fst E P), PUnit.unit)
      naturality _ _ φ := by
        ext r
        · exact congrArg Multiplicative.ofAdd (Category.assoc φ.unop r (fst E P))
        · rfl }
  s_homR _ _ := rfl
  t_homR _ _ := rfl
  -- The composite `lift (r' ≫ fst + r ≫ fst) (r ≫ snd)` has first component `r' ≫ fst + r ≫ fst`,
  -- which is the product `ofAdd (r' ≫ fst) * ofAdd (r ≫ fst)` in the multiplicative group.
  homR_c _ r r' _ := Prod.ext (congrArg Multiplicative.ofAdd
    (lift_fst ((r' : _ ⟶ E ⊗ P) ≫ fst E P + (r : _ ⟶ E ⊗ P) ≫ fst E P) _)) rfl

/-- The morphism from the action groupoid of the sheaf of points of `E` on the point to the action
groupoid of `E` on a terminal object `P`: a section `e` goes to the arrow `(e, p)` at the unique
point `p` of `P`. It is inverse to `toPointHom J E P`. -/
def ofPointHom (hP : IsTerminal P) :
    Hom (point (J.yonedaAddGrpObjToGrp E)).actionGroupoid (actionGroupoid E P) where
  homX := { app U := ↾fun _ ↦ hP.from (unop U) }
  homR :=
    { app U := ↾fun r ↦ lift (Multiplicative.toAdd r.1) (hP.from (unop U))
      naturality _ _ φ := by
        ext r
        exact (congrArg (lift _) (hP.hom_ext _ _)).trans (comp_lift φ.unop _ _).symm }
  s_homR U r := lift_snd (Multiplicative.toAdd r.1) (hP.from (unop U))
  t_homR _ _ := hP.hom_ext _ _
  homR_c U r r' _ := by
    -- both sides are determined by their first components, which are the sum of the two sections
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (hP.hom_ext _ _)
    simp only [ConcreteCategory.hom_ofHom, TypeCat.Fun.coe_mk, lift_fst]
    exact toAdd_mul (α := unop U ⟶ E) r'.1 r.1

variable (P) in
/-- The morphism `toPointHom J E P` sends an arrow `(e, p)` to the section `e`. This lemma and the
next two are not `simp` lemmas, since `simp` rewrites the types of sections of representable
presheaves in their left-hand sides; use them with `rw`. -/
lemma yonedaAddGrpObjToGrpObjEquiv_toPointHom_homR_app {U : Cᵒᵖ} (r : unop U ⟶ E ⊗ P) :
    yonedaAddGrpObjToGrpObjEquiv E U ((toPointHom J E P).homR.app U r).1 =
      Multiplicative.ofAdd (r ≫ fst E P) :=
  (rfl)

/-- The morphism `ofPointHom J E hP` sends an object to the unique point of `P`. -/
lemma ofPointHom_homX_app (hP : IsTerminal P) {U : Cᵒᵖ}
    (x : (point (J.yonedaAddGrpObjToGrp E)).sheaf.obj.obj U) :
    (ofPointHom J E hP).homX.app U x = hP.from (unop U) :=
  (rfl)

/-- The morphism `ofPointHom J E hP` sends an arrow `(e, *)` to the arrow `(e, p)` at the unique
point `p` of `P`. -/
lemma ofPointHom_homR_app (hP : IsTerminal P) {U : Cᵒᵖ}
    (r : (point (J.yonedaAddGrpObjToGrp E)).actionGroupoid.R.obj U) :
    (ofPointHom J E hP).homR.app U r =
      lift (Multiplicative.toAdd (yonedaAddGrpObjToGrpObjEquiv E U r.1)) (hP.from (unop U)) :=
  (rfl)

variable (hP : IsTerminal P)

/-- `ofPointHom J E hP` is a left inverse of `toPointHom J E P`. -/
lemma toPointHom_comp_ofPointHom :
    (toPointHom J E P).comp (ofPointHom J E hP) = Hom.id (actionGroupoid E P) := by
  refine Hom.ext (NatTrans.ext (funext fun U ↦ ?_)) (NatTrans.ext (funext fun U ↦ ?_))
  · ext x
    exact hP.hom_ext _ _
  · ext r
    exact CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (hP.hom_ext _ _)

/-- `ofPointHom J E hP` is a right inverse of `toPointHom J E P`. -/
lemma ofPointHom_comp_toPointHom :
    (ofPointHom J E hP).comp (toPointHom J E P) =
      Hom.id (point (J.yonedaAddGrpObjToGrp E)).actionGroupoid := by
  refine Hom.ext (NatTrans.ext (funext fun U ↦ ?_)) (NatTrans.ext (funext fun U ↦ ?_))
  · ext x
    rfl
  · ext r
    · exact congrArg Multiplicative.ofAdd (lift_fst _ _)
    · rfl

variable [HasPullbacks C]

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

/-- **The quotient of a point by an additive group object is a classifying stack.** For an action
of an additive group object `E` on a terminal object `P`, the quotient stack `[P/E]` is equivalent
to the classifying stack of the sheaf of groups of points of `E`. -/
def quotientEquivalenceClassifying :
    Bicategory.Equivalence (Stack.quotient J (actionGroupoid E P))
      (Stack.classifying J (J.yonedaAddGrpObjToGrp E)) :=
  .mkOfAdjointifyCounit
    ((Stack.quotient.mapId J _).symm ≪≫
      eqToIso (congrArg (Stack.quotient.map J) (toPointHom_comp_ofPointHom J E hP).symm) ≪≫
        Stack.quotient.mapComp J _ _)
    ((Stack.quotient.mapComp J _ _).symm ≪≫
      eqToIso (congrArg (Stack.quotient.map J) (ofPointHom_comp_toPointHom J E hP)) ≪≫
        Stack.quotient.mapId J _)

/-- The equivalence `[P/E] ≃ B h_E` is induced by `toPointHom J E P`. -/
@[simp]
lemma quotientEquivalenceClassifying_hom :
    (quotientEquivalenceClassifying J E hP).hom = Stack.quotient.map J (toPointHom J E P) :=
  (rfl)

/-- The inverse equivalence `B h_E ≃ [P/E]` is induced by `ofPointHom J E hP`. -/
@[simp]
lemma quotientEquivalenceClassifying_inv :
    (quotientEquivalenceClassifying J E hP).inv = Stack.quotient.map J (ofPointHom J E hP) :=
  (rfl)

end TauCeti.CategoryTheory.AddModObj.actionGroupoid
