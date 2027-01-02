/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.GroupoidObject
public import TauCeti.CategoryTheory.Sites.GroupoidObject.AddAction
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.GrpObj

/-!
# The action groupoid of an additive group object on a point

Let `C` be a cartesian monoidal category with a subcanonical topology `J`, and let `E` be an
additive group object of `C`. Its functor of points `T ↦ (T ⟶ E)`, written multiplicatively, is a
sheaf of groups `h_E` (`CategoryTheory.GrothendieckTopology.yonedaAddGrpObjToGrp`).

Forgetting the point of `P` gives a morphism from the action groupoid of `E` on any object `P` to
the action groupoid of `h_E` on the point. If `P` is terminal, it is an isomorphism: an arrow of the
action groupoid of `E` on `P` over `T` is a morphism `T ⟶ E ⊗ P`, that is, a point of `E` over `T`,
and an arrow of the action groupoid of `h_E` on the point is a section of `h_E` over `T`, which is
again a point of `E` over `T`; both compose by addition of points.

## Main declarations

* `TauCeti.CategoryTheory.AddModObj.actionGroupoid.toPointHom J E P`: the morphism from the action
  groupoid of `E` on `P` to the action groupoid of the sheaf of points of `E` on the point.
* `TauCeti.CategoryTheory.AddModObj.actionGroupoid.ofPointHom J E hP`: its inverse, for a terminal
  object `P` (`toPointHom_comp_ofPointHom`, `ofPointHom_comp_toPointHom`).

## References

* K. Behrend and B. Fantechi, *The intrinsic normal cone*, Invent. Math. 128 (1997), §1.
-/

public section

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open scoped AddMonObj

namespace TauCeti.CategoryTheory.AddModObj.actionGroupoid

open Sheaf.MulActionSheaf TauCeti.CategoryTheory.GroupoidObject
open Sheaf.MulActionSheaf.actionGroupoid (R_map_apply c_apply)
open GrothendieckTopology (yonedaAddGrpObjToGrpObjEquiv yonedaAddGrpObjToGrpObjEquiv_map
  yonedaAddGrpObjToGrpObjEquiv_symm_map)

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] (J : GrothendieckTopology C)
  [J.Subcanonical] (E : C) {P : C} [AddGrpObj E] [AddModObj E P]

variable (P) in
/-- The morphism from the action groupoid of `E` acting on `P` to the action groupoid of the sheaf
of points of `E` on the point: an arrow `(e, p)` goes to the section `e`. If `P` is terminal, it is
an isomorphism, with inverse `ofPointHom J E hP`. -/
def toPointHom : Hom (actionGroupoid E P) (point (J.yonedaAddGrpObjToGrp E)).actionGroupoid where
  homX := { app _ := ↾fun _ ↦ PUnit.unit }
  homR :=
    { app U := ↾fun r ↦
        ((yonedaAddGrpObjToGrpObjEquiv E U).symm (.ofAdd (r ≫ fst E P)), PUnit.unit)
      naturality _ _ φ := by
        ext r
        · -- restricting a point `r` of `E ⊗ P` along `φ` is precomposition with `φ.unop`
          simp only [TypeCat.Fun.toFun_apply, types_comp_apply]
          rw [R_map_apply]
          exact (congrArg (fun x ↦ (yonedaAddGrpObjToGrpObjEquiv E _).symm (.ofAdd x))
            (Category.assoc φ.unop r (fst E P))).trans
              (yonedaAddGrpObjToGrpObjEquiv_symm_map (J := J) E φ _).symm
        · rfl }
  s_homR _ _ := rfl
  t_homR _ _ := rfl
  homR_c U r r' _ := by
    rw [c_apply]
    refine Prod.ext ?_ rfl
    -- the composite of `r` and `r'` is `lift (r' ≫ fst + r ≫ fst) (r ≫ snd)`, and `toPointHom`
    -- sends an arrow `r` to the section given by `r ≫ fst`
    change (yonedaAddGrpObjToGrpObjEquiv E U).symm
        (.ofAdd (lift ((r' : _ ⟶ E ⊗ P) ≫ fst E P + (r : _ ⟶ E ⊗ P) ≫ fst E P)
          ((r : _ ⟶ E ⊗ P) ≫ snd E P) ≫ fst E P)) =
      (yonedaAddGrpObjToGrpObjEquiv E U).symm (.ofAdd ((r' : _ ⟶ E ⊗ P) ≫ fst E P)) *
        (yonedaAddGrpObjToGrpObjEquiv E U).symm (.ofAdd ((r : _ ⟶ E ⊗ P) ≫ fst E P))
    rw [lift_fst, ofAdd_add, map_mul]

/-- The morphism from the action groupoid of the sheaf of points of `E` on the point to the action
groupoid of `E` on a terminal object `P`: a section `e` goes to the arrow `(e, p)` at the unique
point `p` of `P`. It is inverse to `toPointHom J E P`. -/
def ofPointHom (hP : IsTerminal P) :
    Hom (point (J.yonedaAddGrpObjToGrp E)).actionGroupoid (actionGroupoid E P) where
  homX := { app U := ↾fun _ ↦ hP.from (unop U) }
  homR :=
    { app U := ↾fun r ↦ lift (yonedaAddGrpObjToGrpObjEquiv E U r.1).toAdd (hP.from (unop U))
      naturality _ _ φ := by
        ext r
        -- restriction of the arrow `(e, p)` of the action groupoid of `E` on `P` is precomposition
        -- with `φ.unop`
        simp only [TypeCat.Fun.toFun_apply, types_comp_apply, ConcreteCategory.hom_ofHom,
          TypeCat.Fun.coe_mk]
        rw [yonedaAddGrpObjToGrpObjEquiv_map (J := J), toAdd_ofAdd]
        exact (congrArg (lift _) (hP.hom_ext _ _)).trans (comp_lift φ.unop _ _).symm }
  s_homR U r := lift_snd (yonedaAddGrpObjToGrpObjEquiv E U r.1).toAdd (hP.from (unop U))
  t_homR _ _ := hP.hom_ext _ _
  homR_c U r r' _ := by
    -- both sides are determined by their first components, which are the sum of the two sections
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (hP.hom_ext _ _)
    rw [c_apply]
    simp only [ConcreteCategory.hom_ofHom, TypeCat.Fun.coe_mk, lift_fst, map_mul, toAdd_mul]

variable (P) in
/-- The morphism `toPointHom J E P` sends an arrow `(e, p)` to the section `e`. This lemma and the
next two are not `simp` lemmas, since `simp` rewrites the types of sections of representable
presheaves in their left-hand sides; use them with `rw`. -/
lemma yonedaAddGrpObjToGrpObjEquiv_toPointHom_homR_app {U : Cᵒᵖ} (r : unop U ⟶ E ⊗ P) :
    yonedaAddGrpObjToGrpObjEquiv E U ((toPointHom J E P).homR.app U r).1 =
      Multiplicative.ofAdd (r ≫ fst E P) :=
  (yonedaAddGrpObjToGrpObjEquiv E U).apply_symm_apply _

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
    simp only [TypeCat.Fun.toFun_apply, Hom.comp_homR, Hom.id_homR, NatTrans.comp_app,
      types_comp_apply, NatTrans.id_app, types_id_apply]
    rw [ofPointHom_homR_app, yonedaAddGrpObjToGrpObjEquiv_toPointHom_homR_app, toAdd_ofAdd]
    exact CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (hP.hom_ext _ _)

/-- `ofPointHom J E hP` is a right inverse of `toPointHom J E P`. -/
lemma ofPointHom_comp_toPointHom :
    (ofPointHom J E hP).comp (toPointHom J E P) =
      Hom.id (point (J.yonedaAddGrpObjToGrp E)).actionGroupoid := by
  refine Hom.ext (NatTrans.ext (funext fun U ↦ ?_)) (NatTrans.ext (funext fun U ↦ ?_))
  · ext x
    exact Subsingleton.elim _ _
  · ext r
    · simp only [TypeCat.Fun.toFun_apply, Hom.comp_homR, Hom.id_homR, NatTrans.comp_app,
        types_comp_apply, NatTrans.id_app, types_id_apply]
      apply (yonedaAddGrpObjToGrpObjEquiv (J := J) E U).injective
      rw [yonedaAddGrpObjToGrpObjEquiv_toPointHom_homR_app, ofPointHom_homR_app, lift_fst,
        ofAdd_toAdd]
    · exact Subsingleton.elim _ _

end TauCeti.CategoryTheory.AddModObj.actionGroupoid
