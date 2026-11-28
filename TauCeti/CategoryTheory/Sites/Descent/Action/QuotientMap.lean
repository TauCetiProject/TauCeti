/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Action.Quotient
import TauCeti.CategoryTheory.Sites.Descent.Stackification.Map

/-!
# Morphisms of action quotients

A map of actions given by a monoid homomorphism and a compatible map of the acted-on objects
induces a morphism of their quotient stacks. This gives, in particular, the change of structure
group for the quotients of terminal objects.

## References

* [Stacks Project, Definition 78.20.1](https://stacks.math.columbia.edu/tag/044Q)
* [Stacks Project, Lemma 78.23.2](https://stacks.math.columbia.edu/tag/044U)
-/

public noncomputable section

open CategoryTheory Limits Opposite Bicategory MonoidalCategory
open scoped MonObj Pseudofunctor.StrongTrans
open TauCeti.Stack TauCeti.Stack.Stackification

namespace CategoryTheory.ModObj

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {H G X Y : C} [MonObj H] [MonObj G] [ModObj H X] [ModObj G Y]
  (τ : H ⟶ G) [IsMonHom τ] (f : X ⟶ Y)
  (hf : ∀ {T : C} (a : T ⟶ H) (x : T ⟶ X), (a • x) ≫ f = (a ≫ τ) • (x ≫ f))

/-- The map of the presheaves of action categories induced by the compatible maps of labels and
points. -/
def actionCategoryNatTrans : actionCategoryFunctor H X ⟶ actionCategoryFunctor G Y where
  app T := (ActionCategory.map
    { toFun := (· ≫ τ)
      map_one' := MonObj.one_comp τ
      map_mul' := fun a b ↦ MonObj.mul_comp a b τ }
    { toFun := (· ≫ f)
      map_smul' := hf }).toCatHom
  naturality {T U} r := by
    apply Cat.Hom.ext
    refine Functor.ext (fun x ↦ ActionCategory.back_injective ?_) ?_
    · simp only [Cat.Hom.comp_toFunctor, Functor.comp_obj, Functor.toCatHom_toFunctor,
        ActionCategory.back_map_obj]
      exact Category.assoc _ _ _
    · intro a b k
      apply Functor.Elements.hom_ext
      simp [Category.assoc]

/-- Promote a natural transformation between functors into a strict bicategory. -/
private def promoteNatTrans {D B : Type*} [Category D] [Bicategory B] [Strict B]
    {F K : D ⥤ B} (e : F ⟶ K) : F.toPseudofunctor' ⟶ K.toPseudofunctor' where
  app T := e.app T.as
  naturality r := eqToIso (e.naturality r.as)
  naturality_naturality {a b r s} m := by
    obtain rfl := LocallyDiscrete.eq_of_hom m
    rw [Subsingleton.elim m (𝟙 _), PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    obtain ⟨r⟩ := r
    erw [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp,
      Category.comp_id]
  naturality_id T := by
    simp only [Functor.toPseudofunctor', pseudofunctorOfIsLocallyDiscrete,
      Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
      Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom]
    repeat erw [CategoryTheory.eqToHom_trans]
  naturality_comp r s := by
    simp only [Functor.toPseudofunctor', pseudofunctorOfIsLocallyDiscrete,
      Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Bicategory.eqToHom_whiskerRight,
      Bicategory.whiskerLeft_eqToHom]
    repeat erw [CategoryTheory.eqToHom_trans]

/-- An equivariant map gives a strong transformation of action prestacks. -/
def actionCategoryMap : actionCategory H X ⟶ actionCategory G Y :=
  promoteNatTrans (actionCategoryNatTrans τ f hf)

/-- Over each test object, the map of action categories sends the point `x` to `x ≫ f`. -/
@[simp]
theorem actionCategoryMap_app_obj {T : C} (x : T ⟶ X) :
    ((actionCategoryMap τ f hf).app (.mk (op T))).toFunctor.obj
      (ActionCategory.objEquiv (T ⟶ H) (T ⟶ X) x) =
        ActionCategory.objEquiv (T ⟶ G) (T ⟶ Y) (x ≫ f) := by
  unfold actionCategoryMap promoteNatTrans actionCategoryNatTrans
  exact ActionCategory.map_obj _ _ _

/-- Over each test object, the map of action categories postcomposes arrow labels with `τ`. -/
@[simp]
theorem actionCategoryMap_app_map_hom {T : C}
    {x y : (actionCategory H X).obj (.mk (op T))} (a : x ⟶ y) :
    ((((actionCategoryMap τ f hf).app (.mk (op T))).toFunctor.map a).hom : T ⟶ G) =
      @CategoryStruct.comp C _ T H G a.hom τ := by
  unfold actionCategoryMap promoteNatTrans actionCategoryNatTrans
  exact ActionCategory.map_map_hom _ _ _

namespace actionQuotient

variable [HasPullbacks C] (J : GrothendieckTopology C)
  [(actionCategory H X).IsPrestack J] [(actionCategory G Y).IsPrestack J]

/-- The map of action quotients induced by a map of the monoid objects and an equivariant map of
the acted-on objects. -/
def map : actionQuotient H X J ⟶ actionQuotient G Y J :=
  stackificationMap.{v} J (actionCategoryMap τ f hf)

/-- Comparison between mapping the embedded action category into the target quotient and first
mapping the action category and then embedding it. -/
def mapCompToObjIso (T : C) :
    Obj.toObjFunctor.{v} J (actionCategory H X) T ⋙ ((map τ f hf J).app (.mk (op T))).toFunctor ≅
      ((actionCategoryMap τ f hf).app (.mk (op T))).toFunctor ⋙
        Obj.toObjFunctor.{v} J (actionCategory G Y) T :=
  Obj.toObjFunctorCompMapFunctorIso.{v} J (actionCategoryMap τ f hf) T

end actionQuotient

end CategoryTheory.ModObj
