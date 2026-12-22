/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomp
public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.HomGroupoid

/-!
# Band-preserving transformations on slice sites

A band-preserving transformation restricts to every slice of the site, and a modification between
two such restrictions restricts further along the arrows of the site. Restriction respects
identities and composites both of arrows and of modifications, so the modifications between the
slice restrictions of two band-preserving transformations form a presheaf.

## Main declarations

In the namespace `CategoryTheory.Pseudofunctor.BandedMorphism`:

* `over`: the restriction of a band-preserving transformation to a slice site.
* `restrictModification`: restriction of a modification on a slice along an arrow, with
  `restrictModification_id` and `restrictModification_comp` for the arrow, and
  `restrictModification_id_modification` and `restrictModification_comp_modification` for the
  modification.
* `modificationPresheaf`: the presheaf of modifications between the slice restrictions.

## References

* [Martin Olsson, *Stacks* (lecture notes)](https://stacky.net/files/written/Stacks/Stacks.pdf),
  Lemma 31.3 and Remark 31.5
-/

public section

universe w v u v' u'

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.BandedMorphism

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A : Sheaf J AddCommGrpCat.{w}} {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  {bF : F.AbelianBanding J A} {bG : G.AbelianBanding J A}

/-- A band-preserving transformation restricted to a slice site. Its components reduce to
those of the original transformation at the underlying site objects. -/
@[expose] def over (X : HomCategory bF bG) (U : C) :
    HomCategory (bF.over U) (bG.over U) :=
  ⟨(Over.forget U).op.toPseudofunctor.whiskerLeft X.obj, inferInstance⟩

variable {X Y Z : HomCategory bF bG}

/-- Restriction of a modification on a slice site along an arrow of the original site. -/
def restrictModification {U V : C} (f : V ⟶ U) (m : over X U ⟶ over Y U) :
    over X V ⟶ over Y V :=
  let n := (Pseudofunctor.precomp Cat.{v', u'} (Over.map f).op.toPseudofunctor).map₂ m.hom
  -- The two iterated restrictions have the same components and naturality cells as
  -- the direct restrictions, via Over.mapForget_eq.
  ObjectProperty.homMk ⟨{app a := n.as.app a, naturality g := n.as.naturality g}⟩

@[simp]
lemma restrictModification_app {U V : C} (f : V ⟶ U) (m : over X U ⟶ over Y U)
    (T : Over V) :
    (restrictModification f m).hom.as.app (.mk (op T)) =
      m.hom.as.app (.mk (op ((Over.map f).obj T))) :=
  (rfl)

@[simp]
lemma restrictModification_id {U : C} (m : over X U ⟶ over Y U) :
    restrictModification (𝟙 U) m = m := by
  refine BandedMorphism.hom_ext fun T ↦ ?_
  rw [restrictModification_app]
  obtain ⟨T, t, rfl⟩ := Over.mk_surjective T
  let app : (T ⟶ U) → ((X.obj.app (.mk (op T))).toFunctor ⟶
      (Y.obj.app (.mk (op T))).toFunctor) :=
    fun s ↦ (m.hom.as.app (.mk (op (Over.mk s)))).toNatTrans
  exact congrArg app (Category.comp_id t)

@[simp]
lemma restrictModification_comp {U V W : C} (f : V ⟶ U) (g : W ⟶ V)
    (m : over X U ⟶ over Y U) :
    restrictModification (g ≫ f) m = restrictModification g (restrictModification f m) := by
  refine BandedMorphism.hom_ext fun T ↦ ?_
  rw [restrictModification_app, restrictModification_app, restrictModification_app]
  obtain ⟨T, t, rfl⟩ := Over.mk_surjective T
  let app : (T ⟶ U) → ((X.obj.app (.mk (op T))).toFunctor ⟶
      (Y.obj.app (.mk (op T))).toFunctor) :=
    fun s ↦ (m.hom.as.app (.mk (op (Over.mk s)))).toNatTrans
  exact congrArg app (Category.assoc t g f).symm

/-- Restriction along an arrow preserves identity modifications. -/
@[simp]
lemma restrictModification_id_modification {U V : C} (f : V ⟶ U) :
    restrictModification f (𝟙 (over X U)) = 𝟙 (over X V) :=
  BandedMorphism.hom_ext fun _ ↦ rfl

/-- Restriction along an arrow preserves vertical composites of modifications. -/
@[simp]
lemma restrictModification_comp_modification {U V : C} (f : V ⟶ U) (m : over X U ⟶ over Y U)
    (n : over Y U ⟶ over Z U) :
    restrictModification f (m ≫ n) = restrictModification f m ≫ restrictModification f n :=
  BandedMorphism.hom_ext fun _ ↦ rfl

variable (X Y) in
/-- The presheaf on the site whose value over `U` is the type of modifications of the restrictions
of `X` and `Y` to the slice site over `U`. Its objects reduce to modification types. -/
@[expose] def modificationPresheaf : Cᵒᵖ ⥤ Type (max u v u' v') where
  obj U := over X U.unop ⟶ over Y U.unop
  map f := TypeCat.ofHom (restrictModification f.unop)
  map_id _ := ConcreteCategory.hom_ext _ _ fun m ↦ restrictModification_id m
  map_comp f g := ConcreteCategory.hom_ext _ _ fun m ↦ restrictModification_comp f.unop g.unop m

end CategoryTheory.Pseudofunctor.BandedMorphism
