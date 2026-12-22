/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomp
public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.HomGroupoid
public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.Restriction

/-!
# Band-preserving transformations on slice sites

A band-preserving transformation restricts to every slice of the site, and a modification between
two such restrictions restricts further along the arrows of the site. Restriction respects
identities and composites both of arrows and of modifications, so the modifications between the
slice restrictions of two band-preserving transformations form a presheaf.

## Main declarations

In the namespace `CategoryTheory.Pseudofunctor.BandedMorphism`:

* `over`: the restriction of a band-preserving transformation to a slice site.
* `overComponent`: the component of a modification on the slice over `U` at an arrow `T ⟶ U`, with
  `overComponent_id`, `overComponent_comp`, `overComponent_restrictModification` and
  `restrictionIso_hom_overComponent`.
* `restrictModification`: restriction of a modification on a slice along an arrow, with
  `restrictModification_id` and `restrictModification_comp` for the arrow, and
  `restrictModification_id_modification` and `restrictModification_comp_modification` for the
  modification.
* `modificationPresheaf`: the presheaf of modifications between the slice restrictions, with
  restriction maps `modificationPresheaf_map`.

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

/-- The component of a modification on the slice over `U` at an arrow `s : T ⟶ U`, as a natural
transformation between the components of the original transformations at `T`. -/
def overComponent {U T : C} (m : over X U ⟶ over Y U) (s : T ⟶ U) :
    (X.obj.app (.mk (op T))).toFunctor ⟶ (Y.obj.app (.mk (op T))).toFunctor :=
  (m.hom.as.app (.mk (op (Over.mk s)))).toNatTrans

/-- The components of a modification on a slice are its values `overComponent`. -/
lemma overComponent_def {U T : C} (m : over X U ⟶ over Y U) (s : T ⟶ U) :
    overComponent m s = (m.hom.as.app (.mk (op (Over.mk s)))).toNatTrans :=
  (rfl)

/-- Modifications on a slice are determined by their components at the arrows to its base. -/
lemma over_hom_ext {U : C} {m n : over X U ⟶ over Y U}
    (h : ∀ ⦃T : C⦄ (s : T ⟶ U), overComponent m s = overComponent n s) : m = n :=
  BandedMorphism.hom_ext fun T ↦ h T.hom

/-- The components of the identity modification on a slice are identities. -/
@[simp]
lemma overComponent_id {U T : C} (s : T ⟶ U) : overComponent (𝟙 (over X U)) s = 𝟙 _ :=
  (rfl)

/-- The components of a vertical composite of modifications on a slice are the composites of the
components. -/
@[simp]
lemma overComponent_comp {U T : C} (m : over X U ⟶ over Y U) (n : over Y U ⟶ over Z U)
    (s : T ⟶ U) : overComponent (m ≫ n) s = overComponent m s ≫ overComponent n s :=
  (rfl)

/-- The components of a modification on a slice at `s` and at `g ≫ s` correspond under the
restriction comparisons along `g`. -/
@[reassoc]
lemma restrictionIso_hom_overComponent {U T W : C} (m : over X U ⟶ over Y U) (s : T ⟶ U)
    (g : W ⟶ T) (z : F.obj (.mk (op T))) :
    (G.map g.op.toLoc).toFunctor.map ((overComponent m s).app z) ≫
        (restrictionIso g Y.obj z).hom =
      (restrictionIso g X.obj z).hom ≫
        (overComponent m (g ≫ s)).app ((F.map g.op.toLoc).toFunctor.obj z) := by
  let r : Over.mk (g ≫ s) ⟶ Over.mk s := Over.homMk g
  -- Regard `z` as an object of the restricted pseudofunctor, so that the comparisons rewrite.
  let z' : (F.over U).obj (.mk (op (Over.mk s))) := z
  have h := restrictionIso_hom_modification r m.hom z'
  rw [restrictionIso_hom r, restrictionIso_hom r] at h
  rw [restrictionIso_hom, restrictionIso_hom]
  exact h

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

/-- The component at `s` of the restriction along `f` is the component at `s ≫ f`. -/
@[simp]
lemma overComponent_restrictModification {U V T : C} (f : V ⟶ U) (m : over X U ⟶ over Y U)
    (s : T ⟶ V) : overComponent (restrictModification f m) s = overComponent m (s ≫ f) :=
  (rfl)

@[simp]
lemma restrictModification_id {U : C} (m : over X U ⟶ over Y U) :
    restrictModification (𝟙 U) m = m :=
  over_hom_ext fun T s ↦ by rw [overComponent_restrictModification, Category.comp_id]

@[simp]
lemma restrictModification_comp {U V W : C} (f : V ⟶ U) (g : W ⟶ V)
    (m : over X U ⟶ over Y U) :
    restrictModification (g ≫ f) m = restrictModification g (restrictModification f m) :=
  over_hom_ext fun T s ↦ by simp only [overComponent_restrictModification, Category.assoc]

/-- Restriction along an arrow preserves identity modifications. -/
@[simp]
lemma restrictModification_id_modification {U V : C} (f : V ⟶ U) :
    restrictModification f (𝟙 (over X U)) = 𝟙 (over X V) :=
  over_hom_ext fun T s ↦ by simp only [overComponent_restrictModification, overComponent_id]

/-- Restriction along an arrow preserves vertical composites of modifications. -/
@[simp]
lemma restrictModification_comp_modification {U V : C} (f : V ⟶ U) (m : over X U ⟶ over Y U)
    (n : over Y U ⟶ over Z U) :
    restrictModification f (m ≫ n) = restrictModification f m ≫ restrictModification f n :=
  over_hom_ext fun T s ↦ by simp only [overComponent_restrictModification, overComponent_comp]

variable (X Y) in
/-- The presheaf on the site whose value over `U` is the type of modifications of the restrictions
of `X` and `Y` to the slice site over `U`. Its objects reduce to modification types. -/
@[expose] def modificationPresheaf : Cᵒᵖ ⥤ Type (max u v u' v') where
  obj U := over X U.unop ⟶ over Y U.unop
  map f := TypeCat.ofHom (restrictModification f.unop)
  map_id _ := ConcreteCategory.hom_ext _ _ fun m ↦ restrictModification_id m
  map_comp f g := ConcreteCategory.hom_ext _ _ fun m ↦ restrictModification_comp f.unop g.unop m

/-- The restriction maps of the presheaf of modifications are `restrictModification`. -/
@[simp]
lemma modificationPresheaf_map {U V : Cᵒᵖ} (f : U ⟶ V) (m : over X U.unop ⟶ over Y U.unop) :
    (modificationPresheaf X Y).map f m = restrictModification f.unop m :=
  (rfl)

end CategoryTheory.Pseudofunctor.BandedMorphism
