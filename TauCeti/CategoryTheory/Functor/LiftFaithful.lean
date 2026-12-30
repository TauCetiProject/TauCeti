/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
import TauCeti.CategoryTheory.Linear.LinearFunctor

/-!
# Lifting a functor along a faithful functor

Let `W : C ⥤ D` be a faithful functor and `G : J ⥤ D` a functor. Suppose that an object `obj X` of
`C` with an isomorphism `W.obj (obj X) ≅ G.obj X` is given for each `X`, and that every morphism
`G.map f` comes from `C`, up to these isomorphisms. Then the objects `obj X` are the values of a
functor `CategoryTheory.Functor.liftOfFaithful : J ⥤ C`, whose composite with `W` is isomorphic to
`G` (`CategoryTheory.Functor.liftOfFaithfulCompIso`). It is additive, linear or faithful if `G` is
(for the first two, if `W` is too), and `CategoryTheory.Functor.full_liftOfFaithful_iff` says when
it is full.

If `W` is fully faithful and `W.obj (obj X)` is equal to `G.obj X`, the composite of the lift with
`W` is equal to `G` (`CategoryTheory.Functor.strictLift`, `CategoryTheory.Functor.strictLift_comp`).

A functor `F : J ⥤ C` is determined by its values on objects and the composite `F ⋙ W`
(`CategoryTheory.Functor.eq_of_obj_eq_of_comp_eq_comp_of_faithful`), and by the composite alone if
`W` is also injective on objects (`CategoryTheory.Functor.eq_of_comp_eq_comp_of_faithful`).

Mathlib's `Functor.Faithful.div` is the case in which `W.obj (obj X)` is equal to `G.obj X`, and
`Functor.essImage.liftFunctor` the one in which `W` is also full. For monoidal structures on a lift,
see `CategoryTheory.Functor.CoreMonoidal.ofFaithful`.
-/

public section

namespace CategoryTheory.Functor

/-- Two functors to `C` are equal when they agree on objects and their composites with a faithful
functor `W : C ⥤ D` are equal. -/
theorem eq_of_obj_eq_of_comp_eq_comp_of_faithful {J C D : Type*} [Category* J] [Category* C]
    [Category* D] {W : C ⥤ D} [W.Faithful] {F F' : J ⥤ C} (hobj : ∀ X, F.obj X = F'.obj X)
    (h : F ⋙ W = F' ⋙ W) : F = F' :=
  Functor.ext hobj fun _ _ f ↦ W.map_injective <| by
    simpa [eqToHom_map] using Functor.congr_hom h f

/-- Two functors to `C` are equal when their composites with a faithful functor `W : C ⥤ D` that is
injective on objects are equal. -/
theorem eq_of_comp_eq_comp_of_faithful {J C D : Type*} [Category* J] [Category* C] [Category* D]
    {W : C ⥤ D} [W.Faithful] (hW : Function.Injective W.obj) {F F' : J ⥤ C}
    (h : F ⋙ W = F' ⋙ W) : F = F' :=
  eq_of_obj_eq_of_comp_eq_comp_of_faithful (fun X ↦ hW (Functor.congr_obj h X)) h

variable {J C D : Type*} [Category* J] [Category* C] [Category* D] (G : J ⥤ D) (W : C ⥤ D)
  [W.Faithful] (obj : J → C) (i : ∀ X, W.obj (obj X) ≅ G.obj X)
  (h : ∀ ⦃X Y : J⦄ (f : X ⟶ Y), ∃ g : obj X ⟶ obj Y, W.map g = (i X).hom ≫ G.map f ≫ (i Y).inv)

/-- **The lift of a functor `G` along a faithful functor `W`**, with given values on objects, when
every morphism `G.map f` comes from `C`. The definition is exposed because the types of the
statements about its values on morphisms use that its value at `X` is `obj X`. -/
@[expose]
noncomputable def liftOfFaithful : J ⥤ C where
  obj := obj
  map f := (h f).choose
  map_id X := W.map_injective <| by
    rw [(h _).choose_spec]
    simp
  map_comp f g := W.map_injective <| by
    rw [(h _).choose_spec, W.map_comp, (h f).choose_spec, (h g).choose_spec]
    simp

@[simp]
theorem liftOfFaithful_obj (X : J) : (liftOfFaithful G W obj i h).obj X = obj X := (rfl)

/-- The image under `W` of a value of the lift. This determines the value, as `W` is faithful. -/
@[simp]
theorem map_liftOfFaithful_map {X Y : J} (f : X ⟶ Y) :
    W.map ((liftOfFaithful G W obj i h).map f) = (i X).hom ≫ G.map f ≫ (i Y).inv :=
  (h f).choose_spec

/-- The value of the lift on `f` is the morphism of `C` that lies over `G.map f`. -/
theorem liftOfFaithful_map_eq {X Y : J} {f : X ⟶ Y} {g : obj X ⟶ obj Y}
    (hg : W.map g = (i X).hom ≫ G.map f ≫ (i Y).inv) : (liftOfFaithful G W obj i h).map f = g :=
  W.map_injective ((map_liftOfFaithful_map G W obj i h f).trans hg.symm)

/-- The lift of `G` along `W`, followed by `W`, is isomorphic to `G`. -/
noncomputable def liftOfFaithfulCompIso : liftOfFaithful G W obj i h ⋙ W ≅ G :=
  NatIso.ofComponents i fun {_ Y} f => (Iso.eq_comp_inv (i Y)).mp <|
    (map_liftOfFaithful_map G W obj i h f).trans (Category.assoc _ _ _).symm

@[simp]
theorem liftOfFaithfulCompIso_hom_app (X : J) :
    (liftOfFaithfulCompIso G W obj i h).hom.app X = (i X).hom := (rfl)

@[simp]
theorem liftOfFaithfulCompIso_inv_app (X : J) :
    (liftOfFaithfulCompIso G W obj i h).inv.app X = (i X).inv := (rfl)

instance [G.Faithful] : (liftOfFaithful G W obj i h).Faithful :=
  Faithful.of_comp_iso (liftOfFaithfulCompIso G W obj i h)

/-- The lift is full if and only if the image under `W` of every morphism between its values comes
from `J`. -/
theorem full_liftOfFaithful_iff :
    (liftOfFaithful G W obj i h).Full ↔ ∀ ⦃X Y : J⦄ (g : obj X ⟶ obj Y),
      ∃ f : X ⟶ Y, G.map f = (i X).inv ≫ W.map g ≫ (i Y).hom := by
  refine ⟨fun _ X Y g => ?_, fun H => ⟨fun {X Y} g => ?_⟩⟩
  · obtain ⟨f, hf⟩ := (liftOfFaithful G W obj i h).map_surjective g
    have hg := (congrArg W.map hf.symm).trans (map_liftOfFaithful_map G W obj i h f)
    exact ⟨f, by simp [hg]⟩
  · obtain ⟨f, hf⟩ := H g
    exact ⟨f, liftOfFaithful_map_eq G W obj i h (by simp [hf])⟩

section StrictLift

variable [W.Full] (hobj : ∀ X, W.obj (obj X) = G.obj X)

/-- **The strict lift of a functor `G` along a fully faithful functor `W`**, with given values on
objects whose images under `W` are equal to those of `G`. The definition is exposed because the
types of the statements about its values on morphisms use that its value at `X` is `obj X`. -/
@[expose]
noncomputable def strictLift : J ⥤ C :=
  liftOfFaithful G W obj (fun X ↦ eqToIso (hobj X)) fun _ _ _ ↦ W.map_surjective _

@[simp]
theorem strictLift_obj (X : J) : (strictLift G W obj hobj).obj X = obj X := (rfl)

/-- The image under `W` of a value of the strict lift. This determines the value, as `W` is
faithful. It is also a simp rule before subterms, since `strictLift_obj` changes the type of its
left side. -/
@[simp, simp↓]
theorem map_strictLift_map {X Y : J} (f : X ⟶ Y) :
    W.map ((strictLift G W obj hobj).map f) =
      eqToHom (hobj X) ≫ G.map f ≫ eqToHom (hobj Y).symm :=
  map_liftOfFaithful_map G W obj _ _ f

/-- The strict lift of `G` along `W`, followed by `W`, is equal to `G`. -/
@[simp]
theorem strictLift_comp : strictLift G W obj hobj ⋙ W = G :=
  Functor.ext hobj fun _ _ f ↦ map_strictLift_map G W obj hobj f

end StrictLift

section Preadditive

variable [Preadditive J] [Preadditive C] [Preadditive D]

instance [G.Additive] [W.Additive] : (liftOfFaithful G W obj i h).Additive :=
  have := additive_of_iso (liftOfFaithfulCompIso G W obj i h).symm
  additive_of_comp_faithful _ W

instance (R : Type*) [Semiring R] [CategoryTheory.Linear R J] [CategoryTheory.Linear R C]
    [CategoryTheory.Linear R D] [G.Linear R] [W.Linear R] : (liftOfFaithful G W obj i h).Linear R :=
  have := linear_of_iso R (liftOfFaithfulCompIso G W obj i h).symm
  linear_of_comp_faithful R _ W

end Preadditive

end CategoryTheory.Functor
