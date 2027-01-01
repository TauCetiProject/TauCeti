/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.Basic
public import Mathlib.CategoryTheory.Subobject.Limits

/-!
# The image filtration of a cocone

Let `G : I ⥤ C` be a diagram and `s` a cocone on it. The images of the legs `G.obj i ⟶ s.pt` are
subobjects of `s.pt` which grow along the morphisms of `I`, so they filter `s.pt`
(`CategoryTheory.FilteredObject.ofCocone`). For instance, if `Φ` is a filtration of an object `P`
and `H` is a functor, the image under `H` of the cocone of inclusions `Φ_i ⟶ P` filters `H(P)` by
the images of the maps `H(Φ_i) ⟶ H(P)`, which need not be monomorphisms.

Filtered objects are determined by their steps as subobjects: an isomorphism of underlying objects
which carries steps to steps is an isomorphism of filtered objects
(`CategoryTheory.FilteredObject.isoOfStep`).

## Main definitions

* `CategoryTheory.FilteredObject.isoOfStep`: the isomorphism of filtered objects given by an
  isomorphism of underlying objects carrying steps to steps.
* `CategoryTheory.FilteredObject.ofCocone`: the filtration of the point of a cocone by the images
  of its legs.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.FilteredObject

variable {C I : Type*} [Category* C] [Category* I]

section Iso

variable {F G : FilteredObject C I} (e : F.X ≅ G.X)
  (h : ∀ i, (Subobject.map e.hom).obj (F.step i) = G.step i)

/-- An isomorphism of underlying objects which carries the steps of a filtration to the steps of
another one is an isomorphism of filtered objects. -/
noncomputable def isoOfStep : F ≅ G :=
  have h' (i : I) : Subobject.mk (F.stepι i ≫ e.hom) = Subobject.mk (G.stepι i) := by
    rw [← Subobject.map_mk, mk_stepι, mk_stepι, h]
  isoMk e (fun i ↦ Subobject.isoOfMkEqMk _ _ (h' i)) fun i ↦ by
    simp

@[simp]
lemma isoOfStep_hom_hom : (isoOfStep e h).hom.hom = e.hom := by
  simp [isoOfStep]

@[simp]
lemma isoOfStep_inv_hom : (isoOfStep e h).inv.hom = e.inv := by
  simp [isoOfStep]

end Iso

section Image

variable [HasImages C] {G : I ⥤ C} (s : Cocone G)

/-- The point of a cocone, filtered by the images of its legs. -/
@[expose, implicit_reducible, simps X]
noncomputable def ofCocone : FilteredObject C I where
  X := s.pt
  filtration.toMonoOver :=
    { obj i := MonoOver.mk (image.ι (s.ι.app i))
      map {i j} f := MonoOver.homMk
        (image.lift { I := image (s.ι.app j)
                      m := image.ι _
                      e := G.map f ≫ factorThruImage _ }) (image.lift_fac _) }

/-- The steps of the filtration of the point of a cocone are the images of its legs. -/
@[simp]
lemma ofCocone_step (i : I) :
    (ofCocone s).step i = imageSubobject (s.ι.app i) :=
  ((ofCocone s).mk_stepι i).symm.trans
    (Subobject.mk_eq_mk_of_comm _ _ (Iso.refl _)
      ((Category.id_comp _).trans ((ofCocone s).filtration_ι_app i)))

end Image

end CategoryTheory.FilteredObject
