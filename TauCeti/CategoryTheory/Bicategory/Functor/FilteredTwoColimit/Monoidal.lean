/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit
public import TauCeti.CategoryTheory.Quotient.Monoidal
import TauCeti.CategoryTheory.Functor.Basic

/-!
# Monoidal quotients of the stages of a filtered 2-colimit

At a fixed stage, identify parallel maps that agree after some transition. This quotient
removes the failure of faithfulness of the transition functors before constructing a tensor
product on the colimit.

* For a monoidal stage whose outgoing transitions have monoidal kernel relations,
  `isMonoidal_homRel_ι` makes eventual equality a monoidal relation. In particular this
  applies to strong monoidal transitions between monoidal stages.
* For any transition, `quotientTransition` is the induced functor between the stage
  quotients. It is faithful without any monoidal assumptions. When the two stages and
  their kernel relations are monoidal, a strong monoidal transition induces a strong
  monoidal functor.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Lecture 7,
  Remark 7.4.7, for the filtered 2-colimit.
* `FilteredTwoColimit.ι_map_eq_ι_map_iff` for eventual equality and
  `CategoryTheory.Quotient.liftMonoidal` for descent through a monoidal relation.
-/

public section

universe v' u' v u

namespace TauCeti.CategoryTheory.FilteredTwoColimit

open _root_.CategoryTheory Bicategory Pseudofunctor MonoidalCategory

variable {J : Type u} [Category.{v} J] [IsFilteredOrEmpty J]
  {F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}} {i j : J}

/-- Eventual equality at a monoidal stage is stable under both whiskerings if each
outgoing transition has this property for equality of its images. -/
instance isMonoidal_homRel_ι (i : J) [MonoidalCategory (F.obj (.mk i))]
    [∀ ⦃k : J⦄ (a : i ⟶ k), (F.map a.toLoc).toFunctor.homRel.IsMonoidal] :
    (ι F i).homRel.IsMonoidal where
  whiskerLeft X _ _ f g h := by
    rw [Functor.homRel_iff, ι_map_eq_ι_map_iff] at h ⊢
    obtain ⟨k, a, ha⟩ := h
    have hr := ((F.map a.toLoc).toFunctor.homRel_iff f g).mpr ha
    exact ⟨k, a, (Functor.homRel_iff _ _ _).mp (HomRel.IsMonoidal.whiskerLeft X hr)⟩
  whiskerRight Z h := by
    rw [Functor.homRel_iff, ι_map_eq_ι_map_iff] at h ⊢
    obtain ⟨k, a, ha⟩ := h
    have hr := ((F.map a.toLoc).toFunctor.homRel_iff _ _).mpr ha
    exact ⟨k, a, (Functor.homRel_iff _ _ _).mp (HomRel.IsMonoidal.whiskerRight Z hr)⟩

variable (F) (a : i ⟶ j)

/-- Passing along any transition preserves and reflects equality in the stage quotients. -/
theorem quotient_map_transition_eq_iff {X Y : F.obj (.mk i)} (f g : X ⟶ Y) :
    (Quotient.functor (ι F j).homRel).map ((F.map a.toLoc).toFunctor.map f) =
      (Quotient.functor (ι F j).homRel).map ((F.map a.toLoc).toFunctor.map g) ↔
    (Quotient.functor (ι F i).homRel).map f = (Quotient.functor (ι F i).homRel).map g := by
  rw [Quotient.functor_map_eq_iff, Quotient.functor_map_eq_iff, Functor.homRel_iff,
    Functor.homRel_iff]
  simpa only [Functor.comp_map] using
    Functor.map_eq_map_iff_of_iso (ιCompIso (F := F) a) (f := f) (g := g)

/-- The functor induced by a transition after quotienting both stages by eventual equality.
The functor sends the class of a morphism to the class of its image. -/
-- Expose the object map for the dependent type of quotientTransition_map.
@[expose, implicit_reducible]
noncomputable def quotientTransition (a : i ⟶ j) :
    _root_.CategoryTheory.Quotient (ι F i).homRel ⥤
      _root_.CategoryTheory.Quotient (ι F j).homRel :=
  _root_.CategoryTheory.Quotient.lift (ι F i).homRel
    ((F.map a.toLoc).toFunctor ⋙ Quotient.functor (ι F j).homRel) fun _ _ f g h ↦ by
      rw [Functor.comp_map, Functor.comp_map, quotient_map_transition_eq_iff]
      exact _root_.CategoryTheory.Quotient.sound _ h

/-- The two ways of applying a transition and passing to the quotient agree. -/
theorem quotient_functor_comp_quotientTransition :
    Quotient.functor (ι F i).homRel ⋙ quotientTransition F a =
      (F.map a.toLoc).toFunctor ⋙ Quotient.functor (ι F j).homRel :=
  by rw [quotientTransition, Quotient.lift_spec]

/-- On objects the induced transition applies the original transition to a representative. -/
@[simp] theorem quotientTransition_obj (X : F.obj (.mk i)) :
    (quotientTransition F a).obj ((Quotient.functor (ι F i).homRel).obj X) =
      (Quotient.functor (ι F j).homRel).obj ((F.map a.toLoc).toFunctor.obj X) :=
  by rw [quotientTransition, Quotient.lift_obj_functor_obj, Functor.comp_obj]

/-- The induced transition sends the class of a morphism to the class of its image. -/
@[simp] theorem quotientTransition_map {X Y : F.obj (.mk i)} (f : X ⟶ Y) :
    (quotientTransition F a).map ((Quotient.functor (ι F i).homRel).map f) =
      (Quotient.functor (ι F j).homRel).map ((F.map a.toLoc).toFunctor.map f) :=
  by
    -- The endpoints of the mapped morphism depend on the object map of the lift.
    unfold quotientTransition
    rw [Quotient.lift_map_functor_map, Functor.comp_map]

/-- Each transition is faithful after both stages are quotiented by eventual equality. -/
instance faithful_quotientTransition : (quotientTransition F a).Faithful where
  map_injective := by
    rintro ⟨X⟩ ⟨Y⟩ f g h
    obtain ⟨f, rfl⟩ := (Quotient.functor (ι F i).homRel).map_surjective (X := X) (Y := Y) f
    obtain ⟨g, rfl⟩ := (Quotient.functor (ι F i).homRel).map_surjective (X := X) (Y := Y) g
    rw [quotientTransition_map, quotientTransition_map] at h
    exact (quotient_map_transition_eq_iff F a f g).mp h

/-- A strong monoidal transition between monoidal stages with monoidal kernel relations
descends to a strong monoidal functor between their quotients. -/
noncomputable instance quotientTransitionMonoidal
    [MonoidalCategory (F.obj (.mk i))] [MonoidalCategory (F.obj (.mk j))]
    [(ι F i).homRel.IsMonoidal] [(ι F j).homRel.IsMonoidal]
    [(F.map a.toLoc).toFunctor.Monoidal] : (quotientTransition F a).Monoidal := by
  unfold quotientTransition
  infer_instance

end TauCeti.CategoryTheory.FilteredTwoColimit
