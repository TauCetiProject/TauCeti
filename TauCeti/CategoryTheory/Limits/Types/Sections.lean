/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.CategoryTheory.Limits.Final.Type
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Sections of functors to types

The sections of a functor to types correspond to its elements over an initial object
(`CategoryTheory.Functor.sectionsEquivOfIsInitial`), so there is a section if there is such an
element (`CategoryTheory.Functor.nonempty_sections_of_isInitial`). For a presheaf of types on `C`
this applies to the initial object `op T` of `Cᵒᵖ` given by a terminal object `T` of `C`.

Restriction of sections along `G : J ⥤ I` is injective when each object of `I` receives a
morphism from some `G.obj j` (`CategoryTheory.Functor.sectionsPrecomp_injective`), in particular
when `G` is initial.

If `J` is preconnected and all maps of a functor `G : J ⥤ Type*` are injective, then a section of
`G` is determined by its value at any one object
(`CategoryTheory.Functor.eval_section_injective_of_isPreconnected`). Mathlib's
`CategoryTheory.Functor.eval_section_injective_of_eventually_injective` is the corresponding
statement over a cofiltered category.
-/

public section

namespace CategoryTheory.Functor

open Limits

section IsInitial

variable {C : Type*} [Category* C] (F : C ⥤ Type*) {X : C} (hX : IsInitial X)

/-- Taking the value at an initial object `X` identifies the sections of a functor to types with its
elements over `X`. This is Mathlib's bijection `Limits.Types.isLimitEquivSections` for the limit
cone `Limits.limitOfDiagramInitial`. -/
noncomputable def sectionsEquivOfIsInitial : F.sections ≃ F.obj X :=
  (Types.isLimitEquivSections (limitOfDiagramInitial hX F)).symm

@[simp]
lemma sectionsEquivOfIsInitial_apply (s : F.sections) :
    F.sectionsEquivOfIsInitial hX s = s.val X :=
  (rfl)

/-- The section with value `x` at the initial object `X` takes at `Y` the image of `x` along the
unique morphism `X ⟶ Y`. -/
@[simp]
lemma sectionsEquivOfIsInitial_symm_apply_val (x : F.obj X) (Y : C) :
    ((F.sectionsEquivOfIsInitial hX).symm x).val Y = F.map (hX.to Y) x :=
  (rfl)

include hX in
/-- A functor to types with an element over an initial object has a section. -/
lemma nonempty_sections_of_isInitial (x : F.obj X) : F.sections.Nonempty :=
  ⟨_, ((F.sectionsEquivOfIsInitial hX).symm x).property⟩

end IsInitial

/-- Over a preconnected category, a section of a functor to types with injective transition maps is
determined by its value at one object. -/
theorem eval_section_injective_of_isPreconnected {J : Type*} [Category* J] [IsPreconnected J]
    (G : J ⥤ Type*) (hG : ∀ ⦃i j : J⦄ (f : i ⟶ j), Function.Injective (G.map f)) (j : J) :
    Function.Injective fun s : G.sections ↦ s.val j := fun s t h ↦
  (Functor.sections_ext_iff).2 <| induct_on_objects {k | s.val k = t.val k} h fun {k l} f ↦ by
    simp only [Set.mem_ofPred_eq]
    rw [← Functor.sections_property s f, ← Functor.sections_property t f]
    exact (hG f).eq_iff.symm

/-- Restricting sections along a functor is injective if each object receives a morphism
from an object in its image. -/
theorem sectionsPrecomp_injective {I J : Type*} [Category* I] [Category* J] (G : J ⥤ I)
    (F : I ⥤ Type*) (hG : ∀ i, ∃ j, Nonempty (G.obj j ⟶ i)) :
    Function.Injective (G.sectionsPrecomp (P := F)) := by
  intro x y he
  apply Functor.sections_ext_iff.mpr
  intro i
  obtain ⟨j, ⟨f⟩⟩ := hG i
  have hj := congrFun (Subtype.ext_iff.mp he) j
  rw [sectionsPrecomp_coe, sectionsPrecomp_coe] at hj
  rw [← Functor.sections_property x f, ← Functor.sections_property y f, hj]

end CategoryTheory.Functor
