/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.CategoryTheory.Types.Basic

/-!
# Sections of a functor over a preconnected category

A section of a functor `G : J ⥤ Type*` is a compatible family of elements `s j ∈ G.obj j`. If `J`
is preconnected and all maps `G.map f` are injective, then such a family is determined by its
value at any one object.

Mathlib's `CategoryTheory.Functor.eval_section_injective_of_eventually_injective` is the
corresponding statement over a cofiltered category.

## Main results

* `CategoryTheory.Functor.eval_section_injective_of_isPreconnected`: evaluation of sections at an
  object is injective.
-/

public section

universe w v u

namespace CategoryTheory.Functor

/-- Over a preconnected category, a section of a functor to types with injective transition maps is
determined by its value at one object. -/
theorem eval_section_injective_of_isPreconnected {J : Type u} [Category.{v} J] [IsPreconnected J]
    (G : J ⥤ Type w) (hG : ∀ ⦃i j : J⦄ (f : i ⟶ j), Function.Injective (G.map f)) (j : J) :
    Function.Injective fun s : G.sections ↦ s.val j := fun s t h ↦
  (Functor.sections_ext_iff).2 <| induct_on_objects {k | s.val k = t.val k} h fun {k l} f ↦ by
    simp only [Set.mem_ofPred_eq]
    rw [← Functor.sections_property s f, ← Functor.sections_property t f]
    exact (hG f).eq_iff.symm

end CategoryTheory.Functor
