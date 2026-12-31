/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Generation of a pushout of rings

A pushout in the category `RingCat` of rings that need not be commutative is generated as a ring by
the images of its two components (`CategoryTheory.IsPushout.closure_range_union_range_eq_top`).
-/

public section

universe u

namespace CategoryTheory.IsPushout

open RingCat

/-- A pushout of possibly noncommutative rings is generated, as a ring, by the images of its two
components. The commutative version is
`CommRingCat.closure_range_union_range_eq_top_of_isPushout`. -/
theorem closure_range_union_range_eq_top {C A B R : RingCat.{u}} {f : C ⟶ A}
    {g : C ⟶ B} {i : A ⟶ R} {j : B ⟶ R} (h : IsPushout f g i j) :
    Subring.closure (Set.range i ∪ Set.range j) = ⊤ := by
  let S := Subring.closure (Set.range i ∪ Set.range j)
  let i' : A ⟶ of S :=
    ofHom (i.hom.codRestrict S fun a ↦ Subring.subset_closure (.inl ⟨a, rfl⟩))
  let j' : B ⟶ of S :=
    ofHom (j.hom.codRestrict S fun b ↦ Subring.subset_closure (.inr ⟨b, rfl⟩))
  have w : f ≫ i' = g ≫ j' := by
    refine RingCat.hom_ext (RingHom.ext fun c ↦ Subtype.ext ?_)
    simpa [i', j'] using congr(($h.w).hom c)
  -- The map `R ⟶ S` induced by the universal property is a section of the inclusion of `S`.
  have hs : h.desc i' j' w ≫ ofHom S.subtype = 𝟙 R := by
    refine h.hom_ext ?_ ?_
    · rw [h.inl_desc_assoc, Category.comp_id]
      exact RingCat.hom_ext (RingHom.ext fun a ↦ by simp [i'])
    · rw [h.inr_desc_assoc, Category.comp_id]
      exact RingCat.hom_ext (RingHom.ext fun b ↦ by simp [j'])
  refine eq_top_iff.mpr fun r _ ↦ ?_
  have hr : ((h.desc i' j' w r : S) : R) = r := by simpa using congr(($hs).hom r)
  exact hr ▸ (h.desc i' j' w r).property

end CategoryTheory.IsPushout
