/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Range

/-!
# Extending intertwiners from images

An intertwiner between the images of two endomorphisms extends to the ambient modules
when the source image inclusion and the target map onto its image both split.
The proof corrects an arbitrary extension by lifting its intertwining defect.
-/

public section

namespace LinearMap

variable {R V W : Type*} [Semiring R] [AddCommMonoid V] [Module R V] [AddCommGroup W] [Module R W]
  {f : Module.End R V} {g : Module.End R W}

/-- Given a retraction onto the image of `f` and a section of `g` onto its image, a linear
map between the images intertwining the restricted operators extends to a linear map
intertwining `f` and `g`. -/
theorem exists_intertwiner_extension
    (p : V →ₗ[R] f.range) (hp : p ∘ₗ f.range.subtype = LinearMap.id)
    (s : g.range →ₗ[R] W) (hs : g.rangeRestrict ∘ₗ s = LinearMap.id)
    (L : f.range →ₗ[R] g.range)
    (hcomm : L ∘ₗ f.rangeRestrict ∘ₗ f.range.subtype = g.rangeRestrict ∘ₗ g.range.subtype ∘ₗ L) :
    ∃ B : V →ₗ[R] W, B ∘ₗ f = g ∘ₗ B ∧ B ∘ₗ f.range.subtype = g.range.subtype ∘ₗ L := by
  let A := g.range.subtype ∘ₗ L ∘ₗ p
  have ha : A ∘ₗ f.range.subtype = g.range.subtype ∘ₗ L := by
    simp only [A, comp_assoc, hp, comp_id]
  -- Subtract the lifts in W, since the range need not carry an additive group instance.
  let B := (s ∘ₗ L ∘ₗ f.rangeRestrict) - (s ∘ₗ g.rangeRestrict ∘ₗ A) + A
  have hb : B ∘ₗ f.range.subtype = g.range.subtype ∘ₗ L := by
    simp only [B, add_comp, sub_comp, comp_assoc, ha, hcomm, sub_self, zero_add]
  have hgs : g ∘ₗ s = g.range.subtype := by
    calc
      g ∘ₗ s = (g.range.subtype ∘ₗ g.rangeRestrict) ∘ₗ s := by
        simp only [subtype_comp_rangeRestrict]
      _ = g.range.subtype := by simp only [comp_assoc, hs, comp_id]
  refine ⟨B, ?_, hb⟩
  calc
    B ∘ₗ f = (B ∘ₗ f.range.subtype) ∘ₗ f.rangeRestrict := by
      simp only [comp_assoc, subtype_comp_rangeRestrict]
    _ = (g.range.subtype ∘ₗ L) ∘ₗ f.rangeRestrict := by rw [hb]
    _ = g ∘ₗ B := by
      simp only [B, comp_add, comp_sub, ← comp_assoc, hgs, subtype_comp_rangeRestrict,
        sub_add_cancel]

end LinearMap
