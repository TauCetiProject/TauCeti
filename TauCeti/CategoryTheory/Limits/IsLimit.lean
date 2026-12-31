/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.IsLimit

/-!
# Monic projections from a limit

`CategoryTheory.Limits.IsLimit.mono_π_app_of_exists_mono_map` gives a criterion for the
projection to `i` to be monic. For each `j`, it suffices to find a common source of `i` and
`j` whose map to `i` becomes monic under the diagram.

## References

* The Stacks Project, *Cohomology on Sites*, Lemma 21.23.6, Tag 0D6L, for the case of towers.
* Mathlib's `CategoryTheory.Limits.IsLimit.hom_ext` for joint detection by all projections.
-/

public section

namespace CategoryTheory.Limits

/-- Let `c` be a limit cone over `F`. If every `j` admits a span `i ← k → j` for which
`F` maps the leg to `i` to a monomorphism, the projection from the limit to `F.obj i` is monic. -/
theorem IsLimit.mono_π_app_of_exists_mono_map {J C : Type*} [Category* J] [Category* C]
    {F : J ⥤ C} {c : Cone F} (hc : IsLimit c) (i : J)
    (h : ∀ j, ∃ (k : J) (a : k ⟶ i) (_ : k ⟶ j), Mono (F.map a)) :
    Mono (c.π.app i) := by
  refine ⟨fun {Z} f g e ↦ hc.hom_ext fun j ↦ ?_⟩
  obtain ⟨k, a, b, ha⟩ := h j
  have he : f ≫ c.π.app k = g ≫ c.π.app k := by
    apply (cancel_mono (F.map a)).mp
    rw [Category.assoc, Category.assoc, c.w a]
    exact e
  rw [← c.w b, ← Category.assoc, he, Category.assoc]

end CategoryTheory.Limits
