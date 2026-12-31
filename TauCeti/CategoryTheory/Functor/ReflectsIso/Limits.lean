/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits

/-!
# Preservation of limits detected by a jointly conservative family

Let `Fᵢ : D ⥤ Eᵢ` be functors which jointly reflect isomorphisms. A functor `A : C ⥤ D` preserves
the limit of a diagram `K` in `C` if every composite `A ⋙ Fᵢ` does, provided that `K ⋙ A` has a
limit and that every `Fᵢ` preserves it. The same holds for colimits.

For a single functor that reflects the limit of `K ⋙ A`, this is Mathlib's
`CategoryTheory.Limits.preservesLimit_of_reflects_of_preserves`.

## Main results

* `CategoryTheory.JointlyReflectIsomorphisms.preservesLimit_of_comp` and
  `CategoryTheory.JointlyReflectIsomorphisms.preservesColimit_of_comp`: a functor preserves a limit
  or colimit if its composites with a jointly conservative family do.

## References

The proofs use Joël Riou's `JointlyReflectIsomorphisms.jointlyReflectsLimit` and
`JointlyReflectIsomorphisms.jointlyReflectsColimit` in Mathlib.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.JointlyReflectIsomorphisms

variable {C D I J : Type*} {E : I → Type*} [Category* C] [Category* D] [Category* J]
  [∀ i, Category* (E i)] {F : ∀ i, D ⥤ E i}

/-- Let the functors `F i` jointly reflect isomorphisms and preserve the limit of `K ⋙ A`, which is
assumed to exist. If every composite `A ⋙ F i` preserves the limit of `K`, so does `A`. -/
lemma preservesLimit_of_comp (hF : JointlyReflectIsomorphisms F) (K : J ⥤ C) (A : C ⥤ D)
    [HasLimit (K ⋙ A)] [∀ i, PreservesLimit (K ⋙ A) (F i)] [∀ i, PreservesLimit K (A ⋙ F i)] :
    PreservesLimit K A where
  preserves hc := ⟨hF.jointlyReflectsLimit fun i ↦
    (isLimitOfPreserves (A ⋙ F i) hc).ofIsoLimit (Functor.mapConeMapCone _).symm⟩

/-- Let the functors `F i` jointly reflect isomorphisms and preserve the colimit of `K ⋙ A`, which
is assumed to exist. If every composite `A ⋙ F i` preserves the colimit of `K`, so does `A`. -/
lemma preservesColimit_of_comp (hF : JointlyReflectIsomorphisms F) (K : J ⥤ C) (A : C ⥤ D)
    [HasColimit (K ⋙ A)] [∀ i, PreservesColimit (K ⋙ A) (F i)]
    [∀ i, PreservesColimit K (A ⋙ F i)] : PreservesColimit K A where
  preserves hc := ⟨hF.jointlyReflectsColimit fun i ↦
    (isColimitOfPreserves (A ⋙ F i) hc).ofIsoColimit (Functor.mapCoconeMapCocone _).symm⟩

end CategoryTheory.JointlyReflectIsomorphisms
