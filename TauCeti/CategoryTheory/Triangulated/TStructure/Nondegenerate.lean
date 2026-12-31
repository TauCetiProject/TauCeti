/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.TStructure.Basic

/-!
# Nondegenerate t-structures

A t-structure `t` on a pretriangulated category `C` is *nondegenerate* when the only objects lying
in every aisle `t.le n`, or in every coaisle `t.ge n`, are the zero objects ([BBD][bbd-1982],
1.3.7). For such a t-structure the heart-valued cohomology functors detect the aisles, the zero
objects and the isomorphisms; this is proved in
`TauCeti.CategoryTheory.Triangulated.TStructure.Homology.Nondegenerate`.

A t-structure for which every object is bounded is nondegenerate. The canonical t-structure on the
derived category of an abelian category is nondegenerate as well
(`DerivedCategory.isNondegenerate_t`), although it is not bounded in general.

## Main definitions

* `CategoryTheory.Triangulated.TStructure.IsNondegenerate`: nondegeneracy of a t-structure.

## Main results

* `CategoryTheory.Triangulated.TStructure.isNondegenerate_of_bounded`: a bounded t-structure is
  nondegenerate.

## References

* [Beilinson, Bernstein, Deligne, Gabber, *Faisceaux pervers*][bbd-1982], 1.3.7.
-/

public section

namespace CategoryTheory.Triangulated.TStructure

open Limits Pretriangulated

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

/-- A t-structure `t` is nondegenerate if an object lying in every aisle `t.le n` is zero, and an
object lying in every coaisle `t.ge n` is zero ([BBD][bbd-1982], 1.3.7). -/
class IsNondegenerate : Prop where
  /-- An object which is `≤ n` for every `n` is zero. -/
  isZero_of_forall_isLE (X : C) (h : ∀ n : ℤ, t.IsLE X n) : IsZero X
  /-- An object which is `≥ n` for every `n` is zero. -/
  isZero_of_forall_isGE (X : C) (h : ∀ n : ℤ, t.IsGE X n) : IsZero X

/-- A t-structure for which every object is bounded is nondegenerate. -/
lemma isNondegenerate_of_bounded (ht : ∀ X, t.bounded X) : t.IsNondegenerate where
  isZero_of_forall_isLE X _ := by
    obtain ⟨n, _⟩ := (ht X).1
    exact t.isZero X (n - 1) n
  isZero_of_forall_isGE X _ := by
    obtain ⟨n, _⟩ := (ht X).2
    exact t.isZero X n (n + 1)

end CategoryTheory.Triangulated.TStructure
