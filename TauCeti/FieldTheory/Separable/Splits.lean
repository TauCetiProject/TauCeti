/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable

/-!
# Split polynomials: separable is squarefree

A separable polynomial is always squarefree (`Polynomial.Separable.squarefree`), and over a perfect
field the converse holds (`PerfectField.separable_iff_squarefree`). Over an arbitrary field the
converse holds for split polynomials: a squarefree polynomial has no repeated root, and a split
polynomial without repeated roots is separable. This is the form needed to diagonalize a semisimple
endomorphism whose minimal polynomial splits, without assuming the field perfect.

## Main results

* `Polynomial.Splits.separable_iff_squarefree`: a split polynomial is separable if and only if it
  is squarefree.
-/

public section

namespace Polynomial

/-- A split polynomial over a field is separable if and only if it is squarefree. -/
theorem Splits.separable_iff_squarefree {K : Type*} [Field K] {f : K[X]} (hf : f.Splits) :
    f.Separable ↔ Squarefree f := by
  classical
  refine ⟨Separable.squarefree, fun hsq ↦ ?_⟩
  rw [← nodup_roots_iff_of_splits hsq.ne_zero hf, Multiset.nodup_iff_count_le_one]
  intro a
  rw [count_roots]
  by_contra! h
  -- a root of multiplicity at least two gives the square factor `(X - a) ^ 2`
  exact not_isUnit_X_sub_C a <| hsq _ <| by
    rw [← pow_two]
    exact (le_rootMultiplicity_iff hsq.ne_zero).mp h

end Polynomial
