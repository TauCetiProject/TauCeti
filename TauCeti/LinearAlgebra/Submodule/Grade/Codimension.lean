/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.Grade
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.RingTheory.Length
import TauCeti.Order.Grade.Height

/-!
# Gradings of the lattice of subspaces compute codimensions

Let `V` be a vector space over a division ring. In any grading of `Submodule K V` by `ℕ`, the
difference between the grade of `⊤` and the grade of a subspace `W` is the codimension of `W`. The
grading need not be the one by dimension: `⊥` may have any grade.

## Main results

* `Submodule.grade_top_sub_grade_eq_finrank_sub_finrank`: `grade ℕ ⊤ - grade ℕ W` is
  `dim V - dim W`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Cambridge University Press,
  2012, §3.1, for the rank function of a graded poset.
-/

public section

open Module

namespace Submodule

/-- In any grading by `ℕ` of the lattice of subspaces of `V`, the difference between the grade of
`⊤` and the grade of `W` is the codimension of `W`. No finiteness hypothesis on `V` is needed,
because a vector space whose subspaces are graded by `ℕ` is finite-dimensional. -/
theorem grade_top_sub_grade_eq_finrank_sub_finrank {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [GradeOrder ℕ (Submodule K V)] (W : Submodule K V) :
    grade ℕ (⊤ : Submodule K V) - grade ℕ W = finrank K V - finrank K W := by
  -- the length of `V` is the coheight of `⊥`, which is a difference of grades
  have hV : IsFiniteLength K V := by
    rw [← length_ne_top_iff, length_eq_coheight, ← TauCeti.grade_top_sub_grade_eq_coheight]
    exact ENat.natCast_ne_top _
  have : IsNoetherian K V := (isFiniteLength_iff_isNoetherian_isArtinian.1 hV).1
  rw [← W.finrank_quotient, ← Nat.cast_inj (R := ℕ∞), TauCeti.grade_top_sub_grade_eq_coheight,
    ← length_quotient, length_eq_finrank]

end Submodule
