/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.Grade
public import Mathlib.RingTheory.Length
import TauCeti.Order.Grade.Height

/-!
# Gradings of the lattice of submodules

A grading of the lattice of submodules of `M` by the natural numbers bounds the lengths of its
chains by the grade of `⊤`, so it exists only if `M` has finite length. If minimal elements have
grade `0`, then the grade of a submodule is its length. For a vector space, this is the dimension.

The statements are about an arbitrary grading, given by an instance argument.

## Main results

* `IsFiniteLength.of_gradeOrder_submodule`: a module whose lattice of submodules is graded by `ℕ`
  has finite length. In particular it is finitely generated,
  `Module.Finite.of_gradeOrder_submodule`.
* `Submodule.grade_eq_length`: the grade of a submodule is its length.
* `Submodule.grade_eq_finrank`: the grade of a subspace is its dimension.
-/

public section

/-- A module whose lattice of submodules is graded by `ℕ` has finite length. -/
theorem IsFiniteLength.of_gradeOrder_submodule (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]
    [GradeOrder ℕ (Submodule R M)] : IsFiniteLength R M := by
  rw [← Module.length_ne_top_iff, Module.length_eq_height]
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (TauCeti.height_le_grade _)

/-- A module whose lattice of submodules is graded by `ℕ` is finitely generated. -/
theorem Module.Finite.of_gradeOrder_submodule (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]
    [GradeOrder ℕ (Submodule R M)] : Module.Finite R M :=
  have := (isFiniteLength_iff_isNoetherian_isArtinian.1 (.of_gradeOrder_submodule R M)).1
  inferInstance

/-- The grade of a submodule is its length, for every grading of the lattice of submodules by `ℕ`
in which minimal elements have grade `0`. -/
theorem Submodule.grade_eq_length {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [GradeMinOrder ℕ (Submodule R M)] (N : Submodule R M) :
    (grade ℕ N : ℕ∞) = Module.length R N := by
  rw [TauCeti.grade_eq_height, Module.length_submodule]

/-- The grade of a subspace is its dimension, for every grading of the lattice of subspaces by `ℕ`
in which minimal elements have grade `0`. -/
@[simp]
theorem Submodule.grade_eq_finrank {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [GradeMinOrder ℕ (Submodule K V)] (W : Submodule K V) : grade ℕ W = Module.finrank K W := by
  have := Module.Finite.of_gradeOrder_submodule K V
  exact_mod_cast W.grade_eq_length.trans (Module.length_eq_finrank K W)
