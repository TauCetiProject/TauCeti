/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Invertible matrices with columns or rows in a spanning set

Over any semiring `R`, the rows of an invertible matrix `U : GL n R` span `n → R`
(`Matrix.GeneralLinearGroup.span_range_row_eq_top`), and over a commutative semiring `R`, its
columns span `n → R` (`Matrix.GeneralLinearGroup.span_range_col_eq_top`). Hence multiplying
a matrix over an `R`-algebra on the right by the image of `U` preserves its column span over `R`
(`Matrix.span_col_mul_map_algebraMap`).

Conversely, over a division ring `K`, a subset `s : Set (n → K)` spans `n → K` if and only if
there is an invertible matrix `U : GL n K` whose rows all lie in `s`
(`TauCeti.exists_gl_forall_row_mem_of_span`, `TauCeti.span_eq_top_iff_exists_gl_forall_row_mem`),
and over a field `K`, if and only if there is `U : GL n K` whose columns all lie in `s`
(`TauCeti.exists_gl_forall_col_mem_of_span`, `TauCeti.span_eq_top_iff_exists_gl_forall_col_mem`).

## Main results

* `Matrix.GeneralLinearGroup.span_range_row_eq_top`: for `U : GL n R` over a semiring `R`,
  `Submodule.span R (Set.range U.val.row) = ⊤`.
* `Matrix.GeneralLinearGroup.span_range_col_eq_top`: for `U : GL n R` over a commutative semiring
  `R`, `Submodule.span R (Set.range U.val.col) = ⊤`.
* `TauCeti.exists_gl_forall_row_mem_of_span`: over a division ring `K`, if `⊤ ≤ Submodule.span K s`,
  then there is `U : GL n K` with `∀ i, U.val.row i ∈ s`.
* `TauCeti.span_eq_top_iff_exists_gl_forall_row_mem`: over a division ring `K`,
  `Submodule.span K s = ⊤` if and only if there is `U : GL n K` with `∀ i, U.val.row i ∈ s`.
* `TauCeti.exists_gl_forall_col_mem_of_span`: over a field `K`, if `⊤ ≤ Submodule.span K s`,
  then there is `U : GL n K` with `∀ i, U.val.col i ∈ s`.
* `TauCeti.span_eq_top_iff_exists_gl_forall_col_mem`: over a field `K`,
  `Submodule.span K s = ⊤` if and only if there is `U : GL n K` with `∀ i, U.val.col i ∈ s`.

## Provenance

`TauCeti.exists_gl_forall_col_mem_of_span` is adapted from `New.exists_GL_col_mem_of_span` in
`grh/src/Lib/General/Measure/HaarModulus.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/Measure/HaarModulus.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), paired with the division-ring row
theorems, the spanning `iff` characterizations, and the ring-level `GL` row/column span lemmas.
-/

public section

open Matrix Module Submodule

namespace Matrix.GeneralLinearGroup

/-- The rows of an invertible matrix `U : GL n R` over a semiring `R` span `n → R`. -/
@[simp]
theorem span_range_row_eq_top {R n : Type*} [Semiring R] [Fintype n] [DecidableEq n] (U : GL n R) :
    span R (Set.range U.val.row) = ⊤ := by
  rw [← range_vecMulLinear, LinearMap.range_eq_top]
  exact fun v ↦ ⟨v ᵥ* U⁻¹.val, by simp [vecMul_vecMul]⟩

/-- The columns of an invertible matrix `U : GL n R` over a commutative semiring `R` span
`n → R`. -/
@[simp]
theorem span_range_col_eq_top {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    (U : GL n R) :
    span R (Set.range U.val.col) = ⊤ := by
  rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top]
  exact fun v ↦ ⟨U⁻¹.val *ᵥ v, by simp [mulVec_mulVec]⟩

end Matrix.GeneralLinearGroup

/-- Changing the generators of a column span by an invertible matrix over the
coefficient ring preserves the span, including for rectangular matrices over an algebra. -/
theorem Matrix.span_col_mul_map_algebraMap {R A m n : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Fintype n] [DecidableEq n] (M : Matrix m n A) (U : GL n R) :
    span R (Set.range (M * U.val.map (algebraMap R A)).col) = span R (Set.range M.col) := by
  let f : (n → A) →ₗ[R] m → A :=
    { toFun := M.mulVec
      map_add' := M.mulVec_add
      map_smul' := M.mulVec_smul }
  let g := f.comp ((Algebra.linearMap R A).compLeft n)
  have he (V : GL n R) :
      span R (Set.range (M * V.val.map (algebraMap R A)).col) = Submodule.map g ⊤ := by
    rw [← V.span_range_col_eq_top, Submodule.map_span, ← Set.range_comp]
    congr 2
  simpa only [Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] using
    (he U).trans (he 1).symm

namespace TauCeti

section DivisionRing

variable {K n : Type*} [DivisionRing K] [Fintype n] [DecidableEq n]

/-- If a set `s : Set (n → K)` spans `n → K` over a division ring `K`, then some invertible matrix
`U : GL n K` has all its rows in `s`. -/
theorem exists_gl_forall_row_mem_of_span {s : Set (n → K)} (h_span : ⊤ ≤ span K s) :
    ∃ U : GL n K, ∀ i : n, U.val.row i ∈ s := by
  let b : Basis n K (n → K) :=
    (Basis.ofSpan h_span).reindex (Basis.indexEquiv (Basis.ofSpan h_span) (Pi.basisFun K n))
  have hb : ∀ i, b i ∈ s := fun i ↦
    Basis.ofSpan_subset h_span ⟨_, (Basis.reindex_apply ..).symm⟩
  refine ⟨((Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of b)).mp
      b.linearIndependent).unit, fun i ↦ ?_⟩
  simpa only [IsUnit.unit_spec, Matrix.row_of] using hb i

/-- A set `s : Set (n → K)` spans `n → K` over a division ring `K` if and only if there is an
invertible matrix `U : GL n K` whose rows all lie in `s`. -/
theorem span_eq_top_iff_exists_gl_forall_row_mem {s : Set (n → K)} :
    span K s = ⊤ ↔ ∃ U : GL n K, ∀ i : n, U.val.row i ∈ s := by
  refine ⟨fun h ↦ exists_gl_forall_row_mem_of_span h.ge, fun ⟨U, hU⟩ ↦ top_le_iff.mp ?_⟩
  rw [← Matrix.GeneralLinearGroup.span_range_row_eq_top U]
  exact span_mono (Set.range_subset_iff.mpr hU)

end DivisionRing

section Field

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- If a set `s : Set (n → K)` spans `n → K` over a field `K`, then some invertible matrix
`U : GL n K` has all its columns in `s`. -/
theorem exists_gl_forall_col_mem_of_span {s : Set (n → K)} (h_span : ⊤ ≤ span K s) :
    ∃ U : GL n K, ∀ i : n, U.val.col i ∈ s := by
  obtain ⟨U, hU⟩ := exists_gl_forall_row_mem_of_span h_span
  exact ⟨(Matrix.GeneralLinearGroup.transposeMulEquiv n U).unop, fun i ↦ by
    simpa [Matrix.GeneralLinearGroup.coe_unop_transposeMulEquiv, col_transpose] using hU i⟩

/-- A set `s : Set (n → K)` spans `n → K` over a field `K` if and only if there is an invertible
matrix `U : GL n K` whose columns all lie in `s`. -/
theorem span_eq_top_iff_exists_gl_forall_col_mem {s : Set (n → K)} :
    span K s = ⊤ ↔ ∃ U : GL n K, ∀ i : n, U.val.col i ∈ s := by
  refine ⟨fun h ↦ exists_gl_forall_col_mem_of_span h.ge, fun ⟨U, hU⟩ ↦ top_le_iff.mp ?_⟩
  rw [← Matrix.GeneralLinearGroup.span_range_col_eq_top U]
  exact span_mono (Set.range_subset_iff.mpr hU)

end Field

end TauCeti
