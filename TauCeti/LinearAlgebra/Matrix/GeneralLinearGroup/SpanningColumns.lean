/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Span.Defs

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Invertible matrices with columns or rows in a spanning set

Over a field `K`, a subset `s : Set (n → K)` spans `n → K` if and only if there is an invertible
matrix `U : GL n K` whose columns (equivalently, rows) all lie in `s`.

## Main results

* `Matrix.GeneralLinearGroup.exists_col_mem_of_span`: if `⊤ ≤ Submodule.span K s`, then there is
  `U : GL n K` with `∀ i, U.val.col i ∈ s`.
* `Matrix.GeneralLinearGroup.span_eq_top_iff_exists_col_mem`: `Submodule.span K s = ⊤` if and only
  if there is `U : GL n K` with `∀ i, U.val.col i ∈ s`.
* `Matrix.GeneralLinearGroup.exists_row_mem_of_span`: if `⊤ ≤ Submodule.span K s`, then there is
  `U : GL n K` with `∀ i, U.val.row i ∈ s`.
* `Matrix.GeneralLinearGroup.span_eq_top_iff_exists_row_mem`: `Submodule.span K s = ⊤` if and only
  if there is `U : GL n K` with `∀ i, U.val.row i ∈ s`.

## Provenance

`Matrix.GeneralLinearGroup.exists_col_mem_of_span` is adapted from `New.exists_GL_col_mem_of_span`
in `grh/src/Lib/General/Measure/HaarModulus.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/Measure/HaarModulus.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), paired with the row companion and the
spanning `iff` characterizations.
-/

public section

namespace Matrix.GeneralLinearGroup

open Matrix Module Submodule

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- If a set `s : Set (n → K)` spans `n → K` over a field `K`, then some invertible matrix
`U : GL n K` has all its columns in `s`. -/
theorem exists_col_mem_of_span {s : Set (n → K)} (h_span : ⊤ ≤ span K s) :
    ∃ U : GL n K, ∀ i : n, U.val.col i ∈ s := by
  let b : Basis n K (n → K) :=
    (Basis.ofSpan h_span).reindex (Basis.indexEquiv (Basis.ofSpan h_span) (Pi.basisFun K n))
  have h_unit : IsUnit (Matrix.of b)ᵀ := linearIndependent_col_iff_isUnit.1 b.linearIndependent
  refine ⟨h_unit.unit, fun i ↦ ?_⟩
  have hcol : h_unit.unit.val.col i = b i := by
    ext j
    simp
  rw [hcol]
  exact Basis.ofSpan_subset h_span (by simp [b])

/-- A set `s : Set (n → K)` spans `n → K` over a field `K` if and only if there is an invertible
matrix `U : GL n K` whose columns all lie in `s`. -/
theorem span_eq_top_iff_exists_col_mem {s : Set (n → K)} :
    span K s = ⊤ ↔ ∃ U : GL n K, ∀ i : n, U.val.col i ∈ s := by
  refine ⟨fun h ↦ exists_col_mem_of_span h.ge, fun ⟨U, hU⟩ ↦ eq_top_iff.mpr fun v _ ↦ ?_⟩
  have hv : v = ∑ i : n, (U⁻¹.val *ᵥ v) i • U.val.col i := by
    have hmul : U.val *ᵥ (U⁻¹.val *ᵥ v) = v := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
    ext j
    conv_lhs => rw [← hmul]
    simp [mulVec, dotProduct, mul_comm]
  rw [hv]
  exact sum_mem fun i _ ↦ smul_mem _ _ (subset_span (hU i))

/-- If a set `s : Set (n → K)` spans `n → K` over a field `K`, then some invertible matrix
`U : GL n K` has all its rows in `s`. -/
theorem exists_row_mem_of_span {s : Set (n → K)} (h_span : ⊤ ≤ span K s) :
    ∃ U : GL n K, ∀ i : n, U.val.row i ∈ s := by
  obtain ⟨U, hU⟩ := exists_col_mem_of_span h_span
  let Ut : GL n K := ⟨U.valᵀ, U⁻¹.valᵀ, by rw [← transpose_mul, Units.inv_mul, transpose_one],
    by rw [← transpose_mul, Units.mul_inv, transpose_one]⟩
  exact ⟨Ut, fun i ↦ by simpa [Ut, row_transpose] using hU i⟩

/-- A set `s : Set (n → K)` spans `n → K` over a field `K` if and only if there is an invertible
matrix `U : GL n K` whose rows all lie in `s`. -/
theorem span_eq_top_iff_exists_row_mem {s : Set (n → K)} :
    span K s = ⊤ ↔ ∃ U : GL n K, ∀ i : n, U.val.row i ∈ s := by
  refine ⟨fun h ↦ exists_row_mem_of_span h.ge, fun ⟨U, hU⟩ ↦ ?_⟩
  refine span_eq_top_iff_exists_col_mem.mpr ?_
  let Ut : GL n K := ⟨U.valᵀ, U⁻¹.valᵀ, by rw [← transpose_mul, Units.inv_mul, transpose_one],
    by rw [← transpose_mul, Units.mul_inv, transpose_one]⟩
  exact ⟨Ut, fun i ↦ by simpa [Ut, col_transpose] using hU i⟩

end Matrix.GeneralLinearGroup
