/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.Data.Fin.Basic

/-!
# Resizing `Fin`-indexed vectors by truncation and zero padding

A vector `v : Fin n → α` is resized to `Fin m` by keeping its entries at the common indices
`i < min m n` and putting `0` at the remaining indices. For `n ≤ m` this pads `v` with zeros, and
for `m ≤ n` it truncates `v` to its first `m` entries.

This is the shared construction behind `Matrix.hermitePad`, which resizes every row of a matrix,
`TauCeti.firstCoords`, which is this map as a continuous linear map, and `Matrix.rectDiag`, which
reads the diagonal of a rectangular matrix.

## Main definitions

* `Matrix.vecResize v`: the vector `v : Fin n → α` resized to `Fin m`.
-/

public section

namespace Matrix

variable {α : Type*} [Zero α] {m n : ℕ}

/-- The vector `v : Fin n → α` resized to `Fin m`: entries at common indices are kept and the
remaining indices of `Fin m` get `0`. -/
@[expose] def vecResize (v : Fin n → α) : Fin m → α :=
  fun i ↦ if h : i.val < n then v ⟨i.val, h⟩ else 0

/-- `vecResize v i` keeps the entry of `v` when `i.val < n`, and is `0` otherwise. -/
theorem vecResize_apply (v : Fin n → α) (i : Fin m) :
    vecResize v i = if h : i.val < n then v ⟨i.val, h⟩ else 0 :=
  (rfl)

/-- At an index `i` with `i.val < n`, `vecResize v` takes the entry of `v`. -/
@[simp]
theorem vecResize_of_lt (v : Fin n → α) {i : Fin m} (h : i.val < n) :
    vecResize v i = v ⟨i.val, h⟩ :=
  dite_eq_left h

/-- At an index `i` with `n ≤ i.val`, `vecResize v` is `0`. -/
@[simp]
theorem vecResize_of_not_lt (v : Fin n → α) {i : Fin m} (h : ¬i.val < n) :
    vecResize v i = 0 :=
  dite_eq_right h

end Matrix
