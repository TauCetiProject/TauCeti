/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# The characteristic polynomial of the conjugate transpose

Over a commutative star ring `R`, the conjugate transpose `Mᴴ` of a square matrix `M` is the
transpose of `M` with `star` applied to its entries, so its characteristic polynomial is that of
`M` with `star` applied to its coefficients.

## Main results

* `Matrix.charpoly_conjTranspose`: `Mᴴ.charpoly = M.charpoly.map (starRingEnd R)`.
-/

public section

namespace Matrix

variable {R n : Type*} [CommRing R] [StarRing R] [Fintype n] [DecidableEq n]

/-- The characteristic polynomial of the conjugate transpose of `M` is the characteristic
polynomial of `M` with `star` applied to its coefficients. -/
@[simp]
theorem charpoly_conjTranspose (M : Matrix n n R) :
    Mᴴ.charpoly = M.charpoly.map (starRingEnd R) := by
  have hM : Mᴴ = Mᵀ.map (starRingEnd R) := by
    ext i j
    simp [starRingEnd_apply]
  rw [hM, charpoly_map, charpoly_transpose]

end Matrix
