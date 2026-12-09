/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Classical

/-!
# The split orthogonal Gram matrix under ring homomorphisms

The entries of the matrix `(0 1; 1 0)` on `l ⊕ l` (`LieAlgebra.Orthogonal.JD`) are `0` and `1`, so
applying a ring homomorphism entrywise gives the same matrix over the target ring
(`LieAlgebra.Orthogonal.JD_map`).
-/

public section

open Matrix

namespace LieAlgebra.Orthogonal

/-- A ring homomorphism maps the matrix `(0 1; 1 0)` on `l ⊕ l` to the same matrix. -/
@[simp]
theorem JD_map {l R S : Type*} [DecidableEq l] [CommRing R] [CommRing S] (f : R →+* S) :
    (JD l R).map f = JD l S := by
  simp [JD, fromBlocks_map]

end LieAlgebra.Orthogonal
