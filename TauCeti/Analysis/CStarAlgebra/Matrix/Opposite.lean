/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix

/-!
# Matrices over the opposite C⋆-algebra

Transposition and entrywise removal of the opposite identify matrices over the opposite
algebra with the opposite of the matrix algebra. This identification preserves the spectral
order and is used to transport complete positivity to opposite algebras.
-/

public section

open MulOpposite

namespace CStarMatrix

variable {n A : Type*} [Fintype n] [NonUnitalSemiring A] [StarRing A] [SMul ℂ A]

/-- Transposition with entrywise `unop`, bundled as a star algebra equivalence using
Mathlib's `RingEquiv.mopMatrix`. -/
def mopMatrix : CStarMatrix n n Aᵐᵒᵖ ≃⋆ₐ[ℂ] (CStarMatrix n n A)ᵐᵒᵖ where
  __ := RingEquiv.mopMatrix (m := n) (α := A)
  map_smul' _ _ := rfl
  map_star' _ := rfl

/-- The underlying matrix has the opposite entries in transposed positions. -/
@[simp]
theorem unop_mopMatrix_apply (M : CStarMatrix n n Aᵐᵒᵖ) (i j : n) :
    (mopMatrix M).unop i j = (M j i).unop := (rfl)

end CStarMatrix
