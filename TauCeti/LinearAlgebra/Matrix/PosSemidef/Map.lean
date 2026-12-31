/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Data.Matrix.DotProduct

/-!
# Reflection of positive semidefiniteness

An order-reflecting ring homomorphism commuting with star reflects positive semidefiniteness
by testing the quadratic form on images of vectors.
-/

public section

namespace Matrix

/-- A matrix is positive semidefinite if its image under an order-reflecting ring
homomorphism commuting with star is positive semidefinite. -/
theorem PosSemidef.of_map {n R S : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [Ring S] [PartialOrder S] [StarRing S] {M : Matrix n n R} {f : R →+* S}
    (hM : (M.map f).PosSemidef) (hf : ∀ {a b}, f a ≤ f b → a ≤ b)
    (hstar : Function.Semiconj f star star) : M.PosSemidef := by
  refine posSemidef_iff_submatrix_finset.mpr fun s ↦ ?_
  have hs := posSemidef_iff_submatrix_finset.mp hM s
  rw [submatrix_map] at hs
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    ((isHermitian_map_iff hstar fun a b h ↦ le_antisymm (hf h.le) (hf h.ge)).mp hs.isHermitian)
    fun x ↦ hf ?_
  have hx : f ∘ star x = star (f ∘ x) := funext fun i ↦ hstar (x i)
  rw [map_zero, f.map_dotProduct_mulVec, hx]
  exact hs.dotProduct_mulVec_nonneg _

end Matrix
