/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Euclidean.Space

/-!
# The dot product in real coordinates of complex vectors

The dot product of the real and imaginary coordinates `TauCeti.complexToRealPi` of two complex
vectors is the real part of their Hermitian pairing, and the sum of the squares of the coordinates
of `z` is `∑ i, ‖z i‖ ^ 2`. These are the plain-function forms of
`TauCeti.inner_complexToRealEuclidean` and `TauCeti.norm_complexToRealEuclidean`.
-/

public section

namespace TauCeti

variable (ι : Type*) [Fintype ι]

/-- The dot product of split coordinates is the real part of the complex Hermitian pairing. -/
@[simp]
theorem complexToRealPi_dotProduct (z w : ι → ℂ) :
    complexToRealPi ι z ⬝ᵥ complexToRealPi ι w = (star z ⬝ᵥ w).re := by
  rw [← inner_complexToRealEuclidean, EuclideanSpace.inner_eq_star_dotProduct,
    ofLp_complexToRealEuclidean, ofLp_complexToRealEuclidean, star_trivial, dotProduct_comm]

/-- The sum of the squares of the split coordinates is the sum of the squared norms. -/
theorem sum_complexToRealPi_sq (z : ι → ℂ) :
    ∑ i, complexToRealPi ι z i ^ 2 = ∑ i, ‖z i‖ ^ 2 := by
  have hnorm := congrArg (· ^ 2) (norm_complexToRealEuclidean ι z)
  simpa only [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ofLp_complexToRealEuclidean] using hnorm

end TauCeti
