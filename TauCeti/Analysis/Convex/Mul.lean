/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Mul

/-!
# Convexity of iterated squares

Mathlib proves that `x ↦ x ^ n` is convex on the whole line for even `n` (`Even.convexOn_pow`). The
exponents `2 ^ n` are even except for `n = 0`, where the function is the identity, so
`x ↦ x ^ 2 ^ n` is convex for every `n` (`TauCeti.convexOn_pow_two_pow`). With Jensen's inequality
this bounds the `2 ^ n`-th power of a mean by the mean of the `2 ^ n`-th powers, without sign
conditions, as when the Cauchy–Schwarz inequality is applied `n` times.
-/

public section

namespace TauCeti

/-- The function `x ↦ x ^ 2 ^ n` is convex on the whole line, for every `n`. -/
theorem convexOn_pow_two_pow {𝕜 : Type*} [CommRing 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (n : ℕ) : ConvexOn 𝕜 Set.univ fun x : 𝕜 ↦ x ^ 2 ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [pow_zero, pow_one]
    exact convexOn_id convex_univ
  · exact (even_two.pow_of_ne_zero hn).convexOn_pow

end TauCeti
