/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.Module

/-!
# Convexity of nonnegative quadratic maps

A quadratic map with nonnegative values is convex. For `s + t = 1`,
`s • Q x + t • Q y - Q (s • x + t • y) = (s * t) • Q (x - y)`, so convexity needs neither a basis,
nor finiteness, nor a division by `2`.

## Main results

* `QuadraticMap.convexOn`: a quadratic map with nonnegative values is convex.
-/

public section

namespace QuadraticMap

/-- A quadratic map with nonnegative values is convex. -/
theorem convexOn {R M N : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [PartialOrder N] [IsOrderedAddMonoid N]
    [Module R N] [PosSMulMono R N] {Q : QuadraticMap R M N} (hQ : ∀ x, 0 ≤ Q x) :
    ConvexOn R Set.univ Q := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
  have hdiff := smul_nonneg (mul_nonneg hs ht) (hQ (x - y))
  rw [← sub_nonneg]
  convert hdiff using 1
  obtain rfl : t = 1 - s := eq_sub_of_add_eq' hst
  rw [sub_eq_add_neg x y, QuadraticMap.map_add Q (s • x), QuadraticMap.map_add Q x, Q.map_smul,
    Q.map_smul, Q.map_neg, polar_smul_left, polar_smul_right, polar_neg_right]
  module

end QuadraticMap
