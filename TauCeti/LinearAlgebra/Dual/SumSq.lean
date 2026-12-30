/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Sums of squares of a linear form on a spanning family

A linear form over a linearly ordered commutative ring is determined by its values on a spanning
family, so if it is nonzero the sum of the squares of these values is positive
(`TauCeti.sum_sq_pos_of_span_eq_top`). For the differential of a function and a frame of the tangent
space this is the squared length of the gradient in the metric which makes the frame orthonormal.
-/

public section

namespace TauCeti

/-- A nonzero linear form has a nonzero value on some member of a spanning family, so the sum of the
squares of its values is positive. -/
theorem sum_sq_pos_of_span_eq_top {ι R M : Type*} [Fintype ι] [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [AddCommGroup M] [Module R M] {b : ι → M}
    (hb : Submodule.span R (Set.range b) = ⊤) {ξ : M →ₗ[R] R} (hξ : ξ ≠ 0) :
    0 < ∑ i, ξ (b i) ^ 2 := by
  refine (Finset.sum_nonneg fun i _ ↦ sq_nonneg _).lt_of_ne' fun h0 ↦ hξ ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _] at h0
  exact LinearMap.ext_on_range hb fun i ↦ by simpa using h0 i (Finset.mem_univ i)

end TauCeti
