/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Ring

/-!
# Powers of homogeneous elements of a graded ring

In a graded semiring `⨁ i, A i`, the `d`-th power of a homogeneous element `of A i a` is
homogeneous of degree `d • i` (Mathlib's `DirectSum.ofPow`), with component in that degree
the `d`-th graded power of `a`. This file records the power as the image of its own component of
degree `d • i` (`DirectSum.of_pow_eq_of_apply`). That form avoids the graded power
`GradedMonoid.GMonoid.gnpow`, whose degree `d • i` need not reduce to the one at hand: for
`ℕ`-graded rings, the degree `d • 1` of the power of an element of degree one is equal to `d` but
not definitionally. For them the power of an element of degree one is its own component of degree
`d` (`DirectSum.of_one_pow_eq_of_apply`).
-/

public section

namespace DirectSum

variable {ι : Type*} [DecidableEq ι] [AddMonoid ι] {A : ι → Type*} [∀ i, AddCommMonoid (A i)]
  [GSemiring A]

/-- **A power of a homogeneous element is homogeneous**: the `d`-th power of an element `a` of
degree `i` is its own component of degree `d • i`. -/
theorem of_pow_eq_of_apply {i : ι} (a : A i) (d : ℕ) :
    of A i a ^ d = of A (d • i) ((of A i a ^ d) (d • i)) := by
  rw [ofPow, of_eq_same]

/-- In an `ℕ`-graded semiring, the `d`-th power of an element `a` of degree one is its own component
of degree `d`. -/
theorem of_one_pow_eq_of_apply {A : ℕ → Type*} [∀ i, AddCommMonoid (A i)] [GSemiring A] (a : A 1)
    (d : ℕ) : of A 1 a ^ d = of A d ((of A 1 a ^ d) d) := by
  have := of_pow_eq_of_apply a d
  rwa [smul_eq_mul, mul_one] at this

end DirectSum
