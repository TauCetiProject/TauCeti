/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Powers in a semidirect product

The power `x ^ n` in `N ⋊[φ] G` has the second coordinate `g ^ n`, and its first coordinate is the
twisted product `a * φ g a * ⋯ * φ (g ^ (n - 1)) a`, where `x = (a, g)`. Hence a relation
`x * y = y ^ q * x`, whose image in `G` holds, is equivalent to one equation in `N`. For the tame
relation between a Frobenius lift and a generator of tame inertia, this is the equation that the
values of a crossed cocycle on these two elements satisfy.

## Main results

* `SemidirectProduct.pow_right`, `SemidirectProduct.pow_left`: the coordinates of a power.
* `SemidirectProduct.mul_eq_pow_mul_iff`: the relation `x * y = y ^ q * x` as one equation in `N`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), proof of Theorem VIII.1.3.
-/

public section

namespace SemidirectProduct

variable {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N}

/-- The second coordinate of a power is the power of the second coordinate. -/
@[simp]
theorem pow_right (x : N ⋊[φ] G) (n : ℕ) : (x ^ n).right = x.right ^ n :=
  map_pow (rightHom : N ⋊[φ] G →* G) x n

/-- The first coordinate of `x ^ n` is `a * φ g a * ⋯ * φ (g ^ (n - 1)) a` for `x = (a, g)`. -/
theorem pow_left (x : N ⋊[φ] G) (n : ℕ) :
    (x ^ n).left = ((List.range n).map fun i ↦ φ (x.right ^ i) x.left).prod := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, List.range_succ, ih]

/-- If the second coordinates of `x` and `y` satisfy `g * h = h ^ q * g`, then
`x * y = y ^ q * x` is equivalent to the equation of the first coordinates. -/
theorem mul_eq_pow_mul_iff {x y : N ⋊[φ] G} {q : ℕ}
    (h : x.right * y.right = y.right ^ q * x.right) :
    x * y = y ^ q * x ↔
      x.left * φ x.right y.left =
        ((List.range q).map fun i ↦ φ (y.right ^ i) y.left).prod * φ (y.right ^ q) x.left := by
  rw [SemidirectProduct.ext_iff]
  simp only [mul_left, mul_right, pow_left, pow_right, h, and_true]

end SemidirectProduct
