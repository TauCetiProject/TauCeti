/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Convolution

/-!
# Products of points near the identity

Let `H` be a bialgebra over `R` and let `x` and `y` be points of `H` with values in a commutative
`R`-algebra. In the convolution algebra of linear maps, the product `x * y` differs from `x + y - 1`
by `(x - 1) * (y - 1)`. This file states the identity for the values at an element of `H`
(`AlgHom.convMul_apply_sub_eq_sum`). So if `x` and `y` are close to the identity, then the product
is `x + y - 1` up to an error of second order.
-/

public section

open WithConv

/-- **The product of two points to second order at the identity.** This is the identity
`x * y - (x + y - 1) = (x - 1) * (y - 1)` in the convolution algebra, evaluated at `h` through a
representation of the coproduct of `h`. -/
theorem AlgHom.convMul_apply_sub_eq_sum {R H A ι : Type*} [CommSemiring R] [Semiring H]
    [Bialgebra R H] [CommRing A] [Algebra R A] (x y : WithConv (H →ₐ[R] A)) {h : H}
    (𝓡 : Coalgebra.Repr R h ι) :
    (x * y).ofConv h - (x.ofConv h + y.ofConv h - (1 : WithConv (H →ₐ[R] A)).ofConv h) =
      ∑ i ∈ 𝓡.index,
        (x.ofConv (𝓡.left i) - (1 : WithConv (H →ₐ[R] A)).ofConv (𝓡.left i)) *
          (y.ofConv (𝓡.right i) - (1 : WithConv (H →ₐ[R] A)).ofConv (𝓡.right i)) := by
  have hr (a b : WithConv (H →ₐ[R] A)) : (a * b).ofConv h =
      ∑ i ∈ 𝓡.index, a.ofConv (𝓡.left i) * b.ofConv (𝓡.right i) := by
    simp [AlgHom.convMul_apply, ← 𝓡.eq]
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← hr, one_mul, mul_one]
  abel
