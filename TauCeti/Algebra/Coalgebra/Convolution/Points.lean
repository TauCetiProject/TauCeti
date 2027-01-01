/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Convolution

/-!
# Values of a product of points

Let `H` be a bialgebra over `R` and let `x` and `y` be points of `H` with values in a commutative
`R`-algebra. If `Δ h = ∑ h₁ ⊗ h₂`, then the value of the convolution product `x * y` at `h` is
`∑ x(h₁) * y(h₂)` (`AlgHom.convMul_apply_eq_sum`).

In the convolution algebra of linear maps, the product `x * y` differs from `x + y - 1` by
`(x - 1) * (y - 1)`. `AlgHom.convMul_apply_sub_eq_sum` is this identity for the values at `h`. So if
`x` and `y` are close to the identity, then the product is `x + y - 1` up to an error of second
order.
-/

public section

open WithConv

namespace AlgHom

variable {R H A ι : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]

/-- The value of a product of two points at `h`, through a representation of the coproduct of `h`.
This is `Coalgebra.Repr.convMul_apply` for algebra maps. -/
theorem convMul_apply_eq_sum [CommSemiring A] [Algebra R A] (x y : WithConv (H →ₐ[R] A)) {h : H}
    (𝓡 : Coalgebra.Repr R h ι) :
    (x * y).ofConv h = ∑ i ∈ 𝓡.index, x.ofConv (𝓡.left i) * y.ofConv (𝓡.right i) := by
  simp [convMul_apply, ← 𝓡.eq]

/-- **The product of two points to second order at the identity.** This is the identity
`x * y - (x + y - 1) = (x - 1) * (y - 1)` in the convolution algebra, evaluated at `h` through a
representation of the coproduct of `h`. -/
theorem convMul_apply_sub_eq_sum [CommRing A] [Algebra R A] (x y : WithConv (H →ₐ[R] A)) {h : H}
    (𝓡 : Coalgebra.Repr R h ι) :
    (x * y).ofConv h - (x.ofConv h + y.ofConv h - algebraMap R A (Coalgebra.counit h)) =
      ∑ i ∈ 𝓡.index, (x.ofConv (𝓡.left i) - algebraMap R A (Coalgebra.counit (𝓡.left i))) *
        (y.ofConv (𝓡.right i) - algebraMap R A (Coalgebra.counit (𝓡.right i))) := by
  simp only [← convOne_apply, sub_mul, mul_sub, Finset.sum_sub_distrib, ← convMul_apply_eq_sum,
    one_mul, mul_one]
  abel

end AlgHom
