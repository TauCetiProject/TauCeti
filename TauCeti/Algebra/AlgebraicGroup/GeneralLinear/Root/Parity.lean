/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Staircase
public import TauCeti.Algebra.Order.BigOperators.Dominance
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector.Parity

/-!
# The pairing of the coweights of the general linear group with `2ρ` and their parity

For the diagonal torus of `GL_(n+1)`, with the upper-triangular base
`TauCeti.GeneralLinear.diagonalRootBase n`, the sum of the positive roots is
`2ρ = (n, n - 2, …, -n)` (`TauCeti.GeneralLinear.twoWeylVector_diagonalRootBase_apply`). So a
coweight `μ = (μ₀, …, μₙ)` pairs with it to

```text
⟨2ρ, μ⟩ = ∑ₐ (n - 2a) μₐ,
```

the dimension of the affine Schubert cell of `μ` when `μ` is dominant, and its parity
`RootPairing.coweightParity` is `n` times the total degree `∑ₐ μₐ` modulo `2`. The total degree
indexes the connected components of the affine Grassmannian of `GL_(n+1)`. For `GL_2` the parity
is the degree itself: the minuscule coweight `(1, 0)`, whose Schubert variety is the projective
line, is odd, and the coweight `(1, 1)`, which lies in its component together with `(2, 0)`, is
even. The minuscule coweight `(1^d, 0^(n + 1 - d))`, whose Schubert variety is the Grassmannian of
`d`-dimensional quotients of an `(n + 1)`-dimensional space, pairs with `2ρ` to `d (n + 1 - d)`.

## Main results

* `TauCeti.GeneralLinear.toLinearMap_twoWeylVector_diagonalRootBase_apply`:
  `⟨2ρ, μ⟩ = ∑ₐ (n - 2a) μₐ`.
* `TauCeti.GeneralLinear.toLinearMap_twoWeylVector_diagonalRootBase_eq_twoRhoPairing`: the pairing
  is `TauCeti.twoRhoPairing` of the coordinates of `μ`, that is `∑_{a < b} (μₐ - μ_b)`.
* `TauCeti.GeneralLinear.toLinearMap_twoWeylVector_diagonalRootBase_ite_lt`: the minuscule
  coweight `(1^d, 0^(n + 1 - d))` pairs with `2ρ` to `d (n + 1 - d)`.
* `TauCeti.GeneralLinear.coweightParity_diagonalRootBase`: the parity of `μ` is `n ∑ₐ μₐ` modulo
  `2`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plate I, for the positive roots in
  type `A_n`.
-/

public section

open RootPairing

namespace TauCeti.GeneralLinear

universe u

/-- **The pairing of a coweight of `GL_(n+1)` with the sum of the positive roots**:
`⟨2ρ, μ⟩ = ∑ₐ (n - 2a) μₐ` for the upper-triangular base. -/
theorem toLinearMap_twoWeylVector_diagonalRootBase_apply (n : ℕ)
    (μ : ULift.{u} (Fin (n + 1)) → ℤ) :
    (diagonalRootDatum.{u} (n + 1)).toLinearMap
        (twoWeylVector (diagonalRootDatum.{u} (n + 1)) (diagonalRootBase n)) μ =
      ∑ a, ((n : ℤ) - 2 * (a.down : ℕ)) * μ a := by
  rw [diagonalRootDatum_toLinearMap, SplitTorus.dotPairing_apply,
    Finsupp.sum_fintype _ _ fun _ ↦ zero_mul _]
  simp only [twoWeylVector_diagonalRootBase_apply]

/-- The pairing of a coweight of `GL_(n+1)` with the sum of the positive roots is
`TauCeti.twoRhoPairing` of its coordinates. -/
theorem toLinearMap_twoWeylVector_diagonalRootBase_eq_twoRhoPairing (n : ℕ)
    (μ : ULift.{u} (Fin (n + 1)) → ℤ) :
    (diagonalRootDatum.{u} (n + 1)).toLinearMap
        (twoWeylVector (diagonalRootDatum.{u} (n + 1)) (diagonalRootBase n)) μ =
      twoRhoPairing fun i ↦ μ (ULift.up i) := by
  rw [toLinearMap_twoWeylVector_diagonalRootBase_apply, twoRhoPairing_eq_sum_zsmul,
    ← Equiv.ulift.symm.sum_comp]
  simp

/-- **The pairing of the minuscule coweight `(1^d, 0^(n + 1 - d))` of `GL_(n+1)` with the sum of
the positive roots** is `d (n + 1 - d)`. For `d > n + 1` the coweight is `(1, …, 1)`, and both sides
are `0` because the subtraction is truncated. -/
theorem toLinearMap_twoWeylVector_diagonalRootBase_ite_lt (n d : ℕ) :
    (diagonalRootDatum.{u} (n + 1)).toLinearMap
        (twoWeylVector (diagonalRootDatum.{u} (n + 1)) (diagonalRootBase n))
        (fun a ↦ if (a.down : ℕ) < d then 1 else 0) = (d * (n + 1 - d) : ℕ) := by
  rw [toLinearMap_twoWeylVector_diagonalRootBase_eq_twoRhoPairing, twoRhoPairing_ite_lt,
    nsmul_one]

/-- **The parity of a coweight of `GL_(n+1)` is `n` times its total degree** modulo `2`. In
particular every coweight of `GL_1`, or more generally of `GL_(n+1)` with `n` even, has parity `0`,
and for `GL_2` the parity is the degree. -/
theorem coweightParity_diagonalRootBase (n : ℕ) (μ : ULift.{u} (Fin (n + 1)) → ℤ) :
    (diagonalRootDatum.{u} (n + 1)).coweightParity (diagonalRootBase n) μ =
      n * ∑ a, (μ a : ZMod 2) := by
  rw [coweightParity_apply, toLinearMap_twoWeylVector_diagonalRootBase_apply, Finset.mul_sum]
  push_cast
  simp only [CharTwo.two_eq_zero, zero_mul, sub_zero]

end TauCeti.GeneralLinear
