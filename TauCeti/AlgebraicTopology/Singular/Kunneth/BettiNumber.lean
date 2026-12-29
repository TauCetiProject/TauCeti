/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic

/-!
# The Betti numbers of a product

Over a field `k`, if the homology of `X` and of `Y` is finite-dimensional in every degree, then so
is that of `X × Y`, and

`b_n(X × Y) = ∑_{p + q = n} b_p(X) b_q(Y)`.

This is the Künneth theorem `TopCat.finrank_singularHomology_tensor`, read with coefficients in `k`
instead of `k ⊗ k`.

## Main results

* `TauCeti.finite_singularHomology_prod`: the homology of a product is finite-dimensional.
* `TauCeti.bettiNumber_prod`: the Betti numbers of a product.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Corollary 3B.7.
-/

public section

noncomputable section

universe w

open AlgebraicTopology CategoryTheory MonoidalCategory

namespace TauCeti

variable (k : Type w) [Field k] (X Y : Type w) [TopologicalSpace X] [TopologicalSpace Y]

/-- The homology of the product with coefficients in `k ⊗ k` and in `k`. -/
private def singularHomologyProdLinearEquiv (n : ℕ) :
    (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k ⊗ ModuleCat.of k k)).obj
      (TopCat.of X ⊗ TopCat.of Y)) ≃ₗ[k]
    (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).obj
      (TopCat.of (X × Y))) :=
  -- In `TopCat`, the tensor product is by definition the product space. The left unitor applies to
  -- `k ⊗ k` because `𝟙_ (ModuleCat k)` is `ModuleCat.of k k` by definition.
  (((singularHomologyFunctor (ModuleCat.{w} k) n).mapIso
    (λ_ (ModuleCat.of k k))).app (TopCat.of X ⊗ TopCat.of Y)).toLinearEquiv

variable [∀ p, Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) p).obj
    (ModuleCat.of k k)).obj (TopCat.of X))]
  [∀ q, Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) q).obj
    (ModuleCat.of k k)).obj (TopCat.of Y))]

/-- Over a field, the homology of a product of two spaces with finite-dimensional homology is
finite-dimensional. -/
theorem finite_singularHomology_prod (n : ℕ) :
    Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).obj
      (TopCat.of (X × Y))) :=
  Module.Finite.equiv (singularHomologyProdLinearEquiv k X Y n)

/-- **The Betti numbers of a product.** Over a field, if `X` and `Y` have finite-dimensional
homology, then `b_n(X × Y) = ∑_{p + q = n} b_p(X) b_q(Y)`. -/
theorem bettiNumber_prod (n : ℕ) :
    bettiNumber k (X × Y) n =
      ∑ x ∈ Finset.antidiagonal n, bettiNumber k X x.1 * bettiNumber k Y x.2 := by
  simp only [bettiNumber_def]
  rw [← (singularHomologyProdLinearEquiv k X Y n).finrank_eq,
    TopCat.finrank_singularHomology_tensor]

end TauCeti
