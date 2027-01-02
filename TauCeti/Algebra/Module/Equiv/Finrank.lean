/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Algebra.Module.Equiv.Basic

/-!
# Dimensions of hom spaces under linear equivalences

For an algebra `A` over a commutative semiring `k`, the rank over `k` of the space of `A`-linear
maps between two modules depends only on the isomorphism classes of the modules. The algebra need
not be commutative.

## Main results

* `LinearEquiv.finrank_linearMap_congr`: isomorphisms of the source and of the target preserve
  `Module.finrank k (P →ₗ[A] Q)`.
-/

public section

namespace LinearEquiv

/-- **The dimension of a hom space depends only on the isomorphism classes of the two modules.**
For a `k`-algebra `A`, not necessarily commutative, `A`-linear equivalences `P ≃ P'` and `Q ≃ Q'`
give `finrank k (P →ₗ[A] Q) = finrank k (P' →ₗ[A] Q')`. -/
theorem finrank_linearMap_congr (k : Type*) {A P P' Q Q' : Type*} [CommSemiring k] [Semiring A]
    [Algebra k A] [AddCommMonoid P] [Module A P] [AddCommMonoid P'] [Module A P']
    [AddCommMonoid Q] [Module k Q] [Module A Q] [IsScalarTower k A Q]
    [AddCommMonoid Q'] [Module k Q'] [Module A Q'] [IsScalarTower k A Q']
    (e : P ≃ₗ[A] P') (f : Q ≃ₗ[A] Q') :
    Module.finrank k (P →ₗ[A] Q) = Module.finrank k (P' →ₗ[A] Q') :=
  (homCongrRight k f).finrank_eq.trans (e.congrLeft _ k).finrank_eq

end LinearEquiv
