/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The dimension of the endomorphisms of a free module of rank one

Let `M` be an `R`-module isomorphic to `R`, and let `S` act on `M` compatibly with `R`. Then
`End_R(M) ≃ Hom_R(R, M) ≃ M ≃ R` as `S`-modules, the middle step being evaluation at `1`
(`LinearMap.ringLmapEquivSelf`). Hence `End_R(M)` has `S`-dimension `dim_S R`
(`LinearEquiv.finrank_end`). For a field extension `K / k` and a `K`-module `M ≅ K`, this says
`dim_k End_K(M) = [K : k]`.
-/

public section

namespace LinearEquiv

variable (S : Type*) {R M : Type*} [Semiring R] [Semiring S] [AddCommMonoid M] [Module R M]
  [Module S R] [Module S M] [SMulCommClass R S M] [IsScalarTower S R M] [IsScalarTower S R R]

/-- An `R`-module `M` isomorphic to `R` has an endomorphism module of `S`-dimension `dim_S R`:
`End_R(M) ≃ Hom_R(R, M) ≃ M` by evaluation at `1`. -/
theorem finrank_end (e : M ≃ₗ[R] R) :
    Module.finrank S (Module.End R M) = Module.finrank S R :=
  ((congrLeft M S e).trans (LinearMap.ringLmapEquivSelf R S M)).finrank_eq.trans
    (e.restrictScalars S).finrank_eq

end LinearEquiv
