/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Restrictions and induced quotient maps as semiconjugacies

Let `f : M →ₛₗ[σ] M` be a semilinear endomorphism and `p` a submodule stable under `f`. The
inclusion `p → M` semiconjugates the restriction `f.restrict hp` to `f`
(`LinearMap.semiconj_subtype_restrict`), and the quotient map `M → M ⧸ p` semiconjugates `f` to
the induced map `p.mapQ p f hp` (`Submodule.semiconj_mkQ_mapQ`). In the form of
`Function.Semiconj`, these facts pass to iterates through `Function.Semiconj.iterate_right` and
transport fixed points, periodic points and invariant subsets.
-/

public section

namespace LinearMap

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {σ : R →+* R}

/-- The inclusion of an `f`-stable submodule intertwines the restriction of `f` with `f`. -/
theorem semiconj_subtype_restrict {f : M →ₛₗ[σ] M} {p : Submodule R M}
    (hp : ∀ x ∈ p, f x ∈ p) : Function.Semiconj p.subtype (f.restrict hp) f :=
  fun x ↦ coe_restrict_apply hp x

end LinearMap

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {σ : R →+* R}

/-- The quotient map by an `f`-stable submodule intertwines `f` with the induced map. -/
theorem semiconj_mkQ_mapQ (p : Submodule R M) (f : M →ₛₗ[σ] M) (hp : p ≤ p.comap f) :
    Function.Semiconj p.mkQ f (p.mapQ p f hp) :=
  fun x ↦ (p.mapQ_apply p f x).symm

end Submodule
