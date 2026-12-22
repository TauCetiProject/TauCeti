/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Linear maps out of finitely generated modules

Let `A` be a semiring and `R` a semiring acting on an `A`-module `M` through `A`-linear maps. If
`P` is finitely generated over `A`, precomposition with a surjection `A ^ n → P` embeds
`Hom_A(P, M)` `R`-linearly into `M ^ n` (`TauCeti.exists_injective_linearMap_pi_of_finite`).
-/

public section

namespace TauCeti

/-- If `P` is a finitely generated `A`-module and `R` acts on `M` commuting with `A`, then
`Hom_A(P, M)` embeds `R`-linearly into a finite power `M ^ n`. -/
theorem exists_injective_linearMap_pi_of_finite (R A P M : Type*) [Semiring R] [Semiring A]
    [AddCommMonoid P] [Module A P] [Module.Finite A P]
    [AddCommMonoid M] [Module A M] [Module R M] [SMulCommClass A R M] :
    ∃ (n : ℕ) (f : (P →ₗ[A] M) →ₗ[R] Fin n → M), Function.Injective f := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' A P
  let e := LinearEquiv.piRing A M (Fin n) R
  exact ⟨n, e.toLinearMap ∘ₗ LinearMap.lcomp R M π,
    e.injective.comp (LinearMap.lcomp_injective_of_surjective π hπ)⟩

end TauCeti
