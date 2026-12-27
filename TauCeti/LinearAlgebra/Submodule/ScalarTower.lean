/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Submodules over a larger ring, seen over a smaller ring

Let `S` be a ring over a ring `R`, let `M` be an `S`-module and let `N` be an `S`-submodule of `M`.

## Main results

* `Submodule.coe_restrictScalarsEquiv_apply`: the equivalence between `N` as an `R`-submodule and
  `N` does not change the vector of `M`.
* `Submodule.map_mem_of_restrictScalars_eq_span`: a map that is semilinear over `R` and fixes
  vectors which span `N` over `R` maps `N` into itself.
-/

public section

namespace Submodule

/-- The equivalence `Submodule.restrictScalarsEquiv` does not change the vector of the ambient
module. -/
@[simp]
theorem coe_restrictScalarsEquiv_apply {R S M : Type*} [Semiring R] [Semiring S]
    [SMul R S] [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]
    (N : Submodule S M) (x : N.restrictScalars R) :
    (N.restrictScalarsEquiv R S M x : M) = x := (rfl)

/-- Let `N` be an `S`-submodule that is the `R`-span of the `v i` with `i ∈ s`. A map that is
semilinear over `R` and fixes these `v i` maps `N` into itself. -/
theorem map_mem_of_restrictScalars_eq_span {ι R S M : Type*} [Semiring R] [Semiring S]
    [SMul R S] [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M] {σ : R →+* R}
    {ψ : M →ₛₗ[σ] M} {v : ι → M} {s : Set ι} {N : Submodule S M}
    (hN : N.restrictScalars R = span R (v '' s)) (hψ : ∀ i ∈ s, ψ (v i) = v i) :
    ∀ x ∈ N, ψ x ∈ N := by
  intro x hx
  rw [← restrictScalars_mem R, hN] at hx ⊢
  refine mapsTo_span ?_ hx
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i, hi, (hψ i hi).symm⟩

end Submodule
