/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Quotients by principal left ideals

For elements `f` and `g` of a ring `A`, the principal left ideal `A (f * g)` is contained in
`A g`, and right multiplication by `g` induces an `A`-linear map `A ⧸ A f → A ⧸ A (f * g)`.
Followed by the projection `A ⧸ A (f * g) → A ⧸ A g`, it gives an exact sequence
`A ⧸ A f → A ⧸ A (f * g) → A ⧸ A g → 0`. Finiteness properties of cyclic modules `A ⧸ A f`
therefore pass to products.

## Main definitions

* `Submodule.quotSpanSingletonMulRight`: the map `A ⧸ A f → A ⧸ A (f * g)` induced by right
  multiplication by `g`.

## Main results

* `Submodule.span_singleton_mul_le`: the left ideal `A (f * g)` is contained in `A g`.
* `Submodule.exact_quotSpanSingletonMulRight_factor`: the sequence
  `A ⧸ A f → A ⧸ A (f * g) → A ⧸ A g` is exact.
-/

public section

namespace Submodule

variable {A : Type*} [Ring A]

/-- The left ideal `A (f * g)` is contained in `A g`. -/
theorem span_singleton_mul_le (f g : A) : span A {f * g} ≤ span A {g} :=
  smul_eq_mul f g ▸ span_singleton_smul_le A f g

/-- Right multiplication by `g` induces an `A`-linear map `A ⧸ A f → A ⧸ A (f * g)`. -/
def quotSpanSingletonMulRight (f g : A) : (A ⧸ span A {f}) →ₗ[A] A ⧸ span A {f * g} :=
  mapQ _ _ (LinearMap.toSpanSingleton A A g) <|
    (span_singleton_le_iff_mem _ _).mpr (mem_span_singleton_self (f * g))

/-- The sequence `A ⧸ A f → A ⧸ A (f * g) → A ⧸ A g`, whose first map is right multiplication by
`g` and whose second map is the projection, is exact. -/
theorem exact_quotSpanSingletonMulRight_factor (f g : A) :
    Function.Exact (quotSpanSingletonMulRight f g) (factor (span_singleton_mul_le f g)) := by
  refine fun x ↦ ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := mkQ_surjective _ x
    rw [factor_mk, mkQ_apply, Quotient.mk_eq_zero, mem_span_singleton] at hx
    obtain ⟨a, rfl⟩ := hx
    exact ⟨Quotient.mk a, rfl⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨a, rfl⟩ := mkQ_surjective _ x
    simp only [quotSpanSingletonMulRight, mkQ_apply, mapQ_apply, LinearMap.toSpanSingleton_apply,
      Quotient.mk_eq_zero]
    exact smul_mem _ a (mem_span_singleton_self g)

end Submodule
