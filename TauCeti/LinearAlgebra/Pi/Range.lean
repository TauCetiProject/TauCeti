/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi

/-!
# Jointly surjective families of linear maps

`LinearMap.range_pi_eq_top`: linear maps `p k : M → A k` to finitely many modules are jointly
surjective if there are linear maps `J k : A k → M` with `p k ∘ J k = id` and `p k ∘ J l = 0` for
`k ≠ l`. These are the first two of the three identities of `LinearMap.IsPiDecomposition`.
-/

public section

open LinearMap

/-- Linear maps `p k : M → A k` to finitely many modules are jointly surjective if there are linear
maps `J k : A k → M` such that `p k ∘ J k = id` and `p k ∘ J l = 0` for `k ≠ l`. -/
theorem LinearMap.range_pi_eq_top {R ι M : Type*} [Semiring R] [Finite ι] [AddCommMonoid M]
    [Module R M] {A : ι → Type*} [∀ k, AddCommMonoid (A k)] [∀ k, Module R (A k)]
    {J : ∀ k, A k →ₗ[R] M} {p : ∀ k, M →ₗ[R] A k} (hself : ∀ k, p k ∘ₗ J k = LinearMap.id)
    (hne : ∀ k l, k ≠ l → p k ∘ₗ J l = 0) : range (LinearMap.pi p) = ⊤ := by
  have := Fintype.ofFinite ι
  refine range_eq_top.mpr fun x ↦ ⟨∑ k, J k (x k), funext fun k ↦ ?_⟩
  simp_rw [LinearMap.pi_apply, map_sum, ← LinearMap.comp_apply]
  rw [Finset.sum_eq_single k (fun l _ hl ↦ by rw [hne k l hl.symm, LinearMap.zero_apply]) (by simp),
    hself, LinearMap.id_apply]
