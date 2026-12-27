/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.LinearMap.FixedPoints

/-!
# Differentials for a pair of endomorphisms satisfying a power relation

For `F * τ = τ ^ q * F`, the maps `d₀` and `d₁` form a complex `M → M × M → M`.
They give the tame cohomology differentials and, when `q = 1`, the Herr differentials.
-/

public section

open Module

namespace TauCeti.PowerRelation

variable {k M : Type*} [Semiring k] [AddCommGroup M] [Module k M]

/-- The first differential `m ↦ (τ m - m, F m - m)` of the complex. -/
def d₀ (F τ : End k M) : M →ₗ[k] M × M :=
  (τ - 1).prod (F - 1)

/-- The second differential `(a, b) ↦ F a - (1 + τ + ⋯ + τ ^ (q - 1)) a + b - τ ^ q b` of the
complex. -/
def d₁ (q : ℕ) (F τ : End k M) : M × M →ₗ[k] M :=
  (F - ∑ i ∈ Finset.range q, τ ^ i).coprod (1 - τ ^ q)

theorem d₀_def (F τ : End k M) : d₀ F τ = (τ - 1).prod (F - 1) :=
  (rfl)

theorem d₁_def (q : ℕ) (F τ : End k M) :
    d₁ q F τ = (F - ∑ i ∈ Finset.range q, τ ^ i).coprod (1 - τ ^ q) :=
  (rfl)

@[simp]
theorem d₀_apply (F τ : End k M) (m : M) : d₀ F τ m = (τ m - m, F m - m) :=
  (rfl)

@[simp]
theorem d₁_apply (q : ℕ) (F τ : End k M) (x : M × M) :
    d₁ q F τ x = F x.1 - (∑ i ∈ Finset.range q, τ ^ i) x.1 + (x.2 - (τ ^ q) x.2) :=
  (rfl)

/-- The first differential commutes with each linear map intertwining both operators. -/
theorem map_d₀ {N : Type*} [AddCommGroup N] [Module k N] {F τ : End k M} {F' τ' : End k N}
    (f : M →ₗ[k] N) (hF : f ∘ₗ F = F' ∘ₗ f) (hτ : f ∘ₗ τ = τ' ∘ₗ f) (m : M) :
    f.prodMap f (d₀ F τ m) = d₀ F' τ' (f m) := by
  simpa using And.intro (Module.End.sub_one_apply_of_comp_eq_comp hτ m).symm
    (Module.End.sub_one_apply_of_comp_eq_comp hF m).symm

/-- The second differential commutes with each linear map that commutes with `F` and `τ`. -/
theorem map_d₁ {N : Type*} [AddCommGroup N] [Module k N] (q : ℕ) {F τ : End k M} {F' τ' : End k N}
    (f : M →ₗ[k] N) (hF : f ∘ₗ F = F' ∘ₗ f) (hτ : f ∘ₗ τ = τ' ∘ₗ f) (x : M × M) :
    f (d₁ q F τ x) = d₁ q F' τ' (f x.1, f x.2) := by
  have hpow (i : ℕ) (m : M) : f ((τ ^ i) m) = (τ' ^ i) (f m) :=
    (LinearMap.congr_fun (Module.End.commute_pow_left_of_commute hτ.symm i) m).symm
  have hF' (m : M) : f (F m) = F' (f m) := LinearMap.congr_fun hF m
  simp [hpow, hF', LinearMap.sum_apply]

/-- The composite of the two differentials is zero when `F` and `τ` satisfy the power relation
`F * τ = τ ^ q * F`. -/
theorem d₁_comp_d₀ {q : ℕ} {F τ : End k M} (h : F * τ = τ ^ q * F) : d₁ q F τ ∘ₗ d₀ F τ = 0 := by
  have h1 : (F - ∑ i ∈ Finset.range q, τ ^ i) * (τ - 1) + (1 - τ ^ q) * (F - 1) = 0 := by
    rw [sub_mul, geom_sum_mul, mul_sub, h]
    noncomm_ring
  simpa only [d₀, d₁, LinearMap.coprod_comp_prod, Module.End.mul_eq_comp] using h1

end TauCeti.PowerRelation
