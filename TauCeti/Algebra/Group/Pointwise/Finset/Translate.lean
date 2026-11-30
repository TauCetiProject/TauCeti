/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Action.Defs

/-!
# Left translates of finite sets in a group

For a finite set `S` in a group `G`, this file describes the left translate `(c * σ * u) • S`:
its preimage under the two-sided multiplication `g ↦ c * g * t` is the set of products
`σ * u * s * t⁻¹` with `s ∈ S`, and when `u` and `S` lie in a subgroup `A` the translate lies in
the coset `(c * σ) • A`.

## Main statements

* `Finset.mul_mul_mem_smul_finset_iff`: `c * g * t ∈ (c * σ * u) • S` exactly when
  `g = σ * u * s * t⁻¹` for some `s ∈ S`.
* `Finset.coe_smul_finset_subset_smul_coe`: `(c * σ * u) • S ⊆ (c * σ) • A` when `u` and `S`
  lie in `A`.
* `Finset.mem_iff_of_mem_smul_finset`: an element of that translate lies in `A` exactly when
  `c * σ` does.
-/

public section

open Pointwise

namespace Finset

variable {G : Type*} [Group G] [DecidableEq G]

/-- The element `c * g * t` lies in the translate `(c * σ * u) • S` exactly when `g` is
`σ * u * s * t⁻¹` for some `s ∈ S`. -/
theorem mul_mul_mem_smul_finset_iff {c σ u g t : G} {S : Finset G} :
    c * g * t ∈ (c * σ * u) • S ↔ ∃ s ∈ S, σ * u * s * t⁻¹ = g := by
  simp only [Finset.mem_smul_finset, smul_eq_mul, mul_inv_eq_iff_eq_mul]
  simp only [mul_assoc, mul_right_inj]

/-- When `u` and `S` lie in a subgroup `A`, the translate `(c * σ * u) • S` lies in the coset
`(c * σ) • A`. -/
theorem coe_smul_finset_subset_smul_coe {A : Subgroup G} {c σ u : G} {S : Finset G}
    (hu : u ∈ A) (hS : ∀ s ∈ S, s ∈ A) :
    (((c * σ * u) • S : Finset G) : Set G) ⊆ (c * σ) • (A : Set G) := by
  intro v hv
  rw [Finset.coe_smul_finset] at hv
  obtain ⟨s, hs, rfl⟩ := hv
  exact ⟨u * s, A.mul_mem hu (hS s hs), by simp [mul_assoc]⟩

/-- When `u` and `S` lie in a subgroup `A`, an element of the translate `(c * σ * u) • S` lies in
`A` exactly when `c * σ` does. -/
theorem mem_iff_of_mem_smul_finset {A : Subgroup G} {c σ u v : G} {S : Finset G} (hu : u ∈ A)
    (hS : ∀ s ∈ S, s ∈ A) (hv : v ∈ (c * σ * u) • S) : v ∈ A ↔ c * σ ∈ A := by
  obtain ⟨k, hk, rfl⟩ := coe_smul_finset_subset_smul_coe hu hS hv
  simp only [smul_eq_mul]
  exact A.mul_mem_cancel_right hk

end Finset
