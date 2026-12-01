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

For a finite set `S` in a group `G`, this file describes left translates of `S`. The preimage
of `(c * a) • S` under the two-sided multiplication `g ↦ c * g * t` is the set of products
`a * s * t⁻¹` with `s ∈ S`, and when `u` and `S` lie in a subgroup `A` the translate
`(a * u) • S` lies in the coset `a • A`.

## Main statements

* `Finset.mul_mul_mem_smul_finset_iff`: `c * g * t ∈ (c * a) • S` exactly when
  `g = a * s * t⁻¹` for some `s ∈ S`.
* `Finset.coe_smul_finset_subset_smul_coe`: `(a * u) • S ⊆ a • A` when `u` and `S` lie in `A`.
* `Finset.mem_iff_of_mem_smul_finset`: an element of that translate lies in `A` exactly when
  `a` does.
-/

public section

open Pointwise

namespace Finset

variable {G : Type*} [Group G] [DecidableEq G]

/-- The element `c * g * t` lies in the translate `(c * a) • S` exactly when `g` is
`a * s * t⁻¹` for some `s ∈ S`. -/
theorem mul_mul_mem_smul_finset_iff {c a g t : G} {S : Finset G} :
    c * g * t ∈ (c * a) • S ↔ ∃ s ∈ S, a * s * t⁻¹ = g := by
  simp only [Finset.mem_smul_finset, smul_eq_mul, mul_inv_eq_iff_eq_mul]
  simp only [mul_assoc, mul_right_inj]

/-- When `u` and `S` lie in a subgroup `A`, the translate `(a * u) • S` lies in the coset
`a • A`. -/
theorem coe_smul_finset_subset_smul_coe {A : Subgroup G} {a u : G} {S : Finset G}
    (hu : u ∈ A) (hS : ∀ s ∈ S, s ∈ A) :
    (((a * u) • S : Finset G) : Set G) ⊆ a • (A : Set G) := by
  intro v hv
  rw [Finset.coe_smul_finset] at hv
  obtain ⟨s, hs, rfl⟩ := hv
  exact ⟨u * s, A.mul_mem hu (hS s hs), by simp [mul_assoc]⟩

/-- When `u` and `S` lie in a subgroup `A`, an element of the translate `(a * u) • S` lies in
`A` exactly when `a` does. -/
theorem mem_iff_of_mem_smul_finset {A : Subgroup G} {a u v : G} {S : Finset G} (hu : u ∈ A)
    (hS : ∀ s ∈ S, s ∈ A) (hv : v ∈ (a * u) • S) : v ∈ A ↔ a ∈ A := by
  obtain ⟨k, hk, rfl⟩ := coe_smul_finset_subset_smul_coe hu hS hv
  simp only [smul_eq_mul]
  exact A.mul_mem_cancel_right hk

end Finset
