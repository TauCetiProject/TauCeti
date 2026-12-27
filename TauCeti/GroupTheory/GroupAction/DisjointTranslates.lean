/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Faithful
public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.Data.Set.Defs
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.Tactic.Group
import TauCeti.Algebra.Group.Action.Faithful

/-!
# Conjugates of an element supported in a set with disjoint translates

Let a group `G` act on `α`, let `g, b ∈ G`, and let `I ⊆ α` be a set whose translates `g ^ n • I`,
`n : ℤ`, are pairwise disjoint. If `b` is the identity outside `I`, then the conjugate
`g ^ n * b * (g ^ n)⁻¹` is the identity outside the translate `g ^ n • I`, and its powers map that
translate into itself. Hence distinct conjugates of `b` by powers of `g` have disjoint supports, and
when the action is faithful they commute. This is the setting of the ping-pong criterion for the
restricted wreath product `ℤ ≀ ℤ`, `TauCeti.IntWreathInt.lift_injective`.

Membership of `x` in the translate `g ^ n • I` is written `(g ^ n)⁻¹ • x ∈ I`.

## Main results

* `MulAction.inv_zpow_smul_notMem_of_inv_zpow_smul_mem`: distinct translates of `I` are disjoint.
* `MulAction.inv_zpow_smul_zpow_mul_mul_inv_zpow_smul_mem`,
  `MulAction.zpow_mul_mul_inv_zpow_smul_eq_self`: the powers of `g ^ n * b * (g ^ n)⁻¹` map the
  translate `g ^ n • I` into itself and are the identity outside it.
* `MulAction.zpow_mul_mul_inv_smul_eq_self_or_zpow_mul_mul_inv_smul_eq_self`: distinct conjugates
  of `b` by powers of `g` have disjoint supports.
* `FaithfulSMul.commute_zpow_mul_mul_inv`: for a faithful action, `b` commutes with its conjugates
  by powers of `g`.
-/

public section

open scoped Pointwise

variable {G α : Type*} [Group G] [MulAction G α] {g b : G} {I : Set α}

namespace MulAction

/-- If the nonzero powers of `g` map `I` off itself, then the translates `g ^ n • I` and
`g ^ m • I` are disjoint for `m ≠ n`. -/
theorem inv_zpow_smul_notMem_of_inv_zpow_smul_mem
    (hgI : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ I, g ^ n • x ∉ I) {m n : ℤ}
    (hmn : m ≠ n) {x : α} (hx : (g ^ n)⁻¹ • x ∈ I) : (g ^ m)⁻¹ • x ∉ I := by
  have e : (g ^ m)⁻¹ = g ^ (n - m) * (g ^ n)⁻¹ := by
    rw [zpow_sub]
    group
  rw [e, mul_smul]
  exact hgI (n - m) (sub_ne_zero.2 hmn.symm) _ hx

/-- If `b` is the identity outside `I`, then the powers of the conjugate `g ^ n * b * (g ^ n)⁻¹`
map the translate `g ^ n • I` into itself. -/
theorem inv_zpow_smul_zpow_mul_mul_inv_zpow_smul_mem (hbI : ∀ x ∉ I, b • x = x) (n k : ℤ)
    {x : α} (hx : (g ^ n)⁻¹ • x ∈ I) : (g ^ n)⁻¹ • ((g ^ n * b * (g ^ n)⁻¹) ^ k • x) ∈ I := by
  have hk : b ^ k ∈ fixingSubgroup G Iᶜ := zpow_mem ((mem_fixingSubgroup_iff G).2 hbI) k
  have hI : I ∈ fixedBy (Set α) (b ^ k) :=
    set_mem_fixedBy_of_movedBy_subset ((mem_fixingSubgroup_compl_iff_movedBy_subset G).1 hk)
  simpa only [conj_zpow, mul_smul, inv_smul_smul] using (smul_mem_of_set_mem_fixedBy hI).2 hx

/-- If `b` is the identity outside `I`, then the powers of the conjugate `g ^ n * b * (g ^ n)⁻¹`
are the identity outside the translate `g ^ n • I`. -/
theorem zpow_mul_mul_inv_zpow_smul_eq_self (hbI : ∀ x ∉ I, b • x = x) (n k : ℤ) {x : α}
    (hx : (g ^ n)⁻¹ • x ∉ I) : (g ^ n * b * (g ^ n)⁻¹) ^ k • x = x := by
  have hk : b ^ k ∈ fixingSubgroup G Iᶜ := zpow_mem ((mem_fixingSubgroup_iff G).2 hbI) k
  rw [conj_zpow, mul_smul, mul_smul, (mem_fixingSubgroup_iff G).1 hk _ hx, smul_inv_smul]

/-- If `b` is the identity outside `I` and the translates `g ^ n • I` are pairwise disjoint, then
distinct conjugates of `b` by powers of `g` have disjoint supports. -/
theorem zpow_mul_mul_inv_smul_eq_self_or_zpow_mul_mul_inv_smul_eq_self
    (hbI : ∀ x ∉ I, b • x = x) (hgI : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ I, g ^ n • x ∉ I) {m n : ℤ}
    (hmn : m ≠ n) (x : α) :
    (g ^ m * b * (g ^ m)⁻¹) • x = x ∨ (g ^ n * b * (g ^ n)⁻¹) • x = x := by
  by_cases hx : (g ^ n)⁻¹ • x ∈ I
  · have hx' := inv_zpow_smul_notMem_of_inv_zpow_smul_mem hgI hmn hx
    exact .inl (by simpa using zpow_mul_mul_inv_zpow_smul_eq_self hbI m 1 hx')
  · exact .inr (by simpa using zpow_mul_mul_inv_zpow_smul_eq_self hbI n 1 hx)

end MulAction

/-- For a faithful action, if `b` is the identity outside `I` and the translates `g ^ n • I` are
pairwise disjoint, then `b` commutes with its conjugates by powers of `g`. -/
theorem FaithfulSMul.commute_zpow_mul_mul_inv [FaithfulSMul G α] (hbI : ∀ x ∉ I, b • x = x)
    (hgI : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ I, g ^ n • x ∉ I) (n : ℤ) :
    Commute b (g ^ n * b * (g ^ n)⁻¹) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  refine commute_of_smul_eq_self_or_smul_eq_self (α := α) fun x ↦ ?_
  simpa using MulAction.zpow_mul_mul_inv_smul_eq_self_or_zpow_mul_mul_inv_smul_eq_self (m := 0)
    hbI hgI hn.symm x
