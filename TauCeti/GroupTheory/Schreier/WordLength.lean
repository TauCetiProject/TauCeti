/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Length in Schreier rewriting

Start at a representative `g ∈ W` of a left coset of `U`. Multiply on the left by letters
in `B`. If every coset reached in at most `n` steps has a representative in `W`, each word
of length `n` gives a product of exactly `n` corrections in `U`. Each correction has the
form `z⁻¹ * b * y`, where `y` and `z` represent successive cosets and `b ∈ B`.

This local form of Schreier rewriting allows several representatives of a coset.
It requires no representatives outside the part reached by the words.
-/

public section

open Set
open scoped Pointwise

namespace Subgroup

/-- A word of length `n` can be brought back to `W` with one subgroup factor per letter,
provided that `W` meets each coset reached along the way. -/
theorem exists_mul_inv_mem_of_pow_subset_mul {G : Type*} [Group G] (U : Subgroup G)
    {B W : Set G} {g : G} (hg : g ∈ W) {n : ℕ}
    (h : ∀ k < n, ∀ u ∈ B ^ (k + 1), u * g ∈ W * (U : Set G))
    {u : G} (hu : u ∈ B ^ n) :
    ∃ v ∈ (U.subtype ⁻¹' (W⁻¹ * B * W)) ^ n, u * g * (v : G)⁻¹ ∈ W := by
  induction n generalizing u with
  | zero =>
    rw [pow_zero, Set.mem_one] at hu
    exact ⟨1, by simp, by simpa [hu] using hg⟩
  | succ n ih =>
    obtain ⟨z, hz, b, hb, he⟩ := h n (Nat.lt_succ_self n) u hu
    rw [pow_succ'] at hu
    obtain ⟨a, ha, w, hw, rfl⟩ := hu
    obtain ⟨v, hv, hy⟩ := ih (fun k hk ↦ h k (Nat.lt_succ_of_lt hk)) hw
    let v' : U := ⟨b, hb⟩
    have he' : z * (v' : G) = a * w * g := he
    refine ⟨v', ?_, by rw [← he', mul_inv_cancel_right]; exact hz⟩
    have hstep : v' * v⁻¹ ∈ U.subtype ⁻¹' (W⁻¹ * B * W) := by
      refine ⟨_, mul_mem_mul (inv_mem_inv.mpr hz) ha, _, hy, ?_⟩
      simpa only [Subgroup.subtype_apply, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc] using
        congrArg (fun x : G ↦ x * (v : G)⁻¹) (inv_mul_eq_iff_eq_mul.mpr he'.symm)
    rw [pow_succ']
    exact ⟨_, hstep, _, hv, inv_mul_cancel_right v' v⟩

end Subgroup
