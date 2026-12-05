/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-!
# Iterated sumsets and reciprocals of intervals

The `k`-fold sumset of an interval `[a, b]` is contained in `[k • a, k • b]`.
Only a preorder and monotonicity of addition on both sides are needed.

In a linearly ordered division ring, the reciprocals of an unordered closed interval not
containing `0` form the unordered closed interval between the reciprocals of its endpoints
(`Set.image_inv_uIcc_of_notMem`). Mathlib's `Set.image_inv_Icc` is the ordered-group version.
-/

public section

open scoped Pointwise Interval

namespace Set

/-- The `k`-fold sumset of a closed interval lies between the corresponding multiples of its
endpoints. -/
theorem nsmul_Icc_subset {A : Type*} [AddMonoid A] [Preorder A] [AddLeftMono A]
    [AddRightMono A] (a b : A) (k : ℕ) : k • Icc a b ⊆ Icc (k • a) (k • b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [succ_nsmul]
    exact (add_subset_add ih Subset.rfl).trans (Icc_add_Icc_subset _ _ _ _)

/-- In a linearly ordered division ring, the reciprocals of an unordered closed interval not
containing `0` form the unordered closed interval between the reciprocals of its endpoints. -/
theorem image_inv_uIcc_of_notMem {K : Type*} [DivisionRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {a b : K} (h : (0 : K) ∉ [[a, b]]) :
    Inv.inv '' [[a, b]] = [[a⁻¹, b⁻¹]] := by
  -- The positive case: both `x⁻¹ ∈ [a, b]` and `x ∈ [b⁻¹, a⁻¹]` force `0 < x`.
  have pos : ∀ {a b : K}, 0 < a → a ≤ b → Inv.inv '' Icc a b = [[a⁻¹, b⁻¹]] := by
    intro a b ha hab
    have hb := ha.trans_le hab
    rw [inv_involutive.image_eq_preimage_symm, uIcc_of_ge (inv_anti₀ ha hab)]
    ext x
    rcases lt_or_ge 0 x with hx | hx
    · simp only [mem_preimage, mem_Icc, le_inv_comm₀ ha hx, inv_le_comm₀ hx hb, and_comm]
    · exact iff_of_false (fun hx' ↦ ((inv_nonpos.2 hx).trans_lt ha).not_ge hx'.1)
        fun hx' ↦ ((inv_pos.2 hb).trans_le hx'.1).not_ge hx
  wlog hab : a ≤ b generalizing a b
  · rw [uIcc_comm, this (uIcc_comm a b ▸ h) (le_of_not_ge hab), uIcc_comm]
  rw [uIcc_of_le hab] at h ⊢
  rcases lt_or_ge 0 a with ha | ha
  · exact pos ha hab
  -- The negative case reflects through `0` to the positive one, as `(-x)⁻¹ = -x⁻¹`.
  have hb : b < 0 := lt_of_not_ge fun hb ↦ h ⟨ha, hb⟩
  have hS : Icc a b = Neg.neg '' Icc (-b) (-a) := by rw [image_neg_Icc, neg_neg, neg_neg]
  simp_rw [hS, image_image, inv_neg]
  rw [← image_image Neg.neg Inv.inv, pos (neg_pos.2 hb) (neg_le_neg hab), image_neg_uIcc,
    inv_neg, inv_neg, neg_neg, neg_neg, uIcc_comm]

end Set
