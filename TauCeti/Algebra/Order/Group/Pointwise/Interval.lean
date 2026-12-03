/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-!
# Iterated sumsets and affine reparametrizations of intervals

The `k`-fold sumset of an interval `[a, b]` is contained in `[k • a, k • b]`.
Only a preorder and monotonicity of addition on both sides are needed.

In an ordered field, for `a < b` the affine reparametrization `s ↦ a + s (b - a)` maps `(0, 1)`
bijectively onto `(a, b)` (`Set.bijOn_add_mul_sub_Ioo`); it reindexes sums over the times of a
path on `[0, 1]` by the parameters of a segment.
-/

public section

open scoped Pointwise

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

/-- For `a < b`, the affine reparametrization `s ↦ a + s (b - a)` maps `(0, 1)` bijectively onto
`(a, b)`. -/
theorem bijOn_add_mul_sub_Ioo {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b : K} (hab : a < b) : BijOn (fun s : K ↦ a + s * (b - a)) (Ioo 0 1) (Ioo a b) := by
  have hd : 0 < b - a := sub_pos.2 hab
  have hf : (fun s : K ↦ a + s * (b - a)) = ((b - a) * · + a) :=
    funext fun s ↦ by rw [add_comm, mul_comm]
  have h := (((add_left_injective a).comp (mul_right_injective₀ hd.ne')).injOn
    (s := Ioo (0 : K) 1)).bijOn_image
  rw [hf]
  rwa [Function.comp_def, image_affine_Ioo hd, mul_zero, zero_add, mul_one, sub_add_cancel] at h

end Set
