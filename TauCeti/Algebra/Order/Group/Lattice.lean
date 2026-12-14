/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Abs

/-!
# Inequalities in lattice-ordered additive groups

Taking the infimum with a fixed nonnegative element is subadditive on the positive cone.
This inequality gives disjointness of finite sums whose terms are crosswise disjoint.
-/

public section

/-- Taking the infimum with a nonnegative element is subadditive on nonnegative elements. -/
theorem TauCeti.add_inf_le_inf_add_inf_of_nonneg {E : Type*}
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] {a b c : E}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b) ⊓ c ≤ a ⊓ c + b ⊓ c := by
  rw [inf_add, add_inf, add_inf]
  refine le_inf (le_inf ?_ ?_) (le_inf ?_ ?_)
  · exact inf_le_left
  · calc (a + b) ⊓ c ≤ c := inf_le_right
      _ ≤ a + c := le_add_of_nonneg_left ha
  · calc (a + b) ⊓ c ≤ c := inf_le_right
      _ ≤ c + b := le_add_of_nonneg_right hb
  · calc (a + b) ⊓ c ≤ c := inf_le_right
      _ ≤ c + c := le_add_of_nonneg_left hc

/-- The absolute value of a monotone additive map is bounded by its value at the absolute value. -/
theorem TauCeti.abs_apply_le_apply_abs {E A F : Type*}
    [AddCommGroup E] [Lattice E] [AddCommGroup A] [Lattice A]
    [FunLike F E A] [AddMonoidHomClass F E A] (f : F) (hf : Monotone f) (x : E) :
    |f x| ≤ f |x| :=
  sup_le (hf (le_abs_self x)) (by simpa only [map_neg] using hf (neg_le_abs x))
