/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-!
# Pointwise sums, iterated sumsets and affine reparametrizations of intervals

`Set.Icc_mul_Icc_of_semilatticeSup` and `Set.Icc_add_Icc_of_semilatticeSup` identify the
pointwise product and sum of two nonempty closed intervals with the interval obtained by
combining their endpoints.

`Set.nsmul_Icc_subset` bounds the `k`-fold sumset of `[a, b]` by `[k • a, k • b]`,
using only a preorder and monotonicity of addition on both sides.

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

/-- In a cancellative ordered commutative monoid with suprema and quotients of
comparable elements, the pointwise product of two nonempty closed intervals is the
closed interval with the products of the corresponding endpoints. -/
@[to_additive /-- In a cancellative ordered additive commutative monoid with suprema and
differences of comparable elements, the pointwise sum of two nonempty closed intervals
is the closed interval with the sums of the corresponding endpoints. -/]
theorem Icc_mul_Icc_of_semilatticeSup {α : Type*} [CommMonoid α] [SemilatticeSup α]
    [IsOrderedCancelMonoid α] [ExistsMulOfLE α] {a b c d : α} (hab : a ≤ b) (hcd : c ≤ d) :
    Icc a b * Icc c d = Icc (a * c) (b * d) := by
  refine (Icc_mul_Icc_subset' _ _ _ _).antisymm ?_
  intro z ⟨hz₁, hz₂⟩
  obtain ⟨u, hu, rfl⟩ := exists_one_le_mul_of_le hab
  obtain ⟨v, hv, rfl⟩ := exists_one_le_mul_of_le hcd
  obtain ⟨t, ht₀, rfl⟩ := exists_one_le_mul_of_le hz₁
  have ht : t ≤ u * v := (mul_le_mul_iff_left (a * c)).mp (calc
    (a * c) * t ≤ (a * u) * (c * v) := hz₂
    _ = (a * c) * (u * v) := by ac_rfl)
  -- Assign the excess of `t ⊔ u` over `u` to the second interval.
  obtain ⟨q, hq₀, hq⟩ := exists_one_le_mul_of_le (le_sup_right : u ≤ t ⊔ u)
  have hqv : q ≤ v :=
    (mul_le_mul_iff_left u).mp (hq ▸ sup_le ht (le_mul_of_one_le_right' hv))
  have hqt : q ≤ t := (mul_le_mul_iff_left u).mp
    (hq ▸ sup_le (le_mul_of_one_le_left' hu) (le_mul_of_one_le_right' ht₀))
  obtain ⟨r, hr₀, hr⟩ := exists_one_le_mul_of_le hqt
  have hru : r ≤ u := (mul_le_mul_iff_left q).mp (calc
    q * r = t := hr
    _ ≤ t ⊔ u := le_sup_left
    _ = q * u := hq.symm.trans (mul_comm u q))
  exact Set.mem_mul.mpr
    ⟨a * r, ⟨le_mul_of_one_le_right' hr₀, mul_le_mul_right hru _⟩,
      c * q, ⟨le_mul_of_one_le_right' hq₀, mul_le_mul_right hqv _⟩, by
        rw [← hr]
        ac_rfl⟩

end Set
