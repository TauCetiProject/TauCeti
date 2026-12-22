/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-!
# Pointwise sums, iterated sumsets, reciprocals and affine reparametrizations of intervals

`Set.Icc_mul_Icc_of_semilatticeSup` and `Set.Icc_add_Icc_of_semilatticeSup` identify the
pointwise product and sum of two nonempty closed intervals with the interval obtained by
combining their endpoints.

`Set.nsmul_Icc_subset` bounds the `k`-fold sumset of `[a, b]` by `[k • a, k • b]`,
using only a preorder and monotonicity of addition on both sides.

In an ordered field, for `a < b` the affine reparametrization `s ↦ a + s (b - a)` maps `(0, 1)`
bijectively onto `(a, b)` (`Set.bijOn_add_mul_sub_Ioo`); it reindexes sums over the times of a
path on `[0, 1]` by the parameters of a segment.
`Set.Icc_subset_preimage_affine_iff` transports containment of a closed interval under a positive
affine map to containment of the interval between the transformed endpoints.

In a linearly ordered division ring, the reciprocals of a closed interval with positive endpoints
form the closed interval between the reciprocals of its endpoints, in reverse order
(`Set.image_inv_Icc_of_pos`), and the reciprocals of an unordered closed interval not containing
`0` form the unordered closed interval between the reciprocals of its endpoints
(`Set.image_inv_uIcc_of_notMem`). Mathlib's `Set.image_inv_Icc` is the ordered-group version.

`TauCeti.nsmul_inf_eq_zero_of_inf_eq_zero` shows that taking a natural multiple of one
of two disjoint positive elements preserves disjointness.
-/

public section

open scoped Pointwise Interval

namespace Set

/-- A closed interval lies in the preimage under a positive affine map exactly when the
interval between the transformed endpoints lies in the target set. -/
theorem Icc_subset_preimage_affine_iff {K : Type*} [DivisionSemiring K] [PartialOrder K]
    [PosMulReflectLT K] [IsOrderedCancelAddMonoid K] [ExistsAddOfLE K]
    {a : K} (ha : 0 < a) (b c d : K) (s : Set K) :
    Icc c d ⊆ (a * · + b) ⁻¹' s ↔ Icc (a * c + b) (a * d + b) ⊆ s := by
  rw [← image_subset_iff, image_affine_Icc ha]

/-- The `k`-fold sumset of a closed interval lies between the corresponding multiples of its
endpoints. -/
theorem nsmul_Icc_subset {A : Type*} [AddMonoid A] [Preorder A] [AddLeftMono A]
    [AddRightMono A] (a b : A) (k : ℕ) : k • Icc a b ⊆ Icc (k • a) (k • b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [succ_nsmul]
    exact (add_subset_add ih Subset.rfl).trans (Icc_add_Icc_subset _ _ _ _)

/-- In a linearly ordered division ring, the reciprocals of a closed interval with positive
endpoints form the closed interval between the reciprocals of its endpoints, in reverse order. -/
theorem image_inv_Icc_of_pos {K : Type*} [DivisionRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {a b : K} (ha : 0 < a) (hb : 0 < b) :
    Inv.inv '' Icc a b = Icc b⁻¹ a⁻¹ := by
  -- Both `x⁻¹ ∈ [a, b]` and `x ∈ [b⁻¹, a⁻¹]` force `0 < x`, where inversion reverses the order.
  rw [inv_involutive.image_eq_preimage_symm]
  ext x
  rcases lt_or_ge 0 x with hx | hx
  · simp only [mem_preimage, mem_Icc, le_inv_comm₀ ha hx, inv_le_comm₀ hx hb, and_comm]
  · exact iff_of_false (fun hx' ↦ ((inv_nonpos.2 hx).trans_lt ha).not_ge hx'.1)
      fun hx' ↦ ((inv_pos.2 hb).trans_le hx'.1).not_ge hx

/-- In a linearly ordered division ring, the reciprocals of an unordered closed interval not
containing `0` form the unordered closed interval between the reciprocals of its endpoints. -/
theorem image_inv_uIcc_of_notMem {K : Type*} [DivisionRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {a b : K} (h : (0 : K) ∉ [[a, b]]) :
    Inv.inv '' [[a, b]] = [[a⁻¹, b⁻¹]] := by
  wlog hab : a ≤ b generalizing a b
  · rw [uIcc_comm, this (uIcc_comm a b ▸ h) (le_of_not_ge hab), uIcc_comm]
  rw [uIcc_of_le hab] at h ⊢
  rcases lt_or_ge 0 a with ha | ha
  · rw [image_inv_Icc_of_pos ha (ha.trans_le hab), uIcc_of_ge (inv_anti₀ ha hab)]
  -- The negative case reflects through `0` to the positive one: inversion commutes with
  -- negation, `(-x)⁻¹ = -x⁻¹`.
  have hb : b < 0 := lt_of_not_ge fun hb ↦ h ⟨ha, hb⟩
  have hS : Icc a b = Neg.neg '' Icc (-b) (-a) := by rw [image_neg_Icc, neg_neg, neg_neg]
  rw [hS, image_comm fun x ↦ inv_neg (a := x),
    image_inv_Icc_of_pos (neg_pos.2 hb) (neg_pos.2 (hab.trans_lt hb)),
    ← uIcc_of_le (inv_anti₀ (neg_pos.2 hb) (neg_le_neg hab)), image_neg_uIcc]
  simp only [inv_neg, neg_neg]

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
  refine (Icc_mul_Icc_subset _ _ _ _).antisymm ?_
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

open Set in
/-- Taking a natural multiple of the first of two disjoint positive elements preserves
disjointness. -/
theorem TauCeti.nsmul_inf_eq_zero_of_inf_eq_zero {E : Type*}
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] {p q : E}
    (hpq : p ⊓ q = 0) (n : ℕ) : n • p ⊓ q = 0 := by
  have hp : 0 ≤ p := hpq.ge.trans inf_le_left
  have hq : 0 ≤ q := hpq.ge.trans inf_le_right
  induction n with
  | zero => rw [zero_nsmul, inf_eq_left.mpr hq]
  | succ n ih =>
    have hmem : (n + 1) • p ⊓ q ∈ Icc (0 : E) (n • p) + Icc 0 p := by
      rw [Icc_add_Icc_of_semilatticeSup (nsmul_nonneg hp n) hp, zero_add, ← succ_nsmul]
      exact ⟨le_inf (nsmul_nonneg hp _) hq, inf_le_left⟩
    obtain ⟨u, hu, v, hv, heq⟩ := Set.mem_add.1 hmem
    have huv : u + v ≤ q := heq.le.trans inf_le_right
    have huq := (le_add_of_nonneg_right hv.1).trans huv
    have hvq := (le_add_of_nonneg_left hu.1).trans huv
    have hu₀ := le_antisymm ((le_inf hu.2 huq).trans_eq ih) hu.1
    have hv₀ := le_antisymm ((le_inf hv.2 hvq).trans_eq hpq) hv.1
    rw [← heq, hu₀, hv₀, zero_add]
