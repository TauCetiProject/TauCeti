/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.Group.Pointwise.Interval
public import TauCeti.Order.Interval.CornerHull

/-!
# The endpoint rules of interval arithmetic

The endpoint rules of interval arithmetic say that, in a linearly ordered field, the corner hull
`TauCeti.cornerHull (· * ·) X Y` of multiplication, the interval between the least and the
greatest of the four corner products, is exactly the set of products `x * y` with `x ∈ X` and
`y ∈ Y`, for every sign pattern of the endpoints, and that the corner hull of division is exactly
the set of quotients `x / y` as soon as `0 ∉ Y`. So interval products and quotients computed from
the endpoints lose nothing. Both rules are instances of the criterion
`TauCeti.coe_cornerHull_eq_image2`.

Without the hypothesis `0 ∉ Y` the quotient rule fails: for `X = [1, 2]` and `Y = [-1, 1]` the
corner hull is `[-2, 2]`, while the quotients form `(-∞, -1] ∪ {0} ∪ [1, ∞)`, the `0` coming from
the junk value `x / 0 = 0`.

The inclusion of products in the interval product holds much more generally: in every nonunital
nonassociative ring with a linear order in which addition is ordered and multiplication on the left
by a nonnegative element is monotone (`PosMulMono`). Neither a unit, associativity, strictness nor
division is needed, since multiplication by a fixed element on either side is then monotone or
antitone. Outside fields the inclusion can be strict: over `ℤ`, the corner hull for `[2, 3]` and
`[2, 3]` is `[4, 9]`, while the products are `4`, `6` and `9`.

## Main results

* `TauCeti.mul_mem_cornerHull`: in a nonunital nonassociative ring with a linear order, ordered
  addition and `PosMulMono`, if `a ∈ X` and `b ∈ Y`, then `a * b` lies in the interval product of
  `X` and `Y`.
* `TauCeti.cornerHull_mul_mono`: under the same hypotheses on the ring, if `X ≤ X'` and `Y ≤ Y'`,
  then the interval product of `X` and `Y` is contained in that of `X'` and `Y'`.
* `NonemptyInterval.coe_cornerHull_mul`: in a linearly ordered field, the interval product is the
  set of products.
* `NonemptyInterval.coe_cornerHull_div`: if `0 ∉ Y`, the interval quotient is the set of
  quotients.

## References

* S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*,
  Acta Numerica 19 (2010), 287–449, equation (5.4), p. 310.
* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed., Birkhäuser, 2018,
  Definition 12.2 and equation (12.1), p. 454.
-/

public section

open Set TauCeti
open scoped Interval

namespace TauCeti

/-- In a nonunital nonassociative ring with a linear order in which addition is ordered and left
multiplication by a nonnegative element is monotone, the product of elements of two intervals
belongs to their interval product. -/
theorem mul_mem_cornerHull {α : Type*} [NonUnitalNonAssocRing α] [LinearOrder α]
    [IsOrderedAddMonoid α] [PosMulMono α] {a b : α} {X Y : NonemptyInterval α}
    (ha : a ∈ X) (hb : b ∈ Y) : a * b ∈ cornerHull (· * ·) X Y := by
  -- Multiplication by a fixed element on either side is monotone or antitone, so it maps an
  -- interval into the interval between the images of its endpoints. A nonpositive left factor is
  -- negated; on the right, the product of a difference with the factor is compared to zero.
  have hleft (x : α) : Monotone (x * ·) ∨ Antitone (x * ·) := by
    refine (le_total 0 x).imp (fun hx _ _ h ↦ mul_le_mul_of_nonneg_left h hx) fun hx _ _ h ↦ ?_
    simpa only [neg_mul, neg_le_neg_iff] using mul_le_mul_of_nonneg_left h (neg_nonneg.2 hx)
  have hright (y : α) : Monotone (· * y) ∨ Antitone (· * y) := by
    refine (le_total 0 y).imp (fun hy _ _ h ↦ sub_nonneg.1 ?_) fun hy _ _ h ↦ sub_nonneg.1 ?_
    · simpa only [sub_mul] using mul_nonneg (sub_nonneg.2 h) hy
    · simpa only [mul_neg, sub_mul, neg_sub] using mul_nonneg (sub_nonneg.2 h) (neg_nonneg.2 hy)
  have hmap {f : α → α} (hf : Monotone f ∨ Antitone f) (Z : NonemptyInterval α) :
      f '' (Z : Set α) ⊆ [[f Z.fst, f Z.snd]] := by
    rw [NonemptyInterval.coe_def, ← uIcc_of_le Z.fst_le_snd]
    exact hf.elim Monotone.image_uIcc_subset Antitone.image_uIcc_subset
  exact SetLike.mem_coe.mp <| image2_subset_cornerHull _ X Y (fun y _ ↦ hmap (hright y) X)
    (hmap (hleft X.fst) Y) (hmap (hleft X.snd) Y)
    (mem_image2_of_mem (SetLike.mem_coe.mpr ha) (SetLike.mem_coe.mpr hb))

/-- In a nonunital nonassociative ring with a linear order in which addition is ordered and left
multiplication by a nonnegative element is monotone, the interval product is monotone: if `X` is
contained in `X'` and `Y` in `Y'`, then the interval product of `X` and `Y` is contained in that of
`X'` and `Y'`. -/
theorem cornerHull_mul_mono {α : Type*} [NonUnitalNonAssocRing α] [LinearOrder α]
    [IsOrderedAddMonoid α] [PosMulMono α] {X X' Y Y' : NonemptyInterval α}
    (hX : X ≤ X') (hY : Y ≤ Y') : cornerHull (· * ·) X Y ≤ cornerHull (· * ·) X' Y' := by
  have hmem {Z Z' : NonemptyInterval α} (h : Z ≤ Z') : Z.fst ∈ Z' ∧ Z.snd ∈ Z' := by
    obtain ⟨hfst, hsnd⟩ := NonemptyInterval.le_def.mp h
    exact ⟨NonemptyInterval.mem_def.mpr ⟨hfst, Z.fst_le_snd.trans hsnd⟩,
      NonemptyInterval.mem_def.mpr ⟨hfst.trans Z.fst_le_snd, hsnd⟩⟩
  obtain ⟨hX₁, hX₂⟩ := hmem hX
  obtain ⟨hY₁, hY₂⟩ := hmem hY
  exact (cornerHull_le_iff _ _ _).mpr ⟨mul_mem_cornerHull hX₁ hY₁, mul_mem_cornerHull hX₂ hY₁,
    mul_mem_cornerHull hX₂ hY₂, mul_mem_cornerHull hX₁ hY₂⟩

end TauCeti

namespace NonemptyInterval

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Interval products.** The set of products `x * y` of two intervals is the interval between
the least and the greatest of the four corner products, for every sign pattern of the endpoints,
including intervals that contain `0`. -/
theorem coe_cornerHull_mul (X Y : NonemptyInterval K) :
    (cornerHull (· * ·) X Y : Set K) = image2 (· * ·) (X : Set K) Y := by
  refine coe_cornerHull_eq_image2 _ X Y (fun y _ ↦ ?_) fun x _ ↦ ?_
  · rw [← uIcc_of_le X.fst_le_snd, image_mul_const_uIcc]
  · rw [← uIcc_of_le Y.fst_le_snd, image_const_mul_uIcc]

/-- **Interval quotients.** If `0 ∉ Y`, the set of quotients `x / y` of two intervals is the
interval between the least and the greatest of the four corner quotients. -/
theorem coe_cornerHull_div (X Y : NonemptyInterval K) (hY : (0 : K) ∉ Y) :
    (cornerHull (· / ·) X Y : Set K) = image2 (· / ·) (X : Set K) Y := by
  refine coe_cornerHull_eq_image2 _ X Y (fun y _ ↦ ?_) fun x _ ↦ ?_
  · rw [← uIcc_of_le X.fst_le_snd, image_div_const_uIcc]
  · rw [← SetLike.mem_coe, coe_def, ← uIcc_of_le Y.fst_le_snd] at hY
    simp only [div_eq_mul_inv]
    rw [← image_const_mul_uIcc, ← image_inv_uIcc_of_notMem hY, ← uIcc_of_le Y.fst_le_snd,
      image_image]

end NonemptyInterval
