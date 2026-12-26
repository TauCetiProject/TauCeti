/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import Mathlib.Order.Interval.Set.Disjoint

/-!
# Unordered intervals

In a linear order, a point lies in the open unordered interval `Set.uIoo a b` exactly when it
lies strictly between `a` and `b` in one of the two orders of the endpoints. This is the
open-interval form of Mathlib's `Set.mem_uIcc`; in particular such a point lies below `a` exactly
when `b` does (`Set.lt_iff_lt_of_mem_uIoo`). A function that maps the unordered interval
`uIcc a b` into a set still does so after reflecting the argument about the midpoint
(`Set.MapsTo.comp_const_sub_uIcc`). The unordered intervals along a chain `a, b, c, d` of four
points together form the closed interval between the least and the greatest of the four
(`Set.uIcc_union_uIcc_union_uIcc`). In a densely ordered linear order, subintervals `uIoc s t`
of closed intervals with disjoint interiors are disjoint
(`Set.disjoint_uIoc_of_disjoint_Ioo`). In a linearly ordered field, inversion reverses the
order of positive numbers, so for positive `a` and `b` the reciprocal `x⁻¹` lies in
`uIoo a⁻¹ b⁻¹` exactly when `x` lies in `uIoo a b` (`Set.inv_mem_uIoo_inv_iff`). In a linearly
ordered additive group, two points at the same least distance from a point have no point of the
set strictly between them (`TauCeti.forall_notMem_uIoo_of_abs_sub_eq`). The symmetric
difference of two closed lower rays `Iic a` and `Iic b` is the unordered half-open interval
`Ι a b` (`TauCeti.Iic_symmDiff_Iic`).
-/

public section

open scoped Interval symmDiff

namespace Set

variable {α : Type*} [LinearOrder α] {a b x : α}

/-- Membership in an open unordered interval is decidable by comparing with its endpoints. -/
instance decidableMemUIoo : Decidable (x ∈ uIoo a b) :=
  decidable_of_iff (x ∈ Ioo (min a b) (max a b)) (by rw [Ioo_min_max])

/-- A point lies in the open unordered interval `uIoo a b` exactly when it lies strictly between
`a` and `b`, in either order. -/
theorem mem_uIoo : x ∈ uIoo a b ↔ a < x ∧ x < b ∨ b < x ∧ x < a := by
  simp [uIoo_eq_union]

/-- A point of the open unordered interval `uIoo a b` lies below `a` exactly when `b` does. -/
theorem lt_iff_lt_of_mem_uIoo (h : x ∈ uIoo a b) : x < a ↔ b < a := by
  rcases mem_uIoo.1 h with h | h
  · exact iff_of_false h.1.not_gt (h.1.trans h.2).not_gt
  · exact iff_of_true h.2 (h.1.trans h.2)

/-- The unordered intervals along a chain `a, b, c, d` of four points together form the closed
interval between the least and the greatest of the four. -/
theorem uIcc_union_uIcc_union_uIcc (a b c d : α) :
    [[a, b]] ∪ [[b, c]] ∪ [[c, d]] = Icc (min (min a b) (min c d)) (max (max a b) (max c d)) := by
  simp only [← Icc_min_max]
  rw [Icc_union_Icc' (by simp) (by simp), Icc_union_Icc' (by simp) (by simp)]
  congr 1 <;> grind

/-- Reflecting the argument of a function about the midpoint of `uIcc a b` carries `uIcc b a`
to the set that `uIcc a b` was mapped into. -/
theorem MapsTo.comp_const_sub_uIcc {α β : Type*} [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] {a b : α} {f : α → β} {s : Set β} (h : MapsTo f (uIcc a b) s) :
    MapsTo (fun t ↦ f (a + b - t)) (uIcc b a) s := fun t ht ↦ h (by
  have : t ∈ (fun x ↦ a + b - x) ⁻¹' uIcc a b := by
    simpa only [preimage_const_sub_uIcc, add_sub_cancel_left, add_sub_cancel_right] using ht
  exact this)

/-- Two unordered half-open subintervals of closed intervals with disjoint interiors are
disjoint in a densely ordered linear order. -/
theorem disjoint_uIoc_of_disjoint_Ioo [DenselyOrdered α] {c d c' d' s t s' t' : α}
    (hs : s ∈ Icc c d) (ht : t ∈ Icc c d) (hs' : s' ∈ Icc c' d') (ht' : t' ∈ Icc c' d')
    (h : Disjoint (Ioo c d) (Ioo c' d')) : Disjoint (uIoc s t) (uIoc s' t') := by
  rw [uIoc, uIoc, Ioc_disjoint_Ioc]
  exact (min_le_min (max_le hs.2 ht.2) (max_le hs'.2 ht'.2)).trans
    ((Ioo_disjoint_Ioo.1 h).trans (max_le_max (le_min hs.1 ht.1) (le_min hs'.1 ht'.1)))

/-- For positive `a` and `b`, the reciprocal `x⁻¹` lies strictly between `a⁻¹` and `b⁻¹` exactly
when `x` lies strictly between `a` and `b`. -/
theorem inv_mem_uIoo_inv_iff {K : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b x : K} (ha : 0 < a) (hb : 0 < b) : x⁻¹ ∈ uIoo a⁻¹ b⁻¹ ↔ x ∈ uIoo a b := by
  -- Both sides force `x` to be positive.
  have hpos {c d y : K} (hc : 0 < c) (hd : 0 < d) (h : y ∈ uIoo c d) : 0 < y :=
    (lt_min hc hd).trans h.1
  by_cases hx : 0 < x
  · simp only [mem_uIoo, inv_lt_inv₀ ha hx, inv_lt_inv₀ hx hb, inv_lt_inv₀ hb hx,
      inv_lt_inv₀ hx ha]
    tauto
  · exact iff_of_false (fun h => hx (inv_pos.1 (hpos (inv_pos.2 ha) (inv_pos.2 hb) h)))
      (fun h => hx (hpos ha hb h))

end Set

namespace TauCeti

/-- Two points at the same least distance from `x` have no point of the set strictly between
them. -/
theorem forall_notMem_uIoo_of_abs_sub_eq {α : Type*} [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] {S : Set α} {a b x : α}
    (ha : ∀ t ∈ S, |a - x| ≤ |t - x|) (heq : |b - x| = |a - x|) :
    ∀ z ∈ S, z ∉ Set.uIoo a b := by
  intro z hz hzab
  refine (ha z hz).not_gt ?_
  have closer {l r : α} (hl : |l - x| = |a - x|) (hr : |r - x| = |a - x|)
      (hzlr : z ∈ Set.Ioo l r) : |z - x| < |a - x| := by
    apply abs_sub_lt_iff.2
    constructor
    · exact (sub_lt_sub_right hzlr.2 x).trans_le ((le_abs_self _).trans_eq hr)
    · rw [← hl, abs_sub_comm l x]
      exact (sub_lt_sub_left hzlr.1 x).trans_le (le_abs_self _)
  rw [Set.uIoo_eq_union] at hzab
  exact hzab.elim (closer rfl heq) (closer heq rfl)

/-- The symmetric difference of two closed lower rays is the unordered half-open interval between
their endpoints. -/
@[simp] theorem Iic_symmDiff_Iic {α : Type*} [LinearOrder α] (a b : α) :
    Set.Iic a ∆ Set.Iic b = Ι a b := by
  ext x
  simp only [Set.mem_symmDiff, Set.mem_Iic, Set.mem_uIoc]
  grind

end TauCeti
