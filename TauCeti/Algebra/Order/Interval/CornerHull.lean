/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import Mathlib.Order.Interval.Basic

/-!
# Corner hulls and the endpoint rules of interval arithmetic

For a binary operation `op` on a linear order and two nonempty closed intervals `X = [a, b]` and
`Y = [c, d]`, the *corner hull* `cornerHull op X Y` is the interval between the least and the
greatest of the four corner values `op a c`, `op a d`, `op b c` and `op b d`. It is what endpoint
arithmetic computes for the operation `op`.

The endpoint rules of interval arithmetic say that, in a linearly ordered field, the corner hull
of multiplication is exactly the set of products `x * y` with `x ∈ X` and `y ∈ Y`, for every sign
pattern of the endpoints, and that the corner hull of division is exactly the set of quotients
`x / y` as soon as `0 ∉ Y`. So interval products and quotients computed from the endpoints lose
nothing. Both rules are instances of one criterion: the corner hull of `op` is the image
`Set.image2 op X Y` when each partial map `(op · y)` and `(op x ·)` sends the interval onto the
closed interval between its values at the two endpoints.

Without the hypothesis `0 ∉ Y` the quotient rule fails: for `X = [1, 2]` and `Y = [-1, 1]` the
corner hull is `[-2, 2]`, while the quotients form `(-∞, -1] ∪ {0} ∪ [1, ∞)`, the `0` coming from
the junk value `x / 0 = 0`.

## Main definitions

* `TauCeti.cornerHull op X Y`: the interval between the least and the greatest corner value of
  `op` on `X` and `Y`.

## Main results

* `TauCeti.coe_cornerHull_eq_image2`: the corner hull of `op` is the set of values `op x y` when
  the partial maps of `op` send intervals onto intervals between their endpoint values.
* `TauCeti.coe_cornerHull_mul`: the interval product is the set of products.
* `TauCeti.coe_cornerHull_div`: if `0 ∉ Y`, the interval quotient is the set of quotients.

## References

* S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*,
  Acta Numerica 19 (2010), 287–449, equation (5.4), p. 310.
* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed., Birkhäuser, 2018,
  Definition 12.2 and equation (12.1), p. 454.
-/

public section

open Set
open scoped Interval

namespace TauCeti

section LinearOrder

variable {α : Type*} [LinearOrder α]

/-- The interval between the least and the greatest of the four corner values
`op X.fst Y.fst`, `op X.fst Y.snd`, `op X.snd Y.fst` and `op X.snd Y.snd` of a binary operation
`op` on two intervals `X` and `Y`. -/
def cornerHull (op : α → α → α) (X Y : NonemptyInterval α) : NonemptyInterval α :=
  ⟨(min (min (op X.fst Y.fst) (op X.fst Y.snd)) (min (op X.snd Y.fst) (op X.snd Y.snd)),
    max (max (op X.fst Y.fst) (op X.fst Y.snd)) (max (op X.snd Y.fst) (op X.snd Y.snd))),
    (min_le_left _ _).trans <| (min_le_left _ _).trans <|
      (le_max_left _ _).trans (le_max_left _ _)⟩

variable (op : α → α → α) (X Y : NonemptyInterval α)

/-- The lower endpoint of the corner hull is the least corner value. -/
@[simp]
theorem cornerHull_fst : (cornerHull op X Y).fst =
    min (min (op X.fst Y.fst) (op X.fst Y.snd)) (min (op X.snd Y.fst) (op X.snd Y.snd)) :=
  (rfl)

/-- The upper endpoint of the corner hull is the greatest corner value. -/
@[simp]
theorem cornerHull_snd : (cornerHull op X Y).snd =
    max (max (op X.fst Y.fst) (op X.fst Y.snd)) (max (op X.snd Y.fst) (op X.snd Y.snd)) :=
  (rfl)

/-- The corner hull, as a set, is the closed interval between the least and the greatest corner
value. -/
theorem coe_cornerHull : (cornerHull op X Y : Set α) =
    Icc (min (min (op X.fst Y.fst) (op X.fst Y.snd)) (min (op X.snd Y.fst) (op X.snd Y.snd)))
      (max (max (op X.fst Y.fst) (op X.fst Y.snd)) (max (op X.snd Y.fst) (op X.snd Y.snd))) :=
  (rfl)

/-- The corner hull of `op` on `X` and `Y` is the set of values `op x y`, `x ∈ X`, `y ∈ Y`, as soon
as for every `y ∈ Y` the map `(op · y)` sends `X` onto the closed interval between its values at
the endpoints of `X`, and for every `x ∈ X` the map `(op x ·)` sends `Y` onto the closed interval
between its values at the endpoints of `Y`. -/
theorem coe_cornerHull_eq_image2
    (h₁ : ∀ y ∈ Y, (op · y) '' X = [[op X.fst y, op X.snd y]])
    (h₂ : ∀ x ∈ X, (op x ·) '' Y = [[op x Y.fst, op x Y.snd]]) :
    (cornerHull op X Y : Set α) = image2 op X Y := by
  have hX₁ : X.fst ∈ X := NonemptyInterval.mem_def.2 ⟨le_rfl, X.fst_le_snd⟩
  have hX₂ : X.snd ∈ X := NonemptyInterval.mem_def.2 ⟨X.fst_le_snd, le_rfl⟩
  have hY₁ : Y.fst ∈ Y := NonemptyInterval.mem_def.2 ⟨le_rfl, Y.fst_le_snd⟩
  have hY₂ : Y.snd ∈ Y := NonemptyInterval.mem_def.2 ⟨Y.fst_le_snd, le_rfl⟩
  rw [coe_cornerHull]
  apply Subset.antisymm
  · -- Walk the boundary of the rectangle `X × Y` through the corners `(X.fst, Y.fst)`,
    -- `(X.snd, Y.fst)`, `(X.snd, Y.snd)` and `(X.fst, Y.snd)`: each edge is an image of a partial
    -- map, and the three closed intervals between consecutive corner values cover the hull.
    have edge₁ : [[op X.fst Y.fst, op X.snd Y.fst]] ⊆ image2 op X Y := by
      rw [← h₁ _ hY₁]
      exact image_subset_iff.2 fun x hx ↦ mem_image2_of_mem hx hY₁
    have edge₂ : [[op X.snd Y.fst, op X.snd Y.snd]] ⊆ image2 op X Y := by
      rw [← h₂ _ hX₂]
      exact image_subset_iff.2 fun y hy ↦ mem_image2_of_mem hX₂ hy
    have edge₃ : [[op X.snd Y.snd, op X.fst Y.snd]] ⊆ image2 op X Y := by
      rw [uIcc_comm, ← h₁ _ hY₂]
      exact image_subset_iff.2 fun x hx ↦ mem_image2_of_mem hx hY₂
    have hcover : ∀ p q r s : α, Icc (min (min p q) (min r s)) (max (max p q) (max r s)) ⊆
        [[p, r]] ∪ [[r, s]] ∪ [[s, q]] := by
      intro p q r s z
      simp only [mem_Icc, mem_union, mem_uIcc]
      grind
    exact (hcover _ _ _ _).trans (union_subset (union_subset edge₁ edge₂) edge₃)
  · -- Every value `op x y` lies between `op X.fst y` and `op X.snd y`, which lie between corner
    -- values.
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have hxy : op x y ∈ [[op X.fst y, op X.snd y]] := h₁ y hy ▸ mem_image_of_mem _ hx
    have hfst : op X.fst y ∈ [[op X.fst Y.fst, op X.fst Y.snd]] :=
      h₂ _ hX₁ ▸ mem_image_of_mem _ hy
    have hsnd : op X.snd y ∈ [[op X.snd Y.fst, op X.snd Y.snd]] :=
      h₂ _ hX₂ ▸ mem_image_of_mem _ hy
    rw [← Icc_min_max] at hxy hfst hsnd
    exact ⟨(min_le_min hfst.1 hsnd.1).trans hxy.1, hxy.2.trans (max_le_max hfst.2 hsnd.2)⟩

end LinearOrder

section LinearOrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Interval products.** The set of products `x * y` of two intervals is the interval between
the least and the greatest of the four corner products, for every sign pattern of the endpoints,
including intervals that contain `0`. -/
theorem coe_cornerHull_mul (X Y : NonemptyInterval K) :
    (cornerHull (· * ·) X Y : Set K) = image2 (· * ·) X Y := by
  refine coe_cornerHull_eq_image2 _ X Y (fun y _ ↦ ?_) fun x _ ↦ ?_
  · rw [NonemptyInterval.coe_def, ← uIcc_of_le X.fst_le_snd, image_mul_const_uIcc]
  · rw [NonemptyInterval.coe_def, ← uIcc_of_le Y.fst_le_snd, image_const_mul_uIcc]

/-- The reciprocals of a closed interval not containing `0` form the closed interval between the
reciprocals of its endpoints. -/
theorem image_inv_Icc_of_notMem {c d : K} (hcd : c ≤ d) (h : (0 : K) ∉ Icc c d) :
    Inv.inv '' Icc c d = [[c⁻¹, d⁻¹]] := by
  rcases lt_or_ge 0 c with hc | hc
  · have hd := hc.trans_le hcd
    rw [uIcc_of_ge (inv_anti₀ hc hcd)]
    ext z
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨inv_anti₀ (hc.trans_le hy.1) hy.2, inv_anti₀ hc hy.1⟩
    · have hz₀ : 0 < z := (inv_pos.2 hd).trans_le hz.1
      refine ⟨z⁻¹, ⟨?_, ?_⟩, inv_inv z⟩
      · exact (le_inv_comm₀ hc hz₀).2 hz.2
      · exact (inv_le_comm₀ hz₀ hd).2 hz.1
  · have hd : d < 0 := lt_of_not_ge fun hd ↦ h ⟨hc, hd⟩
    have hc' := hcd.trans_lt hd
    rw [uIcc_of_ge ((inv_le_inv_of_neg hd hc').2 hcd)]
    ext z
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨y, hy, rfl⟩
      have hy₀ := hy.2.trans_lt hd
      exact ⟨(inv_le_inv_of_neg hd hy₀).2 hy.2, (inv_le_inv_of_neg hy₀ hc').2 hy.1⟩
    · have hz₀ : z < 0 := hz.2.trans_lt (inv_lt_zero.2 hc')
      refine ⟨z⁻¹, ⟨?_, ?_⟩, inv_inv z⟩
      · exact (le_inv_of_neg hc' hz₀).2 hz.2
      · exact (inv_le_of_neg hz₀ hd).2 hz.1

/-- **Interval quotients.** If `0 ∉ Y`, the set of quotients `x / y` of two intervals is the
interval between the least and the greatest of the four corner quotients. -/
theorem coe_cornerHull_div (X Y : NonemptyInterval K) (hY : (0 : K) ∉ Y) :
    (cornerHull (· / ·) X Y : Set K) = image2 (· / ·) X Y := by
  refine coe_cornerHull_eq_image2 _ X Y (fun y _ ↦ ?_) fun x _ ↦ ?_
  · rw [NonemptyInterval.coe_def, ← uIcc_of_le X.fst_le_snd, image_div_const_uIcc]
  · have hY' : (0 : K) ∉ Icc Y.fst Y.snd := fun h ↦ hY (NonemptyInterval.mem_def.2 h)
    simp only [NonemptyInterval.coe_def, div_eq_mul_inv]
    rw [← image_const_mul_uIcc, ← image_inv_Icc_of_notMem Y.fst_le_snd hY', image_image]

end LinearOrderedField

end TauCeti
