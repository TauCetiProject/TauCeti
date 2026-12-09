/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Basic
public import TauCeti.Order.Interval.Set.UnorderedInterval

/-!
# Corner hulls of binary operations on intervals

For a binary operation `op : α → β → γ` and two nonempty closed intervals `X = [a, b]` and
`Y = [c, d]`, the *corner hull* `cornerHull op X Y` is the least interval containing the four
corner values `op a c`, `op b c`, `op b d` and `op a d`. It is what endpoint arithmetic computes
for the operation `op`.

The corner hull of `op` is exactly the image `Set.image2 op X Y` as soon as each partial map
`(op · y)` and `(op x ·)` sends the interval onto the closed interval between its values at the
two endpoints. The two inclusions hold under weaker, separate hypotheses: every value lies in the
corner hull when the partial maps send intervals into the intervals between their endpoint values,
and the corner hull consists of values when three edges of the rectangle `X × Y` are sent onto the
intervals between their corner values.

## Main definitions

* `TauCeti.cornerHull op X Y`: the least interval containing the four corner values of `op` on
  `X` and `Y`.

## Main results

* `TauCeti.cornerHull_le_iff`: the corner hull is contained in an interval exactly when the four
  corner values are.
* `TauCeti.cornerHull_pure_pure`: the corner hull of `op` on the point intervals of `a` and `b` is
  the point interval of `op a b`.
* `TauCeti.image2_subset_cornerHull`, `TauCeti.cornerHull_subset_image2`: the two inclusions
  between the corner hull and the set of values `op x y`.
* `TauCeti.coe_cornerHull_eq_image2`: the corner hull of `op` is the set of values `op x y` when
  the partial maps of `op` send intervals onto intervals between their endpoint values.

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

variable {α β γ : Type*}

section Lattice

variable [LE α] [LE β] [Lattice γ]

/-- The least interval containing the four corner values `op X.fst Y.fst`, `op X.snd Y.fst`,
`op X.snd Y.snd` and `op X.fst Y.snd` of a binary operation `op` on two intervals `X` and `Y`,
listed along the boundary of the rectangle `X × Y`. -/
def cornerHull (op : α → β → γ) (X : NonemptyInterval α) (Y : NonemptyInterval β) :
    NonemptyInterval γ :=
  .pure (op X.fst Y.fst) ⊔ .pure (op X.snd Y.fst) ⊔
    (.pure (op X.snd Y.snd) ⊔ .pure (op X.fst Y.snd))

variable (op : α → β → γ) (X : NonemptyInterval α) (Y : NonemptyInterval β)

/-- The lower endpoint of the corner hull is the infimum of the corner values. -/
@[simp]
theorem cornerHull_fst : (cornerHull op X Y).fst =
    op X.fst Y.fst ⊓ op X.snd Y.fst ⊓ (op X.snd Y.snd ⊓ op X.fst Y.snd) := by
  simp [cornerHull]

/-- The upper endpoint of the corner hull is the supremum of the corner values. -/
@[simp]
theorem cornerHull_snd : (cornerHull op X Y).snd =
    op X.fst Y.fst ⊔ op X.snd Y.fst ⊔ (op X.snd Y.snd ⊔ op X.fst Y.snd) := by
  simp [cornerHull]

/-- A point lies in the corner hull exactly when it lies between the infimum and the supremum of
the corner values. -/
@[simp]
theorem mem_cornerHull_iff {z : γ} : z ∈ cornerHull op X Y ↔
    op X.fst Y.fst ⊓ op X.snd Y.fst ⊓ (op X.snd Y.snd ⊓ op X.fst Y.snd) ≤ z ∧
      z ≤ op X.fst Y.fst ⊔ op X.snd Y.fst ⊔ (op X.snd Y.snd ⊔ op X.fst Y.snd) := by
  rw [NonemptyInterval.mem_def, cornerHull_fst, cornerHull_snd]

/-- The corner hull is the least interval containing the four corner values: it is contained in
an interval `Z` exactly when all four corner values lie in `Z`. -/
theorem cornerHull_le_iff {Z : NonemptyInterval γ} : cornerHull op X Y ≤ Z ↔
    op X.fst Y.fst ∈ Z ∧ op X.snd Y.fst ∈ Z ∧ op X.snd Y.snd ∈ Z ∧ op X.fst Y.snd ∈ Z := by
  simp only [NonemptyInterval.le_def, NonemptyInterval.mem_def, cornerHull_fst, cornerHull_snd,
    le_inf_iff, sup_le_iff]
  tauto

end Lattice

section Preorder

variable [Preorder α] [Preorder β]

section Lattice

variable [Lattice γ] (op : α → β → γ) (X : NonemptyInterval α) (Y : NonemptyInterval β)

/-- Every value `op x y`, `x ∈ X`, `y ∈ Y`, lies in the corner hull as soon as for every `y ∈ Y`
the map `(op · y)` sends `X` into the closed interval between its values at the endpoints of `X`,
and the maps `(op X.fst ·)` and `(op X.snd ·)` send `Y` into the closed intervals between their
values at the endpoints of `Y`. -/
theorem image2_subset_cornerHull
    (h : ∀ y ∈ Y, (op · y) '' (X : Set α) ⊆ [[op X.fst y, op X.snd y]])
    (hfst : (op X.fst ·) '' (Y : Set β) ⊆ [[op X.fst Y.fst, op X.fst Y.snd]])
    (hsnd : (op X.snd ·) '' (Y : Set β) ⊆ [[op X.snd Y.fst, op X.snd Y.snd]]) :
    image2 op (X : Set α) Y ⊆ cornerHull op X Y := by
  -- Every value `op x y` lies between `op X.fst y` and `op X.snd y`, which lie between corner
  -- values.
  refine image2_subset_iff.2 fun x hx y hy ↦ ?_
  have hxy := mem_Icc.1 (h y hy (mem_image_of_mem _ hx))
  have h₁ := mem_Icc.1 (hfst (mem_image_of_mem _ hy))
  have h₂ := mem_Icc.1 (hsnd (mem_image_of_mem _ hy))
  rw [SetLike.mem_coe, mem_cornerHull_iff]
  refine ⟨le_trans ?_ ((inf_le_inf h₁.1 h₂.1).trans hxy.1),
    hxy.2.trans ((sup_le_sup h₁.2 h₂.2).trans ?_)⟩ <;> exact le_of_eq (by ac_rfl)

/-- The corner hull of `op` on two point intervals is the point interval of the value of `op`. -/
@[simp]
theorem cornerHull_pure_pure (a : α) (b : β) :
    cornerHull op (NonemptyInterval.pure a) (NonemptyInterval.pure b) =
      NonemptyInterval.pure (op a b) := by
  ext <;> simp

end Lattice

section LinearOrder

variable [LinearOrder γ] (op : α → β → γ) (X : NonemptyInterval α) (Y : NonemptyInterval β)

/-- The corner hull consists of values `op x y`, `x ∈ X`, `y ∈ Y`, as soon as three edges of the
rectangle `X × Y` are sent onto the closed intervals between their corner values: the edge
`X × {Y.fst}` by `(op · Y.fst)`, the edge `{X.snd} × Y` by `(op X.snd ·)` and the edge
`X × {Y.snd}` by `(op · Y.snd)`. -/
theorem cornerHull_subset_image2
    (h₁ : [[op X.fst Y.fst, op X.snd Y.fst]] ⊆ (op · Y.fst) '' (X : Set α))
    (h₂ : [[op X.snd Y.fst, op X.snd Y.snd]] ⊆ (op X.snd ·) '' (Y : Set β))
    (h₃ : [[op X.snd Y.snd, op X.fst Y.snd]] ⊆ (op · Y.snd) '' (X : Set α)) :
    (cornerHull op X Y : Set γ) ⊆ image2 op (X : Set α) Y := by
  -- Walk the boundary of the rectangle `X × Y` through the corners `(X.fst, Y.fst)`,
  -- `(X.snd, Y.fst)`, `(X.snd, Y.snd)` and `(X.fst, Y.snd)`: the closed intervals between
  -- consecutive corner values cover the hull, and each is contained in the image of an edge.
  have hY₁ : Y.fst ∈ Y := NonemptyInterval.mem_def.2 ⟨le_rfl, Y.fst_le_snd⟩
  have hY₂ : Y.snd ∈ Y := NonemptyInterval.mem_def.2 ⟨Y.fst_le_snd, le_rfl⟩
  have hX₂ : X.snd ∈ X := NonemptyInterval.mem_def.2 ⟨X.fst_le_snd, le_rfl⟩
  rw [NonemptyInterval.coe_def (cornerHull op X Y), cornerHull_fst, cornerHull_snd]
  refine (uIcc_union_uIcc_union_uIcc _ _ _ _).ge.trans ?_
  exact union_subset (union_subset (h₁.trans (image_subset_image2_left hY₁))
    (h₂.trans (image_subset_image2_right hX₂))) (h₃.trans (image_subset_image2_left hY₂))

/-- The corner hull of `op` on `X` and `Y` is the set of values `op x y`, `x ∈ X`, `y ∈ Y`, as soon
as for every `y ∈ Y` the map `(op · y)` sends `X` onto the closed interval between its values at
the endpoints of `X`, and for every `x ∈ X` the map `(op x ·)` sends `Y` onto the closed interval
between its values at the endpoints of `Y`. -/
theorem coe_cornerHull_eq_image2
    (h₁ : ∀ y ∈ Y, (op · y) '' (X : Set α) = [[op X.fst y, op X.snd y]])
    (h₂ : ∀ x ∈ X, (op x ·) '' (Y : Set β) = [[op x Y.fst, op x Y.snd]]) :
    (cornerHull op X Y : Set γ) = image2 op (X : Set α) Y := by
  have hX₁ : X.fst ∈ X := NonemptyInterval.mem_def.2 ⟨le_rfl, X.fst_le_snd⟩
  have hX₂ : X.snd ∈ X := NonemptyInterval.mem_def.2 ⟨X.fst_le_snd, le_rfl⟩
  have hY₁ : Y.fst ∈ Y := NonemptyInterval.mem_def.2 ⟨le_rfl, Y.fst_le_snd⟩
  have hY₂ : Y.snd ∈ Y := NonemptyInterval.mem_def.2 ⟨Y.fst_le_snd, le_rfl⟩
  refine (cornerHull_subset_image2 op X Y (h₁ _ hY₁).ge (h₂ _ hX₂).ge ?_).antisymm
    (image2_subset_cornerHull op X Y (fun y hy ↦ (h₁ y hy).le) (h₂ _ hX₁).le (h₂ _ hX₂).le)
  rw [uIcc_comm, h₁ _ hY₂]

end LinearOrder

end Preorder

end TauCeti
