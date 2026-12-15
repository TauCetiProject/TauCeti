/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Basic.Finite.Prod
import TauCeti.Data.Fintype.Lattice

/-!
# Unordered intervals

In a linear order, a point lies in the open unordered interval `Set.uIoo a b` exactly when it
lies strictly between `a` and `b` in one of the two orders of the endpoints. This is the
open-interval form of Mathlib's `Set.mem_uIcc`. A function that maps the unordered interval
`uIcc a b` into a set still does so after reflecting the argument about the midpoint
(`Set.MapsTo.comp_const_sub_uIcc`). The unordered intervals along a chain `a, b, c, d` of four
points together form the closed interval between the least and the greatest of the four
(`Set.uIcc_union_uIcc_union_uIcc`). In a densely ordered linear order, subintervals `uIoc s t`
of closed intervals with disjoint interiors are disjoint
(`Set.disjoint_uIoc_of_disjoint_Ioo`).

In a linearly ordered additive commutative group, sufficiently short closed intervals meet a
fixed finite set in at most one point. In particular, this holds eventually along any filter
on which the gaps between the endpoints shrink to zero
(`Set.Finite.eventually_subsingleton_inter_uIcc`).
-/

public section

open scoped Interval

namespace Set

variable {α : Type*} [LinearOrder α] {a b x : α}

/-- Membership in an open unordered interval is decidable by comparing with its endpoints. -/
instance decidableMemUIoo : Decidable (x ∈ uIoo a b) :=
  inferInstanceAs (Decidable (x ∈ Ioo (min a b) (max a b)))

/-- A point lies in the open unordered interval `uIoo a b` exactly when it lies strictly between
`a` and `b`, in either order. -/
theorem mem_uIoo : x ∈ uIoo a b ↔ a < x ∧ x < b ∨ b < x ∧ x < a := by
  simp [uIoo_eq_union]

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

section Finite

variable {K : Type*} [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K] {s : Set K}

/-- In a nontrivial linearly ordered additive commutative group, there is a positive length
below which every closed interval meets a given finite set in at most one point. -/
theorem Finite.exists_pos_forall_subsingleton_inter_uIcc [Nontrivial K] (hs : s.Finite) :
    ∃ δ > 0, ∀ {a b : K}, |a - b| < δ → (s ∩ uIcc a b).Subsingleton := by
  have := hs.to_subtype
  obtain ⟨δ, hδ, hsep⟩ := TauCeti.Finite.exists_pos_forall_le_of_pos
    (fun p : s × s ↦ |(p.1 : K) - p.2|)
  refine ⟨δ, hδ, fun {a b} hab x hx y hy ↦ ?_⟩
  rw [mem_inter_iff] at hx hy
  by_contra hxy
  have hle := hsep (⟨x, hx.1⟩, ⟨y, hy.1⟩) (abs_pos.mpr (sub_ne_zero.mpr hxy))
  rw [abs_sub_comm] at hab
  exact hab.not_ge (hle.trans (abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc hy.2 hx.2)))

/-- Along any filter where the gap between the endpoints shrinks to zero, the closed intervals
between them eventually meet a given finite set in at most one point. -/
theorem Finite.eventually_subsingleton_inter_uIcc {ι : Type*} {l : Filter ι} {a b : ι → K}
    (hs : s.Finite) (h : ∀ ε > 0, ∀ᶠ i in l, |a i - b i| < ε) :
    ∀ᶠ i in l, (s ∩ uIcc (a i) (b i)).Subsingleton := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · exact Filter.Eventually.of_forall fun _ ↦ subsingleton_of_subsingleton
  obtain ⟨δ, hδ, hsep⟩ := hs.exists_pos_forall_subsingleton_inter_uIcc
  exact (h δ hδ).mono fun _ hi ↦ hsep hi

end Finite

end Set
