/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.PerfectMatching

/-!
# Crossings of a perfect matching of a linear order

Draw the points of a finite linear order on a line and each arc `{x, f x}` of a perfect matching
`f` as a half circle above it. Two arcs `{x, f x}` and `{y, f y}` cross exactly when their
endpoints interleave, `x < y < f x < f y` after naming them suitably, so the number of crossing
pairs of arcs is the number of pairs `(x, y)` with `x < y < f x < f y`. The parity of this number
is the sign attached to a perfect matching in the Pfaffian of a matrix.

This file defines that count, shows that it is invariant under relabelling along an order
isomorphism, and computes how it changes when the arc at the least point is removed: the arc
`{a, b}` with `a` least is crossed by exactly the arcs joining a point strictly between `a` and
`b` to a point beyond `b`, and modulo `2` there are as many of these as points strictly between
`a` and `b`. This is the combinatorial step behind the expansion of a Pfaffian along its first
row.

## Main definitions

* `Equiv.Perm.matchingCrossings f`: the number of pairs `(x, y)` with `x < y < f x < f y`.

## Main results

* `Equiv.Perm.matchingCrossings_permCongr`: relabelling along an order isomorphism preserves the
  count.
* `TauCeti.PerfectMatching.matchingCrossings_eq_add_restrict`: removing the arc at the least
  point subtracts the number of arcs crossing it.
* `TauCeti.PerfectMatching.even_matchingCrossings_iff`: modulo `2`, the arc `{a, b}` at the least
  point `a` contributes the number of points strictly between `a` and `b`.

## References

* H. E. Haber, *Notes on antisymmetric matrices and the pfaffian*, §2, where the sign of a term of
  the Pfaffian is read off from the crossings of the corresponding matching.
-/

public section

open Finset

namespace Equiv.Perm

variable {α β : Type*} [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β]

/-- The number of pairs `(x, y)` with `x < y < f x < f y`. For a perfect matching `f`, drawn as
arcs above a line in the order of `α`, this is the number of pairs of arcs that cross. -/
def matchingCrossings (f : Equiv.Perm α) : ℕ :=
  #{p : α × α | p.1 < p.2 ∧ p.2 < f p.1 ∧ f p.1 < f p.2}

/-- The number of crossings is the cardinality of the set of pairs `(x, y)` with
`x < y < f x < f y`. -/
theorem matchingCrossings_def (f : Equiv.Perm α) :
    f.matchingCrossings = #{p : α × α | p.1 < p.2 ∧ p.2 < f p.1 ∧ f p.1 < f p.2} := (rfl)

/-- Relabelling along an order isomorphism preserves the number of crossings. -/
@[simp]
theorem matchingCrossings_permCongr (e : α ≃o β) (f : Equiv.Perm α) :
    (e.toEquiv.permCongr f).matchingCrossings = f.matchingCrossings := by
  simp only [matchingCrossings_def]
  refine card_nbij' (fun p ↦ (e.symm p.1, e.symm p.2)) (fun p ↦ (e p.1, e p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simpa [permCongr_apply, OrderIso.lt_symm_apply, OrderIso.symm_apply_lt] using hp
  · intro p hp
    simpa [permCongr_apply, OrderIso.lt_symm_apply, OrderIso.symm_apply_lt] using hp
  · intro p _
    simp
  · intro p _
    simp

end Equiv.Perm

namespace TauCeti.PerfectMatching

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- **Removing the arc at the least point.** If `a` is the least point and `D` joins it to `b`,
the crossings of `D` are those of the matching induced on the complement of `{a, b}`, together
with one for each arc crossing `{a, b}`, that is each arc from a point strictly between `a` and
`b` to a point beyond `b`. -/
theorem matchingCrossings_eq_add_restrict (D : PerfectMatching α) {a b : α} (ha : IsBot a)
    (hab : D.val a = b) :
    D.val.matchingCrossings =
      #{y | a < y ∧ y < b ∧ b < D.val y} + (D.restrict hab).val.matchingCrossings := by
  have hba : D.val b = a := D.apply_eq_of_apply_eq hab
  rw [Equiv.Perm.matchingCrossings_def, Equiv.Perm.matchingCrossings_def,
    ← card_filter_add_card_filter_not (fun p : α × α ↦ p.1 = a), filter_filter,
    filter_filter]
  congr 1
  · -- The crossings involving `a` are the pairs `(a, y)` with `y` on an arc crossing `{a, b}`.
    refine card_nbij' Prod.snd (fun y ↦ (a, y)) ?_ ?_ ?_ ?_
    · rintro ⟨x, y⟩ h
      simp only [mem_coe, mem_filter, mem_univ, true_and] at h ⊢
      obtain ⟨⟨hxy, hy, hyy⟩, rfl⟩ := h
      exact ⟨hxy, hab ▸ hy, hab ▸ hyy⟩
    · intro y h
      simp only [mem_coe, mem_filter, mem_univ, true_and, and_true] at h ⊢
      exact ⟨h.1, hab ▸ h.2.1, hab ▸ h.2.2⟩
    · rintro ⟨x, y⟩ h
      simp only [mem_coe, mem_filter, mem_univ, true_and] at h
      simp [h.2]
    · intro y _
      rfl
  · -- No other crossing pair meets `{a, b}`, so the others are the crossings of the restriction.
    symm
    refine card_bij (fun p _ ↦ (p.1.val, p.2.val)) ?_ ?_ ?_
    · rintro ⟨x, y⟩ h
      simp only [mem_filter, mem_univ, true_and, restrict_apply_coe, ← Subtype.coe_lt_coe] at h ⊢
      exact ⟨h, x.property.1⟩
    · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ h
      simp only [Prod.mk.injEq] at h
      rw [Subtype.ext h.1, Subtype.ext h.2]
    · rintro ⟨x, y⟩ h
      simp only [mem_filter, mem_univ, true_and] at h
      obtain ⟨⟨hxy, hy, hyy⟩, hxa⟩ := h
      have hxb : x ≠ b := by
        rintro rfl
        exact (ha y).not_gt (hba ▸ hy)
      have hya : y ≠ a := by
        rintro rfl
        exact (ha x).not_gt hxy
      have hyb : y ≠ b := by
        rintro rfl
        exact (ha _).not_gt (hba ▸ hyy)
      refine ⟨(⟨x, hxa, hxb⟩, ⟨y, hya, hyb⟩), ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and, restrict_apply_coe, ← Subtype.coe_lt_coe]
      exact ⟨hxy, hy, hyy⟩

/-- **The parity of the crossings at the least point.** If `a` is the least point and `D` joins
it to `b`, then modulo `2` the crossings of `D` are those of the matching induced on the
complement of `{a, b}` plus the number of points strictly between `a` and `b`: those points
joined to each other come in pairs, and the others are joined beyond `b`. -/
theorem even_matchingCrossings_iff (D : PerfectMatching α) {a b : α} (ha : IsBot a)
    (hab : D.val a = b) :
    Even D.val.matchingCrossings ↔
      Even (#{y | a < y ∧ y < b} + (D.restrict hab).val.matchingCrossings) := by
  have hba : D.val b = a := D.apply_eq_of_apply_eq hab
  -- The points between `a` and `b` joined to each other form an even set.
  have heven : Even #{y | (a < y ∧ y < b) ∧ ¬b < D.val y} := by
    refine D.prop.even_card_of_mapsTo fun y hy ↦ ?_
    simp only [mem_filter, mem_univ, true_and, not_lt, D.apply_apply] at hy ⊢
    obtain ⟨⟨hay, hyb⟩, hy⟩ := hy
    have hya : D.val y ≠ a := fun h ↦ hyb.ne ((D.apply_eq_of_apply_eq h).symm.trans hab)
    have hyb' : D.val y ≠ b := fun h ↦ hay.ne' ((D.apply_eq_of_apply_eq h).symm.trans hba)
    exact ⟨⟨lt_of_le_of_ne (ha _) hya.symm, lt_of_le_of_ne hy hyb'⟩, hyb.le⟩
  rw [matchingCrossings_eq_add_restrict D ha hab, ← card_filter_add_card_filter_not
    (s := ({y | a < y ∧ y < b} : Finset α)) (fun y ↦ b < D.val y), filter_filter, filter_filter]
  simp only [Nat.even_add, heven, iff_true]
  simp only [and_assoc]

end TauCeti.PerfectMatching
