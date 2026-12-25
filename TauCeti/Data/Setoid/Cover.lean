/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Cover
public import Mathlib.Order.Setoid.Partition
public import TauCeti.Data.Setoid.Basic

/-!
# Covers of equivalence relations

In the lattice `Setoid α` of equivalence relations on a type `α`, the relation `t` covers `r`
exactly when `t` arises from `r` by merging two distinct classes. No finiteness is assumed: `r` may
have infinitely many classes.

## Main results

* `Setoid.covBy_iff_rel`: covers in terms of the relations.
* `Setoid.covBy_iff`: covers in terms of the classes.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Example 3.10.4.
-/

public section

namespace Setoid

variable {α : Type*} {r t : Setoid α}

/-- The equivalence relation obtained from `r` by merging the classes of `a` and `b`. -/
private def mergeClasses (r : Setoid α) (a b : α) : Setoid α where
  r x y := r x y ∨ ((r x a ∨ r x b) ∧ (r y a ∨ r y b))
  iseqv := ⟨fun x => .inl (r.refl' x), fun h => h.imp r.symm' And.symm, fun {x y z} h h' => by
    rcases h with h | ⟨hx, hy⟩ <;> rcases h' with h' | ⟨hy', hz⟩
    · exact .inl (r.trans' h h')
    · exact .inr ⟨hy'.imp (r.trans' h) (r.trans' h), hz⟩
    · exact .inr ⟨hx, hy.imp (r.trans' (r.symm' h')) (r.trans' (r.symm' h'))⟩
    · exact .inr ⟨hx, hz⟩⟩

private theorem mergeClasses_rel {a b x y : α} :
    r.mergeClasses a b x y ↔ r x y ∨ ((r x a ∨ r x b) ∧ (r y a ∨ r y b)) :=
  .rfl

/-- Merging the classes of `a` and `b` gives the least equivalence relation above `r` that relates
`a` and `b`. -/
private theorem mergeClasses_le_iff {a b : α} : r.mergeClasses a b ≤ t ↔ r ≤ t ∧ t a b := by
  refine ⟨fun h => ⟨fun _ _ hxy => h (mergeClasses_rel.2 (.inl hxy)),
    h (mergeClasses_rel.2 (.inr ⟨.inl (r.refl' a), .inr (r.refl' b)⟩))⟩, fun ⟨hrt, hab⟩ => ?_⟩
  have key {x : α} (hx : r x a ∨ r x b) : t x a :=
    hx.elim (fun hxa => hrt hxa) fun hxb => t.trans' (hrt hxb) (t.symm' hab)
  intro x y hxy
  rcases mergeClasses_rel.1 hxy with hxy | ⟨hx, hy⟩
  exacts [hrt hxy, t.trans' (key hx) (t.symm' (key hy))]

/-- An equivalence relation `t` covers `r` exactly when it merges the classes of two points `a`, `b`
that are not related by `r`: points are related by `t` when they are related by `r` or when each of
them is related by `r` to `a` or to `b`. -/
theorem covBy_iff_rel : r ⋖ t ↔ ∃ a b, ¬ r a b ∧
    ∀ x y, t x y ↔ r x y ∨ ((r x a ∨ r x b) ∧ (r y a ∨ r y b)) := by
  constructor
  · intro h
    obtain ⟨a, b, htab, hab⟩ : ∃ a b, t a b ∧ ¬ r a b := by
      by_contra! H
      exact h.lt.not_ge fun x y => H x y
    -- The relation that merges the classes of `a` and `b` lies strictly above `r` and below `t`.
    obtain ⟨hrm, hmab⟩ := mergeClasses_le_iff.1 (le_refl (r.mergeClasses a b))
    obtain rfl := (h.eq_or_eq hrm (mergeClasses_le_iff.2 ⟨h.le, htab⟩)).resolve_left
      fun heq => hab (heq.le hmab)
    exact ⟨a, b, hab, fun _ _ => mergeClasses_rel⟩
  · rintro ⟨a, b, hab, ht⟩
    obtain rfl : t = r.mergeClasses a b :=
      Setoid.ext fun x y => (ht x y).trans mergeClasses_rel.symm
    obtain ⟨hrm, hmab⟩ := mergeClasses_le_iff.1 (le_refl (r.mergeClasses a b))
    refine ⟨lt_of_le_not_ge hrm fun h => hab (h hmab), fun u hru hut => ?_⟩
    obtain ⟨x, y, huxy, hxy⟩ : ∃ x y, u x y ∧ ¬ r x y := by
      by_contra! H
      exact hru.not_ge fun x y => H x y
    -- `x` and `y` lie in different ones of the classes of `a` and `b`, so `u` relates `a` and `b`.
    refine hut.not_ge (mergeClasses_le_iff.2 ⟨hru.le, ?_⟩)
    have key {x y : α} (hx : r x a) (hy : r y b) (h : u x y) : u a b :=
      u.trans' (u.symm' (hru.le hx)) (u.trans' h (hru.le hy))
    obtain ⟨hx | hx, hy | hy⟩ := (mergeClasses_rel.1 (hut.le huxy)).resolve_left hxy
    exacts [(hxy (r.trans' hx (r.symm' hy))).elim, key hx hy huxy, key hy hx (u.symm' huxy),
      (hxy (r.trans' hx (r.symm' hy))).elim]

/-- A relation `t` is obtained from `r` by relating all points of the classes of `a` and `b` exactly
when its classes are the union of these two classes and the other classes of `r`. -/
private theorem forall_rel_iff_classes_eq (a b : α) :
    (∀ x y, t x y ↔ r x y ∨ ((r x a ∨ r x b) ∧ (r y a ∨ r y b))) ↔
      t.classes = insert ({x | r x a} ∪ {x | r x b}) (r.classes \ {{x | r x a}, {x | r x b}}) := by
  refine ⟨fun ht => ?_, fun ht x y => ?_⟩
  · -- The class of `y` under `t` is the merged class or the class of `y` under `r`.
    have hmerged {y : α} (hy : r y a ∨ r y b) :
        {x | t x y} = {x | r x a} ∪ {x | r x b} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union, ht, hy, and_true]
      exact or_iff_right_of_imp fun hxy => hy.imp (r.trans' hxy) (r.trans' hxy)
    have hother {y : α} (hy : ¬(r y a ∨ r y b)) : {x | t x y} = {x | r x y} := by
      ext x
      simp only [Set.mem_ofPred_eq, ht, hy, and_false, or_false]
    ext S
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_or]
    constructor
    · rintro ⟨y, rfl⟩
      by_cases hy : r y a ∨ r y b
      · exact .inl (hmerged hy)
      · rw [hother hy, ofPred_rel_eq_iff, ofPred_rel_eq_iff]
        exact .inr ⟨r.mem_classes y, not_or.1 hy⟩
    · rintro (rfl | ⟨⟨y, rfl⟩, hy⟩)
      · exact ⟨a, (hmerged (.inl (r.refl' a))).symm⟩
      · rw [ofPred_rel_eq_iff, ofPred_rel_eq_iff, ← not_or] at hy
        exact ⟨y, (hother hy).symm⟩
  · rw [rel_iff_exists_classes, ht]
    constructor
    · rintro ⟨S, rfl | ⟨hS, -⟩, hx, hy⟩
      · exact .inr ⟨hx, hy⟩
      · exact .inl (r.rel_iff_exists_classes.2 ⟨S, hS, hx, hy⟩)
    · rintro (hxy | ⟨hx, hy⟩)
      · by_cases hy : r y a ∨ r y b
        · exact ⟨_, .inl rfl, hy.imp (r.trans' hxy) (r.trans' hxy), hy⟩
        · refine ⟨_, .inr ⟨r.mem_classes y, ?_⟩, hxy, r.refl' y⟩
          rwa [Set.mem_insert_iff, Set.mem_singleton_iff, ofPred_rel_eq_iff, ofPred_rel_eq_iff]
      · exact ⟨_, .inl rfl, hx, hy⟩

/-- **Covers of equivalence relations.** An equivalence relation `t` covers `r` exactly when its
classes are obtained from those of `r` by merging two distinct classes `B` and `C` into `B ∪ C`. -/
theorem covBy_iff : r ⋖ t ↔ ∃ B ∈ r.classes, ∃ C ∈ r.classes, B ≠ C ∧
    t.classes = insert (B ∪ C) (r.classes \ {B, C}) := by
  rw [covBy_iff_rel]
  constructor
  · rintro ⟨a, b, hab, ht⟩
    exact ⟨_, r.mem_classes a, _, r.mem_classes b, ofPred_rel_eq_iff.not.2 hab,
      (forall_rel_iff_classes_eq a b).1 ht⟩
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hab, ht⟩
    exact ⟨a, b, ofPred_rel_eq_iff.not.1 hab, (forall_rel_iff_classes_eq a b).2 ht⟩

end Setoid
