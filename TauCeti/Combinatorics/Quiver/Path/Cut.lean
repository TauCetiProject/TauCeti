/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Quiver.Path.Factor

/-!
# Comparing cuts of a path

Two factorizations of a path determine a third path between the cuts.
This also locates a factor relative to the cuts in a three-part path.
-/

public section

namespace Quiver.Path

universe u v

variable {V : Type u} [Quiver.{v} V] {a b c d i j : V}

/-- The segment between two ordered cuts, with both endpoint equations. -/
theorem exists_comp_of_comp_eq_comp {p : Path a b} {q : Path b d} {r : Path a c} {s : Path c d}
    (h : p.comp q = r.comp s) (hl : p.length ≤ r.length) :
    ∃ t : Path b c, r = p.comp t ∧ q = t.comp s := by
  induction s with
  | nil => exact ⟨q, h.symm, rfl⟩
  | cons s e ih =>
    cases q with
    | nil =>
      have he := congrArg Path.length h
      rw [comp_nil, length_comp, length_cons] at he
      omega
    | cons q f =>
      rw [comp_cons, comp_cons] at h
      obtain rfl := obj_eq_of_cons_eq_cons h
      obtain rfl := eq_of_heq (hom_heq_of_cons_eq_cons h)
      obtain ⟨t, ht, rfl⟩ := ih (eq_of_heq (heq_of_cons_eq_cons h))
      exact ⟨t, ht, rfl⟩

/-- A factor in three successive paths either lies in the first two, lies in the
last two, or contains the middle path and is at least two letters longer. -/
theorem IsInfix.triple {p : Path a b} {q : Path b c} {r : Path c d} {w : Path i j}
    (h : IsInfix w ((p.comp q).comp r)) :
    IsInfix w (p.comp q) ∨ IsInfix w (q.comp r) ∨
      IsInfix q w ∧ q.length + 2 ≤ w.length := by
  simp only [isInfix_def] at h ⊢
  obtain ⟨l, s, h⟩ := h
  by_cases hr : (l.comp w).length ≤ (p.comp q).length
  · obtain ⟨t, ht, _⟩ := exists_comp_of_comp_eq_comp h.symm hr
    exact .inl ⟨l, t, ht⟩
  right
  have he : p.comp (q.comp r) = l.comp (w.comp s) := by
    simpa only [comp_assoc] using h
  by_cases hl : p.length ≤ l.length
  · obtain ⟨t, _, ht⟩ := exists_comp_of_comp_eq_comp he hl
    exact .inl ⟨t, s, by rw [ht, comp_assoc]⟩
  right
  obtain ⟨t, hp, _⟩ := exists_comp_of_comp_eq_comp he.symm (le_of_not_ge hl)
  obtain ⟨u, hw, _⟩ := exists_comp_of_comp_eq_comp h (le_of_not_ge hr)
  rw [hp, comp_assoc, comp_assoc] at hw
  refine ⟨⟨t, u, by rw [comp_assoc]; exact comp_inj_right.mp hw⟩, ?_⟩
  rw [length_comp, length_comp] at hr
  omega

end Quiver.Path
