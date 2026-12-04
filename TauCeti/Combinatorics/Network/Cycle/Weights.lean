/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.WeightedDistance

/-!
# Extracting a cycle of nonnegative weight

A nonempty closed walk of nonnegative weight contains a simple cycle of nonnegative weight.
The weights may take values in an ordered additive monoid, including the extended real numbers
with an absorbing bottom element. Subtracting a proposed mean from each arc then makes this
an extraction principle for cycles of at least that mean.
-/

public section

open scoped List

namespace TauCeti.ArrowWalk

variable {V R : Type*} {Q : V → V → Type*}
variable [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- A nonempty closed walk of nonnegative weight contains a simple cycle of nonnegative weight.
The cycle is given as a path together with its closing arrow, whose arrows form a sublist
of the original walk's arrows. -/
theorem exists_isPath_cons_walkWeight_nonneg (w : Assignment Q R) {a : V}
    (p : ArrowWalk Q a a) (hp : 0 < p.length) (hw : 0 ≤ walkWeight w p) :
    ∃ (b c : V) (q : ArrowWalk Q b c) (e : Q c b),
      q.IsPath ∧ 0 ≤ walkWeight w (q.cons e) ∧ (q.cons e).arrows <+ p.arrows := by
  suffices ∀ n, ∀ (a : V) (p : ArrowWalk Q a a), p.length = n → 0 < n →
      0 ≤ walkWeight w p →
      ∃ (b c : V) (q : ArrowWalk Q b c) (e : Q c b),
        q.IsPath ∧ 0 ≤ walkWeight w (q.cons e) ∧ (q.cons e).arrows <+ p.arrows from
    this p.length a p rfl hp hw
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a p hn hp hw
    cases p with
    | nil => simp at hn; omega
    | @cons b _ p e =>
      by_cases hpath : IsPath (Q := Q) p
      · exact ⟨a, b, p, e, hpath, hw, List.Sublist.refl _⟩
      obtain ⟨c, q, r, s, hr, rfl⟩ :=
        exists_eq_comp_comp_of_not_isPath (Q := Q) hpath
      have hlen : ((q.comp s).cons e).length + r.length = n := by
        simp only [length, Quiver.Path.length_cons, Quiver.Path.length_comp] at hn ⊢
        omega
      have hshort : r.length < n := by
        simp only [length, Quiver.Path.length_cons, Quiver.Path.length_comp] at hn ⊢
        omega
      by_cases hweight : 0 ≤ walkWeight w r
      · obtain ⟨b, d, t, f, ht, hwt, hsub⟩ := ih r.length hshort c r rfl hr hweight
        refine ⟨b, d, t, f, ht, hwt, hsub.trans ?_⟩
        simp only [arrows_cons, arrows_comp, ← List.append_assoc]
        exact ((List.sublist_append_right q.arrows r.arrows).trans
          (List.sublist_append_left _ s.arrows)).trans (List.sublist_append_left _ _)
      · have hwshort : 0 ≤ walkWeight w ((q.comp s).cons e) := by
          have hsum : 0 ≤ walkWeight w ((q.comp s).cons e) + walkWeight w r := by
            simpa only [walkWeight_cons, walkWeight_comp, add_assoc, add_left_comm,
              add_comm] using hw
          exact hsum.trans (by
            simpa only [add_zero, zero_add, add_comm] using (add_le_add_left (le_of_not_ge hweight)
              (walkWeight w ((q.comp s).cons e))))
        obtain ⟨b, d, t, f, ht, hwt, hsub⟩ :=
          ih _ (by omega) a ((q.comp s).cons e) rfl (by simp) hwshort
        refine ⟨b, d, t, f, ht, hwt, hsub.trans ?_⟩
        simp only [arrows_cons, arrows_comp, ← List.append_assoc]
        exact ((List.sublist_append_left q.arrows r.arrows).append
          (List.Sublist.refl s.arrows)).append (List.Sublist.refl _)

end TauCeti.ArrowWalk
