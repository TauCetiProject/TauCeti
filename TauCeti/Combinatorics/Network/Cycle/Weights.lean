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
  -- The structural decomposition is shared with `exists_cycle_lengths_sum` through
  -- `closed_induction`, based on `exists_eq_comp_comp_of_not_isPath`.
  induction p using closed_induction with
  | nil a => simp at hp
  | cycle p e hpath => exact ⟨_, _, p, e, hpath, hw, List.Sublist.refl _⟩
  | split q r s e hr ihr iht =>
    by_cases hweight : 0 ≤ walkWeight w r
    · obtain ⟨b, d, t, f, ht, hwt, hsub⟩ := ihr hr hweight
      refine ⟨b, d, t, f, ht, hwt, hsub.trans ?_⟩
      simp only [arrows_cons, arrows_comp, ← List.append_assoc]
      exact ((List.sublist_append_right q.arrows r.arrows).trans
        (List.sublist_append_left _ s.arrows)).trans (List.sublist_append_left _ _)
    · have hwshort : 0 ≤ walkWeight w ((q.comp s).cons e) := by
        have hsum : 0 ≤ walkWeight w ((q.comp s).cons e) + walkWeight w r := by
          rw [walkWeight_cons, walkWeight_comp, walkWeight_comp] at hw
          rw [walkWeight_cons, walkWeight_comp]
          calc
            0 ≤ walkWeight w q + (walkWeight w r + walkWeight w s) + w e := hw
            _ = (walkWeight w q + walkWeight w s + w e) + walkWeight w r := by ac_rfl
        exact hsum.trans (add_le_of_nonpos_right (le_of_not_ge hweight))
      obtain ⟨b, d, t, f, ht, hwt, hsub⟩ := iht (by simp) hwshort
      refine ⟨b, d, t, f, ht, hwt, hsub.trans ?_⟩
      simp only [arrows_cons, arrows_comp, ← List.append_assoc]
      exact ((List.sublist_append_left q.arrows r.arrows).append
        (List.Sublist.refl s.arrows)).append (List.Sublist.refl _)

end TauCeti.ArrowWalk
