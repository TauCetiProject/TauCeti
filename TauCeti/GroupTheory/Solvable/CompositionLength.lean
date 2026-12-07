/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Solvable.DerivedLength
public import TauCeti.GroupTheory.CompositionSeries.JordanHolder

/-!
# Derived length and composition length

The derived length of a finite group is at most its composition length. For a nontrivial
solvable group, apply the bound for an extension to its commutator subgroup and its nontrivial
abelian quotient, then induct on the order of the commutator subgroup. Composition length is
additive in that extension. Non-solvable groups have derived length zero, so the comparison
does not need a solvability hypothesis.
-/

public section

universe u

namespace TauCeti

/-- The derived length of a finite group is at most its composition length. This also holds
for non-solvable groups, whose derived length is the junk value zero. -/
theorem derivedLength_le_compositionLength (G : Type u) [Group G] [Finite G] :
    derivedLength G ≤ compositionLength G := by
  classical
  suffices ∀ n : ℕ, ∀ (H : Type u) [Group H] [Finite H], Nat.card H = n →
      derivedLength H ≤ compositionLength H from this _ G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H _ _ hcard
    by_cases hsolv : Group.IsSolvable H
    · letI := hsolv
      by_cases htriv : Subsingleton H
      · letI := htriv
        exact derivedLength_le_of_derivedSeries_eq_bot
          (Subsingleton.elim _ _ : Subgroup.derivedSeries H (compositionLength H) = ⊥)
      have : Nontrivial H := not_subsingleton_iff_nontrivial.mp htriv
      let N := commutator H
      have hNlt : N < ⊤ := Group.IsSolvable.commutator_lt_top_of_nontrivial H
      have hNcard : Nat.card N < n := by
        simpa only [Subgroup.card_top, hcard] using Subgroup.card_lt_of_lt hNlt
      have hN := ih (Nat.card N) hNcard N rfl
      have : IsMulCommutative (H ⧸ N) := by dsimp [N]; infer_instance
      have hQ : derivedLength (H ⧸ N) ≤ 1 :=
        derivedLength_le_of_derivedSeries_eq_bot (by
          rw [Subgroup.derivedSeries_one, commutator_eq_bot_iff]
          infer_instance)
      have : Nontrivial (H ⧸ N) := QuotientGroup.nontrivial_iff.mpr hNlt.ne
      have hQlen : 1 ≤ compositionLength (H ⧸ N) := by
        refine Nat.one_le_iff_ne_zero.mpr fun h => ?_
        exact not_subsingleton_iff_nontrivial.mpr inferInstance
          (compositionLength_eq_zero_iff.mp h)
      have hlen := compositionLength_quotient_add N
      have hbound := derivedLength_le_add_of_ker_le_range N.subtype (QuotientGroup.mk' N)
        (by simp)
      omega
    · rw [derivedLength_eq_zero_of_not_isSolvable hsolv]
      exact Nat.zero_le _

end TauCeti
