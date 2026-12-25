/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.AlmostConjugate
import Mathlib.GroupTheory.IndexNormal

/-!
# Normal cores of almost-conjugate subgroups

The normal core is the union of the conjugacy classes contained in the subgroup.
For a finite class, containment is detected by the size of the intersection.
Thus only the cores need to be finite for the comparison, even in an infinite group.

In particular, a finite normal subgroup is determined among finite subgroups by
its intersection counts. This rules out Gassmann triples of index two in finite groups.
-/

public section

namespace Subgroup.AlmostConjugate

variable {G : Type*} [Group G] {H K : Subgroup G}

/-- Every finite normal subgroup contained in one of two almost-conjugate subgroups is
contained in the other. -/
theorem le_of_normal {N : Subgroup G} [hn : N.Normal] [Finite N] (h : H.AlmostConjugate K)
    (hN : N ≤ H) : N ≤ K := by
  intro g hg
  have hc : {x | IsConj g x} ⊆ (N : Set G) := by
    intro x hx
    obtain ⟨a, rfl⟩ := isConj_iff.mp hx
    exact hn.conj_mem g hg a
  have hf := (Set.toFinite (N : Set G)).subset hc
  have he : {x | IsConj g x ∧ x ∈ H} = {x | IsConj g x} :=
    Set.ext fun _ ↦ and_iff_left_of_imp fun hx ↦ hN (hc hx)
  have he' : {x | IsConj g x ∧ x ∈ K} = {x | IsConj g x} := by
    apply hf.eq_of_subset_of_card_le
    · exact fun _ hx ↦ hx.1
    rw [← he]
    exact (almostConjugate_iff_forall_natCard_isConj.mp h g).le
  have hm : g ∈ {x | IsConj g x ∧ x ∈ K} := by
    rw [he']
    exact IsConj.refl g
  exact hm.2

/-- Almost-conjugate subgroups with finite normal cores have the same normal core. -/
theorem normalCore_eq [Finite H.normalCore] [Finite K.normalCore] (h : H.AlmostConjugate K) :
    H.normalCore = K.normalCore :=
  le_antisymm (normal_le_normalCore.mpr (h.le_of_normal H.normalCore_le))
    (normal_le_normalCore.mpr (h.symm.le_of_normal K.normalCore_le))

/-- A finite normal subgroup is the only finite subgroup in its almost-conjugacy class. -/
theorem eq_of_normal [hH : H.Normal] [Finite H] [Finite K] (h : H.AlmostConjugate K) : H = K := by
  refine le_antisymm (h.le_of_normal le_rfl) ?_
  intro g hg
  have hf := (Set.toFinite (K : Set G)).subset
    (show {x | IsConj g x ∧ x ∈ K} ⊆ (K : Set G) from fun _ hx ↦ hx.2)
  have hn : Nat.card {x // IsConj g x ∧ x ∈ H} ≠ 0 := by
    rw [almostConjugate_iff_forall_natCard_isConj.mp h g]
    exact Nat.card_ne_zero.mpr ⟨⟨⟨g, .refl g, hg⟩⟩, hf.to_subtype⟩
  obtain ⟨x, hx, hxH⟩ := (Nat.card_ne_zero.mp hn).1
  obtain ⟨a, rfl⟩ := isConj_iff.mp hx.symm
  exact hH.conj_mem x hxH a

/-- No Gassmann triple in a finite group has index two. -/
theorem eq_of_index_eq_two [Finite G] (h : H.AlmostConjugate K) (hi : H.index = 2) :
    H = K := by
  have := normal_of_index_eq_two hi
  exact h.eq_of_normal

end Subgroup.AlmostConjugate
