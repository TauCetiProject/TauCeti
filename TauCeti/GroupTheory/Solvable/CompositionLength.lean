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

The length of any composition series bounds the derived length of its group. For a solvable
group, the number of composition factors therefore bounds the number of derived-series steps
needed to reach the trivial subgroup. In particular, the derived length of a finite group is
at most its composition length. Non-solvable groups have derived length zero, so neither
comparison needs a solvability hypothesis.
-/

public section

namespace TauCeti

/-- The length of a composition series bounds the derived length of its group, including
non-solvable groups, whose derived length is the junk value zero. -/
theorem GroupCompositionSeries.derivedLength_le_length {G : Type*} [Group G]
    (s : GroupCompositionSeries G) : derivedLength G ≤ s.length := by
  by_cases hsolv : Group.IsSolvable G
  · let := hsolv
    have hterm : ∀ i : Fin (s.length + 1), derivedLength (s i) ≤ i.val := by
      intro i
      induction i using Fin.induction with
      | zero =>
        rw [s.apply_zero, derivedLength_eq_zero_iff.mpr (Or.inl inferInstance)]
        exact Nat.zero_le _
      | succ i ih =>
        let N := (s i.castSucc).subgroupOf (s i.succ)
        let e := (s i.castSucc).subgroupOfEquivOfLe (s.step i).lt.le
        have : IsSimpleGroup (s i.succ ⧸ N) := s.isSimpleGroup_quotient i
        have : IsMulCommutative (s i.succ ⧸ N) :=
          ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance⟩⟩
        have hQ : derivedLength (s i.succ ⧸ N) ≤ 1 :=
          (derivedLength_eq_one_iff.mpr ⟨inferInstance, inferInstance⟩).le
        have hN : derivedLength N = derivedLength (s i.castSucc) := e.derivedLength_eq
        have hbound := N.subtype.derivedLength_le_add_of_ker_le_range
          (QuotientGroup.mk' N) (by simp)
        change derivedLength (s i.castSucc) ≤ i.val at ih
        change derivedLength (s i.succ) ≤ i.val + 1
        omega
    have htop : derivedLength (⊤ : Subgroup G) ≤ s.length := by
      have hlast : s.toFun (Fin.last s.length) = ⊤ := s.apply_last
      simpa only [hlast, Fin.val_last] using hterm (Fin.last s.length)
    exact (derivedLength_le_of_surjective (⊤ : Subgroup G).subtype
      (by intro x; exact ⟨⟨x, Subgroup.mem_top x⟩, rfl⟩)).trans htop
  · rw [derivedLength_eq_zero_of_not_isSolvable hsolv]
    exact Nat.zero_le _

/-- The derived length of a finite group is at most its composition length. This also holds
for non-solvable groups, whose derived length is the junk value zero. -/
theorem derivedLength_le_compositionLength (G : Type*) [Group G] [Finite G] :
    derivedLength G ≤ compositionLength G := by
  obtain ⟨s⟩ := nonempty_groupCompositionSeries (G := G)
  simpa only [s.length_eq_compositionLength] using s.derivedLength_le_length

end TauCeti
