/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Solvable.DerivedLength
public import TauCeti.GroupTheory.CompositionSeries.Basic

/-!
# Derived length bounded by a supplied composition series

The length of any supplied composition series bounds the derived length of its group.
For a solvable group, each simple factor contributes at most one derived-series step.
Non-solvable groups have derived length zero, so the bound needs no solvability hypothesis
or finiteness assumption. The Jordan–Hölder API is not required.

A composition step of a solvable group has a cyclic factor of prime order
(`Subgroup.IsCompositionStep.isCyclic_quotient`, `Subgroup.IsCompositionStep.prime_relIndex`): the
factor is simple and solvable, hence commutative. So the factors of a composition series of a
solvable group are cyclic (`TauCeti.GroupCompositionSeries.isCyclic_quotient`), and a solvable group
with a composition series is finite (`TauCeti.GroupCompositionSeries.finite`).
-/

public section

namespace Subgroup

variable {G : Type*} [Group G] [Group.IsSolvable G] {H K : Subgroup G}

/-- The factor of a composition step of a solvable group is cyclic: it is simple and solvable,
hence commutative. -/
theorem IsCompositionStep.isCyclic_quotient [(H.subgroupOf K).Normal] (h : H.IsCompositionStep K) :
    IsCyclic (K ⧸ H.subgroupOf K) := by
  have := h.isSimpleGroup_quotient
  let : CommGroup (K ⧸ H.subgroupOf K) :=
    { mul_comm := IsSimpleGroup.comm_iff_isSolvable.2 inferInstance }
  exact IsSimpleGroup.isCyclic

/-- The index of a composition step of a solvable group is prime. -/
theorem IsCompositionStep.prime_relIndex (h : H.IsCompositionStep K) : (H.relIndex K).Prime := by
  have := h.normal
  have := h.isSimpleGroup_quotient
  let : CommGroup (K ⧸ H.subgroupOf K) :=
    { mul_comm := IsSimpleGroup.comm_iff_isSolvable.2 inferInstance }
  rw [relIndex, index_eq_card]
  exact IsSimpleGroup.prime_card

end Subgroup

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
        simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢
        omega
    exact (derivedLength_le_of_surjective (s (Fin.last s.length)).subtype
      (MonoidHom.range_eq_top.mp (by rw [Subgroup.range_subtype, s.apply_last]))).trans
      (hterm (Fin.last s.length))
  · rw [derivedLength_eq_zero_of_not_isSolvable hsolv]
    exact Nat.zero_le _

/-- Each factor of a composition series of a solvable group is cyclic: it is simple and
solvable, hence commutative. -/
theorem GroupCompositionSeries.isCyclic_quotient {G : Type*} [Group G] [Group.IsSolvable G]
    (s : GroupCompositionSeries G) (i : Fin s.length) :
    IsCyclic (s i.succ ⧸ (s i.castSucc).subgroupOf (s i.succ)) :=
  (s.step i).isCyclic_quotient

/-- A solvable group with a composition series is finite: each factor has prime order. -/
theorem GroupCompositionSeries.finite {G : Type*} [Group G] [Group.IsSolvable G]
    (s : GroupCompositionSeries G) : Finite G := by
  have key (i : Fin (s.length + 1)) : Finite (s i) := by
    induction i using Fin.induction with
    | zero => rw [s.apply_zero]; infer_instance
    | succ i ih =>
      refine Nat.finite_of_card_ne_zero ?_
      rw [← Subgroup.relIndex_bot_left, ← Subgroup.relIndex_mul_relIndex ⊥ (s i.castSucc) _
        bot_le (s.step i).lt.le, Subgroup.relIndex_bot_left]
      exact mul_ne_zero Nat.card_pos.ne' (s.step i).prime_relIndex.ne_zero
  have h := key (Fin.last _)
  rw [s.apply_last] at h
  exact .of_equiv _ (Subgroup.topEquiv (G := G)).toEquiv

end TauCeti
