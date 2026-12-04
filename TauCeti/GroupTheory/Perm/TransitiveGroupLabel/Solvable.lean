/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.Basic

import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.GroupTheory.Perm.Imprimitivity
import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.Classification
import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.Cyclic
import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.Primitive

/-!
# Solvable transitive subgroups of the symmetric groups of degree at most six

This file determines the solvability column of the table of transitive groups of degree at most
six. In degree at most four every reference subgroup is solvable, because the whole symmetric
group on at most four points is (Mathlib's `Equiv.Perm.isSolvable`). In degree five the labels
`5T1`, `5T2` and `5T3` are solvable, while `5T4 = A₅` and `5T5 = S₅` are not.

The solvable transitive subgroups of `Equiv.Perm (Fin 5)` are precisely the subgroups conjugate
into the Frobenius group `5T3` of order twenty.  The forward implication uses the classification
of transitive subgroups: `5T1`, `5T2`, and `5T3` lie in `5T3`, while `5T4 = A₅` and
`5T5 = S₅` are not solvable.  The reverse implication follows because `5T3` is solvable.

The solvability of `5T3` comes from its normal cyclic subgroup `5T1` of order five.  The quotient
has order four, hence is commutative, so both the subgroup and quotient are solvable.

In degree six a transitive group is solvable exactly when it is imprimitive
(`MulAction.isSolvable_iff_not_isPreprimitive_of_natCard_eq_six`), so the solvability column is
the negation of the primitivity column: the twelve imprimitive rows are solvable, and the four
primitive rows `6T12`, `6T14`, `6T15` and `6T16` are not.

Solvability of a permutation group with a transitive-group label depends only on the label
(`TauCeti.TransitiveGroupLabel.isSolvable_iff`), so the table applies to every transitive
subgroup of degree at most five and to every labelled subgroup of degree six.

## Main results

* `TauCeti.isSolvable_referenceSubgroup_five_iff`: exactly `5T1`, `5T2`, and `5T3` are solvable.
* `TauCeti.isSolvable_referenceSubgroup_iff`: the solvability column of the table of transitive
  groups of degree at most five.
* `TauCeti.TransitiveGroupLabel.isSolvable_iff_ne_five_or_lt_three`: a permutation group with a
  label of degree at most five is solvable unless its label is `5T4` or `5T5`.
* `TauCeti.isSolvable_iff_exists_le_map_conj_referenceSubgroup_five_two`: a transitive subgroup
  of `S₅` is solvable exactly when it is contained in a conjugate of `5T3`.
* `TauCeti.isSolvable_referenceSubgroup_six_iff`: in degree six exactly the labels other than
  `6T12`, `6T14`, `6T15` and `6T16` are solvable.
* `TauCeti.TransitiveGroupLabel.isSolvable_iff_label_six`: a permutation group with a label of
  degree six is solvable unless its label is `6T12`, `6T14`, `6T15` or `6T16`.

## References

* J. H. Conway, A. Hulpke and J. McKay, *On transitive permutation groups*, LMS J. Comput. Math.
  1 (1998), 1–8, Table 2.
* LMFDB, *Transitive groups*, entries of degree six.
-/

public section

namespace TauCeti

open Equiv Equiv.Perm MulAction

/-- The reference subgroup `5T3`, the Frobenius group of order twenty, is solvable. -/
theorem isSolvable_referenceSubgroup_five_two :
    Group.IsSolvable (referenceSubgroup 5 ⟨2, by simp⟩) := by
  let C := referenceSubgroup 5 ⟨0, by simp⟩
  let H := referenceSubgroup 5 ⟨2, by simp⟩
  have hCH : C ≤ H := referenceSubgroup_five_zero_le_referenceSubgroup_five_two
  have hnormalizer : H ≤ Subgroup.normalizer C := by
    simpa [C, H] using
      (referenceSubgroup_five_two_eq_normalizer_referenceSubgroup_five_zero.le)
  let _ : (C.subgroupOf H).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer hnormalizer
  have hCcyclic : IsCyclic C := isCyclic_referenceSubgroup_index_zero _
  have hCsubcyclic : IsCyclic (C.subgroupOf H) :=
    (Subgroup.subgroupOfEquivOfLe hCH).isCyclic.mpr hCcyclic
  have hCsolvable : Group.IsSolvable (C.subgroupOf H) := by
    let _ := hCsubcyclic
    let _ : CommGroup (C.subgroupOf H) := IsCyclic.commGroup
    infer_instance
  have hCcard : Nat.card (C.subgroupOf H) = 5 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hCH).toEquiv]
    exact natCard_referenceSubgroup_five_zero
  have hquotientCard : Nat.card (H ⧸ (C.subgroupOf H)) = 4 := by
    have hcard := (C.subgroupOf H).card_eq_card_quotient_mul_card_subgroup
    rw [hCcard] at hcard
    have hHcard : Nat.card H = 20 := natCard_referenceSubgroup_five_two
    omega
  have hquotientSolvable : Group.IsSolvable (H ⧸ (C.subgroupOf H)) := by
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact Group.isSolvable_of_comm
      (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2)
        (by simpa using hquotientCard)).is_comm.comm
  exact (Group.isSolvable_iff_subgroup_quotient (C.subgroupOf H)).2
    ⟨hCsolvable, hquotientSolvable⟩

/-- The cyclic reference subgroup `5T1` is solvable. -/
theorem isSolvable_referenceSubgroup_five_zero :
    Group.IsSolvable (referenceSubgroup 5 ⟨0, by simp⟩) := by
  let _ : Group.IsSolvable (referenceSubgroup 5 ⟨2, by simp⟩) :=
    isSolvable_referenceSubgroup_five_two
  exact Group.isSolvable_of_isSolvable_injective
    (Subgroup.inclusion_injective referenceSubgroup_five_zero_le_referenceSubgroup_five_two)

/-- The dihedral reference subgroup `5T2` is solvable. -/
theorem isSolvable_referenceSubgroup_five_one :
    Group.IsSolvable (referenceSubgroup 5 ⟨1, by simp⟩) := by
  let _ : Group.IsSolvable (referenceSubgroup 5 ⟨2, by simp⟩) :=
    isSolvable_referenceSubgroup_five_two
  exact Group.isSolvable_of_isSolvable_injective
    (Subgroup.inclusion_injective referenceSubgroup_five_one_le_referenceSubgroup_five_two)

/-- The alternating reference subgroup `5T4` is not solvable. -/
theorem not_isSolvable_referenceSubgroup_five_three :
    ¬ Group.IsSolvable (referenceSubgroup 5 ⟨3, by simp⟩) := by
  rw [referenceSubgroup_five_three]
  intro h
  let _ : Group.IsSolvable (alternatingGroup (Fin 5)) := h
  have := alternatingGroup.isSimpleGroup (α := Fin 5) (by simp)
  have hcomm : ∀ a b : alternatingGroup (Fin 5), a * b = b * a :=
    IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance
  let a : alternatingGroup (Fin 5) :=
    ⟨finRotate 5, mem_alternatingGroup.2 (by decide)⟩
  let b : alternatingGroup (Fin 5) :=
    ⟨swap 0 1 * swap 1 2, mem_alternatingGroup.2 (by decide)⟩
  have hne : a * b ≠ b * a := by
    decide
  exact hne (hcomm a b)

/-- The full symmetric reference subgroup `5T5` is not solvable. -/
theorem not_isSolvable_referenceSubgroup_five_four :
    ¬ Group.IsSolvable (referenceSubgroup 5 ⟨4, by simp⟩) := by
  rw [referenceSubgroup_five_four]
  intro h
  exact Equiv.Perm.not_isSolvable_fin_5
    (Subgroup.topEquiv.isSolvable_congr.mp h)

/-- A degree-five reference subgroup is solvable exactly for the labels `5T1`, `5T2`, and
`5T3`. -/
theorem isSolvable_referenceSubgroup_five_iff (j : TransitiveGroupIndex 5) :
    Group.IsSolvable (referenceSubgroup 5 j) ↔ (j : ℕ) < 3 := by
  obtain ⟨j, hj⟩ := j
  rw [numTransitiveGroups_five] at hj
  interval_cases j <;>
    simp only [isSolvable_referenceSubgroup_five_zero,
      isSolvable_referenceSubgroup_five_one, isSolvable_referenceSubgroup_five_two,
      not_isSolvable_referenceSubgroup_five_three,
      not_isSolvable_referenceSubgroup_five_four, Nat.reduceLT]

/-- **The solvability column of the table of transitive groups of degree at most five.** A
reference subgroup of degree at most five is solvable unless its label is `5T4` or `5T5`, the
alternating and symmetric groups on five points. The degree bound is needed: the reference
subgroup of `6T16` is the full symmetric group on six points, which is not solvable. -/
@[simp]
theorem isSolvable_referenceSubgroup_iff {n : ℕ} (hn : n ≤ 5) (j : TransitiveGroupIndex n) :
    Group.IsSolvable (referenceSubgroup n j) ↔ n ≠ 5 ∨ (j : ℕ) < 3 := by
  rcases hn.lt_or_eq with hn | rfl
  · -- The whole symmetric group on at most four points is solvable.
    have : Group.IsSolvable (Perm (Fin n)) :=
      Perm.isSolvable ((Nat.card_fin n).trans_le (by omega))
    exact iff_of_true inferInstance (Or.inl hn.ne)
  · rw [isSolvable_referenceSubgroup_five_iff]
    simp

/-- A permutation group with a transitive-group label of degree at most five is solvable unless
its label is `5T4` or `5T5`. -/
theorem TransitiveGroupLabel.isSolvable_iff_ne_five_or_lt_three {n : ℕ} (hn : n ≤ 5)
    {j : TransitiveGroupIndex n} {G : Subgroup (Perm (Fin n))} (h : TransitiveGroupLabel j G) :
    Group.IsSolvable G ↔ n ≠ 5 ∨ (j : ℕ) < 3 := by
  rw [h.isSolvable_iff, isSolvable_referenceSubgroup_iff hn]

/-- **Solvable transitive subgroups of `S₅`.** A transitive subgroup of the symmetric group on
five points is solvable if and only if it is contained in a conjugate of the Frobenius reference
subgroup `5T3`. -/
theorem isSolvable_iff_exists_le_map_conj_referenceSubgroup_five_two
    (G : Subgroup (Perm (Fin 5))) [IsPretransitive G (Fin 5)] :
    Group.IsSolvable G ↔
      ∃ τ : Perm (Fin 5),
        G ≤ (referenceSubgroup 5 ⟨2, by simp⟩).map (MulAut.conj τ).toMonoidHom := by
  constructor
  · intro hG
    obtain ⟨j, hj⟩ := exists_transitiveGroupLabel_five G
    obtain ⟨j, hjlt⟩ := j
    rw [numTransitiveGroups_five] at hjlt
    interval_cases j
    · exact hj.exists_le_map_conj_of_le
        referenceSubgroup_five_zero_le_referenceSubgroup_five_two
    · exact hj.exists_le_map_conj_of_le
        referenceSubgroup_five_one_le_referenceSubgroup_five_two
    · exact hj.exists_le_map_conj_of_le le_rfl
    · exact (not_isSolvable_referenceSubgroup_five_three (hj.isSolvable_iff.mp hG)).elim
    · exact (not_isSolvable_referenceSubgroup_five_four (hj.isSolvable_iff.mp hG)).elim
  · rintro ⟨τ, hG⟩
    have hF : Group.IsSolvable (referenceSubgroup 5 ⟨2, by simp⟩) :=
      isSolvable_referenceSubgroup_five_two
    have hconj : Group.IsSolvable
        ((referenceSubgroup 5 ⟨2, by simp⟩).map (MulAut.conj τ).toMonoidHom) := by
      exact ((MulAut.conj τ).subgroupMap (referenceSubgroup 5 ⟨2, by simp⟩)).isSolvable_congr.mp hF
    let _ : Group.IsSolvable
        ((referenceSubgroup 5 ⟨2, by simp⟩).map (MulAut.conj τ).toMonoidHom) := hconj
    exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hG)

/-- **The solvability column of the transitive groups of degree six.** A reference subgroup of
degree six is solvable exactly when its label is not one of the primitive labels `6T12`, `6T14`,
`6T15` and `6T16`. The label index is zero-based. -/
theorem isSolvable_referenceSubgroup_six_iff (j : TransitiveGroupIndex 6) :
    Group.IsSolvable (referenceSubgroup 6 j) ↔ (j : ℕ) < 11 ∨ (j : ℕ) = 12 := by
  have := isPretransitive_referenceSubgroup 6 j
  rw [isSolvable_iff_not_isPreprimitive_of_natCard_eq_six (Nat.card_fin 6),
    isPreprimitive_referenceSubgroup_six_iff]
  omega

/-- A labelled subgroup of degree six is solvable exactly when its label is not one of the
primitive labels `6T12`, `6T14`, `6T15` and `6T16`. The label index is zero-based. -/
theorem TransitiveGroupLabel.isSolvable_iff_label_six {j : TransitiveGroupIndex 6}
    {G : Subgroup (Perm (Fin 6))} (h : TransitiveGroupLabel j G) :
    Group.IsSolvable G ↔ (j : ℕ) < 11 ∨ (j : ℕ) = 12 := by
  rw [h.isSolvable_iff, isSolvable_referenceSubgroup_six_iff]

end TauCeti
