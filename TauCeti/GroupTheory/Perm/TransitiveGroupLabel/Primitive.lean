/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.Classification
import TauCeti.GroupTheory.GroupAction.Primitive.Basic
import TauCeti.GroupTheory.Perm.SylowFour
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# Primitivity of the transitive groups of degree at most seven

The reference subgroups `TauCeti.referenceSubgroup` of degree at most seven represent the
transitive subgroups of the symmetric groups on at most seven points. This file determines which of
them act primitively.

In prime degree every transitive group is primitive, which settles the degrees two, three, five
and seven, and the one-point action of degree one is primitive by Mathlib's convention. In degree
four, the alternating group `4T4` and the symmetric group `4T5` are primitive, while the cyclic
group `4T1`, the Klein four-group `4T2` and the dihedral group `4T3` are not: the dihedral group
of order eight is the image of the imprimitive wreath product `C₂ ≀ S₂`, which preserves a
partition of the four points into two pairs, and the other two groups lie inside it.

In degree six exactly `6T12`, `6T14`, `6T15` and `6T16` are primitive. Each of the other twelve
rows preserves one of the partitions `{{0, 3}, {1, 4}, {2, 5}}` and `{{0, 2, 4}, {1, 3, 5}}` of the
six points by residues modulo three or modulo two, which is checked on its generators. The groups
`6T12` and `6T14` contain the five-cycle `(0 1 2 3 5)`, which fixes `4` and permutes the other
five points cyclically, so the stabilizer of `4` is transitive on the other points and the group
is doubly transitive, hence primitive.

Primitivity of a permutation group with a transitive-group label depends only on the label
(`TauCeti.TransitiveGroupLabel.isPreprimitive_iff`), so the table applies to every transitive
subgroup of degree at most five and to every labelled subgroup of degree six or seven.

## Main results

* `TauCeti.isPreprimitive_referenceSubgroup_of_prime`: in prime degree every reference subgroup
  is primitive.
* `TauCeti.not_isPreprimitive_referenceSubgroup_four_two`, with its companions for `4T1` and
  `4T2`: the three imprimitive quartic labels.
* `TauCeti.isPreprimitive_referenceSubgroup_four_iff`: in degree four exactly `4T4` and `4T5`
  are primitive.
* `TauCeti.isPreprimitive_referenceSubgroup_iff`: the primitivity column of the table of
  transitive groups of degree at most five.
* `TauCeti.TransitiveGroupLabel.isPreprimitive_iff_ne_four_or_three_le`: a permutation group
  with a label of degree at most five is primitive exactly when its label is not `4T1`, `4T2` or
  `4T3`.
* `TauCeti.isPreprimitive_referenceSubgroup_six_iff`: in degree six exactly `6T12`, `6T14`,
  `6T15` and `6T16` are primitive.
* `TauCeti.TransitiveGroupLabel.isPreprimitive_iff_label_six`: a permutation group with a label of
  degree six is primitive exactly when its label is `6T12`, `6T14`, `6T15` or `6T16`.

## References

* J. H. Conway, A. Hulpke and J. McKay, *On transitive permutation groups*, LMS J. Comput. Math.
  1 (1998), 1–8, Table 2.
* LMFDB, *Transitive groups*, entries of degree six.
-/

public section

open Equiv Equiv.Perm MulAction

namespace TauCeti

/-- In degree one the unique reference subgroup acts primitively on the single point. -/
theorem isPreprimitive_referenceSubgroup_one (j : TransitiveGroupIndex 1) :
    IsPreprimitive (referenceSubgroup 1 j) (Fin 1) :=
  IsPreprimitive.of_subsingleton

/-- **In prime degree every reference subgroup is primitive**, being transitive on a set of prime
cardinality. -/
theorem isPreprimitive_referenceSubgroup_of_prime {n : ℕ} (hn : n.Prime)
    (j : TransitiveGroupIndex n) : IsPreprimitive (referenceSubgroup n j) (Fin n) :=
  haveI := isPretransitive_referenceSubgroup n j
  IsPreprimitive.of_prime_card (by rwa [Nat.card_fin])

/-- The reference subgroup of `4T3`, the dihedral group of order eight, is not primitive: it is
conjugate to the image of the imprimitive wreath product `C₂ ≀ S₂`, which preserves a partition
of the four points into two pairs. -/
theorem not_isPreprimitive_referenceSubgroup_four_two :
    ¬ IsPreprimitive (referenceSubgroup 4 ⟨2, by simp⟩) (Fin 4) := by
  rw [← transitiveGroupLabel_wreathTwoToPermFour.isPreprimitive_iff]
  exact not_isPreprimitive_range_wreathTwoToPermFour

/-- The reference subgroup of `4T1`, the cyclic group of order four, is not primitive: it lies in
the dihedral group of `4T3`. -/
theorem not_isPreprimitive_referenceSubgroup_four_zero :
    ¬ IsPreprimitive (referenceSubgroup 4 ⟨0, by simp⟩) (Fin 4) := fun _ =>
  not_isPreprimitive_referenceSubgroup_four_two
    (IsPreprimitive.of_le referenceSubgroup_four_zero_le_referenceSubgroup_four_two)

/-- The reference subgroup of `4T2`, the Klein four-group, is not primitive: it lies in the
dihedral group of `4T3`. -/
theorem not_isPreprimitive_referenceSubgroup_four_one :
    ¬ IsPreprimitive (referenceSubgroup 4 ⟨1, by simp⟩) (Fin 4) := fun _ =>
  not_isPreprimitive_referenceSubgroup_four_two
    (IsPreprimitive.of_le referenceSubgroup_four_one_le_referenceSubgroup_four_two)

/-- The reference subgroup of `4T4`, the alternating group, is primitive. -/
theorem isPreprimitive_referenceSubgroup_four_three :
    IsPreprimitive (referenceSubgroup 4 ⟨3, by simp⟩) (Fin 4) := by
  rw [referenceSubgroup_four_three]
  exact alternatingGroup.isPreprimitive_of_three_le_card (Fin 4) (by simp)

/-- The reference subgroup of `4T5`, the symmetric group, is primitive. -/
theorem isPreprimitive_referenceSubgroup_four_four :
    IsPreprimitive (referenceSubgroup 4 ⟨4, by simp⟩) (Fin 4) := by
  rw [referenceSubgroup_four_four]
  have := alternatingGroup.isPreprimitive_of_three_le_card (Fin 4) (by simp)
  exact IsPreprimitive.of_le (H := alternatingGroup (Fin 4)) le_top

/-- **The primitive quartic labels.** Of the five transitive subgroups of the symmetric group on
four points, the alternating group of `4T4` and the symmetric group of `4T5` are primitive, and
the cyclic, Klein four and dihedral groups of `4T1`, `4T2` and `4T3` are not. -/
theorem isPreprimitive_referenceSubgroup_four_iff (j : TransitiveGroupIndex 4) :
    IsPreprimitive (referenceSubgroup 4 j) (Fin 4) ↔ 3 ≤ (j : ℕ) := by
  obtain ⟨a, ha⟩ := j
  rw [numTransitiveGroups_four] at ha
  interval_cases a
  · exact iff_of_false not_isPreprimitive_referenceSubgroup_four_zero (by simp)
  · exact iff_of_false not_isPreprimitive_referenceSubgroup_four_one (by simp)
  · exact iff_of_false not_isPreprimitive_referenceSubgroup_four_two (by simp)
  · exact iff_of_true isPreprimitive_referenceSubgroup_four_three (by simp)
  · exact iff_of_true isPreprimitive_referenceSubgroup_four_four (by simp)

/-- **The primitivity column of the table of transitive groups of degree at most five.** A
reference subgroup of degree at most five acts primitively unless its label is one of `4T1`, `4T2`
and `4T3`. The degree bound is needed: the reference subgroup of `6T6` is imprimitive. -/
@[simp]
theorem isPreprimitive_referenceSubgroup_iff :
    ∀ {n : ℕ} (_ : n ≤ 5) (j : TransitiveGroupIndex n),
      IsPreprimitive (referenceSubgroup n j) (Fin n) ↔ n ≠ 4 ∨ 3 ≤ (j : ℕ)
  | 0, _, j => (lt_irrefl 0 (pos_of_transitiveGroupIndex j)).elim
  | 1, _, j => iff_of_true (isPreprimitive_referenceSubgroup_one j) (Or.inl (by decide))
  | 2, _, j =>
    iff_of_true (isPreprimitive_referenceSubgroup_of_prime Nat.prime_two j) (Or.inl (by decide))
  | 3, _, j =>
    iff_of_true (isPreprimitive_referenceSubgroup_of_prime Nat.prime_three j)
      (Or.inl (by decide))
  | 4, _, j => (isPreprimitive_referenceSubgroup_four_iff j).trans (by simp)
  | 5, _, j =>
    iff_of_true (isPreprimitive_referenceSubgroup_of_prime Nat.prime_five j)
      (Or.inl (by decide))
  | _ + 6, hn, _ => by omega

/-- A permutation group with a transitive-group label of degree at most five acts primitively
exactly when its label is not one of `4T1`, `4T2` and `4T3`. -/
theorem TransitiveGroupLabel.isPreprimitive_iff_ne_four_or_three_le {n : ℕ} (hn : n ≤ 5)
    {j : TransitiveGroupIndex n} {G : Subgroup (Perm (Fin n))} (h : TransitiveGroupLabel j G) :
    IsPreprimitive G (Fin n) ↔ n ≠ 4 ∨ 3 ≤ (j : ℕ) := by
  rw [h.isPreprimitive_iff, isPreprimitive_referenceSubgroup_iff hn]

/-- A degree-six reference subgroup generated by permutations preserving the partition of the six
points by their residues modulo `m`, for `m = 2` or `m = 3`, is not primitive: the points
congruent to `0` form a block with two or three elements. -/
private theorem not_isPreprimitive_referenceSubgroup_six {j : TransitiveGroupIndex 6} {m : ℕ}
    (hm : m = 2 ∨ m = 3) (S : Finset (Perm (Fin 6)))
    (hS : ∀ σ ∈ S, ∀ x y : Fin 6, (σ x : ℕ) % m = (σ y : ℕ) % m ↔ (x : ℕ) % m = (y : ℕ) % m)
    (hj : referenceSubgroup 6 j = Subgroup.closure (S : Set (Perm (Fin 6)))) :
    ¬ IsPreprimitive (referenceSubgroup 6 j) (Fin 6) := by
  rw [hj]
  intro hprim
  -- `hS` gives the hypothesis of the block criterion, as `σ • x` is `σ x` by definition.
  have hB := isBlock_closure_preimage_singleton (f := fun x : Fin 6 ↦ (x : ℕ) % m)
    (fun σ hσ ↦ hS σ (Finset.mem_coe.mp hσ)) 0
  rcases hprim.isTrivialBlock_of_isBlock hB with h | h <;> rcases hm with rfl | rfl
  · exact absurd (h (show (0 : Fin 6) ∈ _ by simp) (show (2 : Fin 6) ∈ _ by simp)) (by decide)
  · exact absurd (h (show (0 : Fin 6) ∈ _ by simp) (show (3 : Fin 6) ∈ _ by simp)) (by decide)
  · simpa using h.ge (Set.mem_univ (1 : Fin 6))
  · simpa using h.ge (Set.mem_univ (1 : Fin 6))

/-- A transitive subgroup of `Equiv.Perm (Fin 6)` containing the five-cycle `(0 1 2 3 5)` is
primitive: the powers of the five-cycle fix `4` and move any other point to any other, so the
group is doubly transitive. -/
private theorem isPreprimitive_of_mem_six (G : Subgroup (Perm (Fin 6)))
    [IsPretransitive G (Fin 6)] (hc : c[0, 1, 2, 3, 5] ∈ G) : IsPreprimitive G (Fin 6) := by
  have hcycle : ∀ x y : Fin 6, x ≠ 4 → y ≠ 4 →
      ∃ k : Fin 5, ((c[0, 1, 2, 3, 5] : Perm (Fin 6)) ^ (k : ℕ)) x = y := by
    decide
  have hfix : (c[0, 1, 2, 3, 5] : Perm (Fin 6)) 4 = 4 := by decide
  refine isPreprimitive_of_is_two_pretransitive
    ((SubMulAction.ofStabilizer.isMultiplyPretransitive (a := (4 : Fin 6))).mpr ?_)
  rw [is_one_pretransitive_iff]
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨k, hk⟩ := hcycle x y x.property y.property
  refine ⟨⟨⟨_, G.pow_mem hc k⟩, ?_⟩, Subtype.ext ?_⟩
  · rw [mem_stabilizer_iff, Subgroup.mk_smul, Perm.smul_def,
      Perm.pow_apply_eq_self_of_apply_eq_self hfix]
  · simpa only [SubMulAction.val_smul, Subgroup.mk_smul, Perm.smul_def] using hk

/-- **The primitivity column of the transitive groups of degree six.** Of the sixteen reference
subgroups `referenceSubgroup 6 j`, one for each conjugacy class of transitive subgroups of the
symmetric group on six points, exactly `6T12`, `6T14`, `6T15` and `6T16` act primitively. The label
index is zero-based. -/
theorem isPreprimitive_referenceSubgroup_six_iff (j : TransitiveGroupIndex 6) :
    IsPreprimitive (referenceSubgroup 6 j) (Fin 6) ↔ (j : ℕ) = 11 ∨ 13 ≤ (j : ℕ) := by
  have := isPretransitive_referenceSubgroup 6 j
  obtain ⟨a, ha⟩ := j
  have ha' : a < 16 := by simpa using ha
  interval_cases a
  -- The imprimitive rows preserve the partition by residues modulo three or modulo two.
  · exact iff_of_false (not_isPreprimitive_referenceSubgroup_six (m := 3) (by simp)
      {finRotate 6} (by decide +kernel) (by simp)) (by simp)
  · exact iff_of_false (not_isPreprimitive_referenceSubgroup_six (m := 2) (by simp)
      {c[0, 2, 4] * c[1, 3, 5], c[0, 3] * c[1, 2] * c[4, 5]}
      (by decide +kernel) (by simp)) (by simp)
  · exact iff_of_false (not_isPreprimitive_referenceSubgroup_six (m := 2) (by simp)
      {finRotate 6, c[0, 3] * c[1, 2] * c[4, 5]} (by decide +kernel) (by simp)) (by simp)
  · exact iff_of_false (not_isPreprimitive_referenceSubgroup_six (m := 3) (by simp)
      {c[0, 3] * c[1, 4], c[0, 2, 4] * c[1, 3, 5]} (by decide +kernel) (by simp)) (by simp)
  · exact iff_of_false (not_isPreprimitive_referenceSubgroup_six (m := 2) (by simp)
      {c[1, 3, 5], c[0, 3] * c[1, 4] * c[2, 5]} (by decide +kernel) (by simp)) (by simp)
  · exact iff_of_false (not_isPreprimitive_referenceSubgroup_six (m := 3) (by simp)
      {c[2, 5], c[0, 2, 4] * c[1, 3, 5]} (by decide +kernel) (by simp)) (by simp)
  · exact iff_of_false (not_isPreprimitive_referenceSubgroup_six (m := 3) (by simp)
      {c[0, 3] * c[1, 4], c[0, 2, 4] * c[1, 3, 5], c[0, 4] * c[1, 3]}
      (by decide +kernel) (by simp)) (by simp)
  · exact iff_of_false (not_isPreprimitive_referenceSubgroup_six (m := 3) (by simp)
      {c[0, 3] * c[1, 4], c[0, 2, 4] * c[1, 3, 5], c[0, 4] * c[1, 3] * c[2, 5]}
      (by decide +kernel) (by simp)) (by simp)
  · exact iff_of_false (not_isPreprimitive_referenceSubgroup_six (m := 2) (by simp)
      {c[1, 3, 5], c[0, 4] * c[1, 3], c[0, 3] * c[1, 4] * c[2, 5]}
      (by decide +kernel) (by simp)) (by simp)
  · exact iff_of_false (not_isPreprimitive_referenceSubgroup_six (m := 2) (by simp)
      {c[1, 3, 5], c[0, 4] * c[1, 3], c[0, 3, 4, 1] * c[2, 5]}
      (by decide +kernel) (by simp)) (by simp)
  · exact iff_of_false (not_isPreprimitive_referenceSubgroup_six (m := 3) (by simp)
      {c[2, 5], c[0, 2, 4] * c[1, 3, 5], c[0, 4] * c[1, 3]}
      (by decide +kernel) (by simp)) (by simp)
  · refine iff_of_true (isPreprimitive_of_mem_six _ ?_) (by simp)
    rw [referenceSubgroup_six_eleven]
    exact Subgroup.subset_closure (by simp)
  · exact iff_of_false (not_isPreprimitive_referenceSubgroup_six (m := 2) (by simp)
      {c[1, 3, 5], c[1, 3], c[0, 3] * c[1, 4] * c[2, 5]} (by decide +kernel) (by simp)) (by simp)
  · refine iff_of_true (isPreprimitive_of_mem_six _ ?_) (by simp)
    rw [referenceSubgroup_six_thirteen]
    exact Subgroup.subset_closure (by simp)
  · refine iff_of_true ?_ (by simp)
    rw [referenceSubgroup_six_fourteen]
    exact alternatingGroup.isPreprimitive_of_three_le_card (Fin 6) (by simp)
  · refine iff_of_true ?_ (by simp)
    rw [referenceSubgroup_six_fifteen]
    have := alternatingGroup.isPreprimitive_of_three_le_card (Fin 6) (by simp)
    exact IsPreprimitive.of_le (H := alternatingGroup (Fin 6)) le_top

/-- A labelled subgroup of degree six acts primitively exactly when its label is `6T12`, `6T14`,
`6T15` or `6T16`. The label index is zero-based. -/
theorem TransitiveGroupLabel.isPreprimitive_iff_label_six {j : TransitiveGroupIndex 6}
    {G : Subgroup (Perm (Fin 6))} (h : TransitiveGroupLabel j G) :
    IsPreprimitive G (Fin 6) ↔ (j : ℕ) = 11 ∨ 13 ≤ (j : ℕ) := by
  rw [h.isPreprimitive_iff, isPreprimitive_referenceSubgroup_six_iff]

end TauCeti
