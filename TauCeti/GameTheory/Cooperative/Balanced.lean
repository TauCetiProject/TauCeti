/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Design.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
public import Mathlib.Order.Partition.Finpartition
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Balanced coalition weights

A nonnegative weight on the coalitions of a finite player set is balanced when the weights
of the coalitions containing each player sum to one. Double counting then turns weighted
coalition payoffs into the total payoff. This is the algebra behind the balancedness criterion
for nonemptiness of a cooperative game's core.

The empty coalition has an arbitrary nonnegative weight. The balanced weights form a closed
convex set; its slice with zero empty-coalition weight is compact. Every balanced weight is
the sum of a weight in this slice and a nonnegative weight supported at the empty coalition.

## References

* L. S. Shapley, *On balanced sets and cores*, RAND RM-4601-PR (1965), Section 1.
* K. Jain and M. Mahdian, *Cost sharing*, in *Algorithmic game theory* (2007), Definition 15.5.
-/

public section

open scoped BigOperators
open Finset

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nonnegative coalition weights covering each player with total weight one.
The empty coalition's weight is nonnegative but occurs in no covering equation. -/
structure IsBalanced (w : Finset ι → ℝ) : Prop where
  /-- Every coalition has nonnegative weight. -/
  nonneg : ∀ S, 0 ≤ w S
  /-- The coalitions containing a fixed player have total weight one. -/
  sum_eq_one : ∀ i, ∑ S : Finset ι with i ∈ S, w S = 1

/-- Characterization by nonnegativity and the player covering equations. -/
theorem isBalanced_iff {w : Finset ι → ℝ} :
    IsBalanced w ↔ (∀ S, 0 ≤ w S) ∧ ∀ i, ∑ S : Finset ι with i ∈ S, w S = 1 :=
  ⟨fun h ↦ ⟨h.nonneg, h.sum_eq_one⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Balance expressed as a nonnegative combination of coalition incidence vectors giving the
all-ones vector. -/
theorem isBalanced_iff_sum_smul_eq_one {w : Finset ι → ℝ} :
    IsBalanced w ↔ 0 ≤ w ∧ ∑ S, w S • (Design.incMatrix ℝ (· ∈ ·)).col S = (1 : ι → ℝ) := by
  simp only [isBalanced_iff, Pi.le_def, funext_iff, Pi.zero_apply, Pi.one_apply,
    Design.sum_smul_incMatrix_col_apply]

namespace IsBalanced

variable {w : Finset ι → ℝ}

/-- Double counting balanced coalition payoffs gives the total payoff. -/
theorem sum_mul_sum (hw : IsBalanced w) (x : ι → ℝ) :
    ∑ S : Finset ι, w S * ∑ i ∈ S, x i = ∑ i, x i := by
  have hsum (S : Finset ι) :
      w S * ∑ i ∈ S, x i = ∑ i : ι, if i ∈ S then w S * x i else 0 := by
    simp [Finset.mul_sum]
  simp_rw [hsum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter, ← Finset.sum_mul, hw.sum_eq_one, one_mul]

/-- Every nonempty coalition has weight at most one. -/
theorem le_one (hw : IsBalanced w) {S : Finset ι} (hS : S.Nonempty) : w S ≤ 1 := by
  obtain ⟨i, hi⟩ := hS
  calc
    w S ≤ ∑ T : Finset ι with i ∈ T, w T :=
      Finset.single_le_sum (fun T _ ↦ hw.nonneg T) (by simp [hi])
    _ = 1 := hw.sum_eq_one i

/-- Replacing the empty-coalition weight preserves balancedness exactly when the new value
is nonnegative. -/
@[simp]
theorem update_empty_iff (hw : IsBalanced w) (c : ℝ) :
    IsBalanced (Function.update w ∅ c) ↔ 0 ≤ c := by
  constructor
  · intro h
    simpa using h.nonneg ∅
  · intro hc
    refine ⟨fun S ↦ ?_, fun i ↦ ?_⟩
    · by_cases hS : S = ∅ <;> simp [hS, hc, hw.nonneg]
    · convert hw.sum_eq_one i using 1
      apply Finset.sum_congr rfl
      intro S hS
      exact Function.update_of_ne (Finset.ne_empty_of_mem (Finset.mem_filter.mp hS).2) _ _

/-- Remove the empty-coalition weight to obtain a normalized balanced weight. -/
theorem update_empty_zero (hw : IsBalanced w) :
    IsBalanced (Function.update w ∅ 0) :=
  (hw.update_empty_iff 0).mpr le_rfl

/-- Every balanced weight splits into its normalized part and a nonnegative mass at the empty
coalition. The formula uses Mathlib's point-supported function. -/
theorem exists_empty_eq_zero (hw : IsBalanced w) :
    ∃ z : Finset ι → ℝ, IsBalanced z ∧ z ∅ = 0 ∧ w = z + Pi.single ∅ (w ∅) := by
  refine ⟨Function.update w ∅ 0, hw.update_empty_zero, by simp, ?_⟩
  ext S
  by_cases hS : S = ∅ <;> simp [hS]

end IsBalanced

/-- The set of balanced weights is convex. -/
theorem convex_setOf_isBalanced : Convex ℝ {w : Finset ι → ℝ | IsBalanced w} := by
  intro w hw z hz a b ha hb hab
  refine ⟨fun S ↦ add_nonneg (mul_nonneg ha (hw.nonneg S))
    (mul_nonneg hb (hz.nonneg S)), fun i ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hw.sum_eq_one, hz.sum_eq_one, mul_one, hab]

/-- Balanced weights form a closed subset of the finite-dimensional weight space. -/
theorem isClosed_setOf_isBalanced : IsClosed {w : Finset ι → ℝ | IsBalanced w} := by
  simp only [isBalanced_iff, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun S ↦ isClosed_le continuous_const (continuous_apply S)).inter
    (isClosed_iInter fun i ↦ isClosed_eq
      (continuous_finsetSum _ fun S _ ↦ continuous_apply S) continuous_const)

/-- The balanced weights having zero weight at the empty coalition form a compact set. -/
theorem isCompact_setOf_isBalanced_empty_eq_zero :
    IsCompact {w : Finset ι → ℝ | IsBalanced w ∧ w ∅ = 0} := by
  apply (isCompact_Icc : IsCompact (Set.Icc (0 : Finset ι → ℝ) 1)).of_isClosed_subset
    (isClosed_setOf_isBalanced.inter (isClosed_eq (continuous_apply ∅) continuous_const))
  intro w hw
  refine ⟨hw.1.nonneg, fun S ↦ ?_⟩
  by_cases hS : S = ∅
  · have hzero : w ∅ = 0 := hw.2
    rw [hS, hzero]
    exact zero_le_one
  · exact hw.1.le_one (Finset.ne_empty_iff_nonempty.mp hS)

/-- With no players the only restrictions on balanced weights are their nonnegativity. -/
@[simp]
theorem isBalanced_iff_of_isEmpty [IsEmpty ι] {w : Finset ι → ℝ} :
    IsBalanced w ↔ 0 ≤ w ∅ := by
  simp only [isBalanced_iff]
  constructor
  · exact fun h ↦ h.1 ∅
  · intro h
    exact ⟨fun S ↦ by rw [Subsingleton.elim S ∅]; exact h, fun i ↦ isEmptyElim i⟩

/-- Giving every coalition of size `k` the reciprocal of the number of such coalitions
containing a fixed player produces balanced weights. -/
theorem isBalanced_card {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Fintype.card ι) :
    IsBalanced (fun S : Finset ι ↦
      if S.card = k then 1 / ((Fintype.card ι - 1).choose (k - 1) : ℝ) else 0) := by
  refine ⟨fun S ↦ by positivity, fun i ↦ ?_⟩
  have hcard :
      ({S : Finset ι | i ∈ S ∧ S.card = k} : Finset (Finset ι)).card =
        (Fintype.card ι - 1).choose (k - 1) := by
    have h := Finset.card_filter_powersetCard_subset {i} (Finset.univ : Finset ι) k
      (Finset.subset_univ _) (by simpa using hk)
    have heq : ({S : Finset ι | i ∈ S ∧ S.card = k} : Finset (Finset ι)) =
        ((Finset.univ : Finset ι).powersetCard k).filter ({i} ⊆ ·) := by
      ext S
      simp [and_comm]
    simpa [heq] using h
  have hpos : 0 < ((Fintype.card ι - 1).choose (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hkn 1)
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, one_div]
  have heq : ((Finset.univ.filter fun S : Finset ι ↦ i ∈ S).filter
      fun S ↦ S.card = k) = ({S : Finset ι | i ∈ S ∧ S.card = k} :
        Finset (Finset ι)) := by
    ext S
    simp
  rw [heq, hcard, mul_inv_cancel₀ hpos.ne']

end TauCeti

namespace Finpartition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The indicator of the blocks of a partition of all players is balanced. -/
theorem isBalanced_indicator (P : Finpartition (Finset.univ : Finset ι)) :
    TauCeti.IsBalanced (fun S ↦ if S ∈ P.parts then 1 else 0) := by
  refine ⟨fun S ↦ by split_ifs <;> norm_num, fun i ↦ ?_⟩
  obtain ⟨S, ⟨hS, hiS⟩, huniq⟩ := P.existsUnique_mem (Finset.mem_univ i)
  rw [Finset.sum_eq_single S]
  · simp [hS]
  · intro T hT hTS
    have hnot : T ∉ P.parts := fun h ↦ hTS (huniq T ⟨h, (Finset.mem_filter.mp hT).2⟩)
    simp [hnot]
  · simp [hiS]

end Finpartition

namespace TauCeti

/-! Concrete balanced weights and failures of the balance conditions. -/

example : IsBalanced (fun S : Finset (Fin 3) ↦ if S.card = 2 then (1 / 2 : ℝ) else 0) := by
  simpa using (isBalanced_card (ι := Fin 3) (k := 2) (by decide) (by decide))

example : ¬ IsBalanced (fun S : Finset (Fin 3) ↦ if S.card = 2 then (1 : ℝ) else 0) := by
  intro h
  have hh := h.sum_eq_one 0
  norm_num [← Finset.powerset_univ, Fin.univ_succ, Finset.powerset_insert] at hh
  revert hh
  decide

example : IsBalanced (fun S : Finset (Fin 3) ↦
    if S = {0} ∨ S = {1, 2} then (1 : ℝ) else 0) := by
  refine ⟨fun S ↦ by split_ifs <;> norm_num, fun i ↦ ?_⟩
  fin_cases i <;>
    norm_num [← Finset.powerset_univ, Fin.univ_succ, Finset.powerset_insert] <;> decide

example :
    (∀ i : Fin 2, ∑ S : Finset (Fin 2) with i ∈ S,
      (if S = {0, 1} then (2 : ℝ) else if S.Nonempty then -1 else 0) = 1) ∧
    ¬ IsBalanced (fun S : Finset (Fin 2) ↦
      if S = {0, 1} then (2 : ℝ) else if S.Nonempty then -1 else 0) := by
  have hfin : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  constructor
  · intro i
    fin_cases i <;> norm_num [hfin, Finset.sum_filter, Finset.ext_iff, Fin.forall_fin_two]
  · intro h
    have hh := h.nonneg {0}
    have hne : ({0} : Finset (Fin 2)) ≠ {0, 1} := by decide
    norm_num [hne] at hh

example (a b : ℝ) : ¬ IsBalanced (fun S : Finset (Fin 3) ↦
    if S = {0, 1} then a else if S = {1, 2} then b else 0) := by
  have hfin : (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  intro h
  have h0 := h.sum_eq_one 0
  have h1 := h.sum_eq_one 1
  have h2 := h.sum_eq_one 2
  norm_num [hfin, Finset.sum_filter, Finset.ext_iff, Fin.forall_fin_succ] at h0 h1 h2
  linarith

end TauCeti
