/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finset.ProductWeight

/-!
# Coherent systems and the reliability function

A system on a finite type `ι` of components is the family `W : Finset (Finset ι)` of its working
sets: the system works when the set of working components is in `W`. The system is closed
upwards when `W` is an upper set, and coherent when it is closed upwards and every component is
relevant. When component `i` works with probability `p i`, independently of the others, the
system works with probability `reliability W p`.

## Main definitions

* `TauCeti.Reliability.IsCoherent`: the family of working sets is an upper set and every
  component is relevant.
* `TauCeti.Reliability.IsMonotoneSystem`: the family of working sets is an upper set, the empty
  set fails and the full set works.
* `TauCeti.Reliability.parallelSystem`: the parallel system, whose working sets are the nonempty
  sets.
* `TauCeti.Reliability.reliability`: the reliability function
  `∑ s ∈ W, (∏ i ∈ s, p i) * ∏ i ∈ sᶜ, (1 - p i)`, for every `p : ι → ℝ`.

## Main statements

* `TauCeti.Reliability.IsCoherent.exists_notMem_insert_mem`,
  `TauCeti.Reliability.IsMonotoneSystem.isUpperSet`,
  `TauCeti.Reliability.IsMonotoneSystem.empty_notMem`,
  `TauCeti.Reliability.IsMonotoneSystem.univ_mem`: the parts of the definitions of a coherent
  system and of a monotone system.
* `TauCeti.Reliability.isCoherent_singleton_univ`,
  `TauCeti.Reliability.isCoherent_parallelSystem`: the series system and the parallel system are
  coherent.
* `TauCeti.Reliability.reliability_eq_mul_update_one_add_mul_update_zero`: the pivotal
  decomposition `h p = p i * h (update p i 1) + (1 - p i) * h (update p i 0)`, for every real `p`.
* `TauCeti.Reliability.reliability_nonneg`, `TauCeti.Reliability.reliability_le_one`: the
  reliability function takes values in `[0, 1]` on `[0, 1]^ι`.
* `TauCeti.Reliability.reliability_indicator_one`: at the indicator vector of a set `s`, the
  reliability function is `1` when `s` is a working set and `0` otherwise.
* `TauCeti.Reliability.reliability_singleton_univ`,
  `TauCeti.Reliability.reliability_parallelSystem`: the reliability functions of the series system
  and of the parallel system.
* `TauCeti.Reliability.reliability_mono`: for a system closed upwards, the reliability function
  is monotone on `[0, 1]^ι`.
* `TauCeti.Reliability.reliability_update_zero_lt_one_of_isUpperSet`: for a system closed
  upwards in which component `i` is relevant, the value with coordinate `i` set to `0` is
  strictly smaller than the value with coordinate `i` set to `1`, for `p j ∈ (0, 1)`, `j ≠ i`.
* `TauCeti.Reliability.reliability_update_zero_lt_one`: for a coherent system and `p j ∈ (0, 1)`
  for every `j ≠ i`, the value with coordinate `i` set to `0` is strictly smaller than the value
  with coordinate `i` set to `1`.

## References

* P. Y. Mteza, *Bounds for the reliability of binary coherent systems*, MSc dissertation,
  University of the Witwatersrand, 2013, http://hdl.handle.net/10539/13430:
  Section 2.3 Lemma 1, Section 2.10.2 Corollary 2.
* J. Brown, L. Mol, *The shape of node reliability*, arXiv:1703.10573v1, Section 1, p. 2.
-/

public section

open Finset Function Set

namespace TauCeti.Reliability

variable {ι : Type*}

/-- A coherent system: the family of working sets is closed upwards and every component is
relevant, that is, some set without it fails and works once it is added. -/
def IsCoherent [DecidableEq ι] (W : Finset (Finset ι)) : Prop :=
  IsUpperSet (W : Set (Finset ι)) ∧ ∀ i, ∃ s, i ∉ s ∧ s ∉ W ∧ insert i s ∈ W

/-- A monotone system: the family of working sets is closed upwards, the empty set fails and the
full set works. Components need not be relevant. -/
def IsMonotoneSystem [Fintype ι] (W : Finset (Finset ι)) : Prop :=
  IsUpperSet (W : Set (Finset ι)) ∧ ∅ ∉ W ∧ Finset.univ ∈ W

/-- Unfolding lemma for `IsCoherent`. -/
theorem isCoherent_iff [DecidableEq ι] {W : Finset (Finset ι)} :
    IsCoherent W ↔
      IsUpperSet (W : Set (Finset ι)) ∧ ∀ i, ∃ s, i ∉ s ∧ s ∉ W ∧ insert i s ∈ W :=
  (Iff.rfl)

/-- Unfolding lemma for `IsMonotoneSystem`. -/
theorem isMonotoneSystem_iff [Fintype ι] {W : Finset (Finset ι)} :
    IsMonotoneSystem W ↔ IsUpperSet (W : Set (Finset ι)) ∧ ∅ ∉ W ∧ Finset.univ ∈ W :=
  (Iff.rfl)

/-- The family of working sets of a coherent system is closed upwards. -/
theorem IsCoherent.isUpperSet [DecidableEq ι] {W : Finset (Finset ι)} (hW : IsCoherent W) :
    IsUpperSet (W : Set (Finset ι)) :=
  hW.1

/-- In a coherent system every component `i` is relevant: some set without `i` fails and works
once `i` is added. -/
theorem IsCoherent.exists_notMem_insert_mem [DecidableEq ι] {W : Finset (Finset ι)}
    (hW : IsCoherent W) (i : ι) : ∃ s, i ∉ s ∧ s ∉ W ∧ insert i s ∈ W :=
  hW.2 i

/-- The family of working sets of a monotone system is closed upwards. -/
theorem IsMonotoneSystem.isUpperSet [Fintype ι] {W : Finset (Finset ι)}
    (hW : IsMonotoneSystem W) : IsUpperSet (W : Set (Finset ι)) :=
  hW.1

/-- In a monotone system the empty set fails. -/
theorem IsMonotoneSystem.empty_notMem [Fintype ι] {W : Finset (Finset ι)}
    (hW : IsMonotoneSystem W) : ∅ ∉ W :=
  hW.2.1

/-- In a monotone system the full set works. -/
theorem IsMonotoneSystem.univ_mem [Fintype ι] {W : Finset (Finset ι)}
    (hW : IsMonotoneSystem W) : Finset.univ ∈ W :=
  hW.2.2

/-- A coherent system on a nonempty type of components is a monotone system. -/
theorem IsCoherent.isMonotoneSystem [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {W : Finset (Finset ι)} (hW : IsCoherent W) : IsMonotoneSystem W := by
  obtain ⟨s, -, hs, his⟩ := hW.2 (Classical.arbitrary ι)
  refine ⟨hW.1, fun h ↦ hs ?_, ?_⟩
  · exact mem_coe.1 (hW.1 (Finset.empty_subset s) (mem_coe.2 h))
  · exact mem_coe.1 (hW.1 (Finset.subset_univ _) (mem_coe.2 his))

/-- The series system, which works when every component works, is coherent. -/
theorem isCoherent_singleton_univ [Fintype ι] [DecidableEq ι] :
    IsCoherent ({Finset.univ} : Finset (Finset ι)) :=
  ⟨fun _ _ hst hs ↦ by simp_all [Finset.univ_subset_iff], fun i ↦ ⟨Finset.univ.erase i, by simp⟩⟩

/-- The parallel system on `ι`, which works when at least one component works: its working sets
are the nonempty sets. -/
def parallelSystem (ι : Type*) [Fintype ι] : Finset (Finset ι) :=
  univ.filter Finset.Nonempty

/-- The working sets of the parallel system are the nonempty sets. -/
@[simp]
theorem mem_parallelSystem [Fintype ι] {s : Finset ι} : s ∈ parallelSystem ι ↔ s.Nonempty := by
  simp [parallelSystem]

/-- The parallel system is coherent. -/
theorem isCoherent_parallelSystem [Fintype ι] [DecidableEq ι] : IsCoherent (parallelSystem ι) :=
  ⟨fun _ _ hst hs ↦ by simpa using (mem_parallelSystem.1 hs).mono hst, fun _ ↦ ⟨∅, by simp⟩⟩

variable [Fintype ι] [DecidableEq ι]

/-- The reliability function of the system `W`: the probability that the system works when
component `i` works with probability `p i`, independently. It is defined for every real `p`. -/
noncomputable def reliability (W : Finset (Finset ι)) (p : ι → ℝ) : ℝ :=
  ∑ s ∈ W, (∏ i ∈ s, p i) * ∏ i ∈ sᶜ, (1 - p i)

/-- Unfolding lemma for `reliability`. -/
theorem reliability_def (W : Finset (Finset ι)) (p : ι → ℝ) :
    reliability W p = ∑ s ∈ W, (∏ i ∈ s, p i) * ∏ i ∈ sᶜ, (1 - p i) :=
  (rfl)

/-- The system with no working set has reliability `0`. -/
@[simp]
theorem reliability_empty (p : ι → ℝ) : reliability (∅ : Finset (Finset ι)) p = 0 :=
  Finset.sum_empty

/-- The system whose working sets are all sets has reliability `1`. -/
@[simp]
theorem reliability_univ (p : ι → ℝ) : reliability (Finset.univ : Finset (Finset ι)) p = 1 := by
  rw [reliability_def, ← Fintype.prod_add]
  simp

/-- The series system, which works when every component works, has reliability `∏ i, p i`. -/
@[simp]
theorem reliability_singleton_univ (p : ι → ℝ) :
    reliability ({Finset.univ} : Finset (Finset ι)) p = ∏ i, p i := by
  simp [reliability_def]

/-- The parallel system fails when every component fails: its reliability is
`1 - ∏ i, (1 - p i)`. -/
@[simp]
theorem reliability_parallelSystem (p : ι → ℝ) :
    reliability (parallelSystem ι) p = 1 - ∏ i, (1 - p i) := by
  have hW : parallelSystem ι = Finset.univ.erase ∅ := by
    ext s
    simp
  rw [hW, reliability_def, Finset.sum_erase_eq_sub (Finset.mem_univ ∅), ← reliability_def,
    reliability_univ]
  simp

/-- The term of `s` in the reliability function is nonnegative when `p` lies in `[0, 1]^ι`. -/
private theorem term_nonneg {p : ι → ℝ} (hp : ∀ i, p i ∈ Icc 0 1) (s : Finset ι) :
    0 ≤ (∏ i ∈ s, p i) * ∏ i ∈ sᶜ, (1 - p i) :=
  mul_nonneg (Finset.prod_nonneg fun i _ ↦ (hp i).1)
    (Finset.prod_nonneg fun i _ ↦ sub_nonneg.2 (hp i).2)

/-- The reliability function is nonnegative on `[0, 1]^ι`. -/
theorem reliability_nonneg (W : Finset (Finset ι)) {p : ι → ℝ} (hp : ∀ i, p i ∈ Icc 0 1) :
    0 ≤ reliability W p :=
  Finset.sum_nonneg fun s _ ↦ term_nonneg hp s

/-- The reliability function is at most `1` on `[0, 1]^ι`. -/
theorem reliability_le_one (W : Finset (Finset ι)) {p : ι → ℝ} (hp : ∀ i, p i ∈ Icc 0 1) :
    reliability W p ≤ 1 := by
  rw [← reliability_univ p, reliability_def, reliability_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W) fun s _ _ ↦ term_nonneg hp s

/-- The term of `s` in the reliability function is a product over all components. -/
theorem reliability_eq_sum_prod_ite (W : Finset (Finset ι)) (p : ι → ℝ) :
    reliability W p = ∑ s ∈ W, ∏ j, if j ∈ s then p j else 1 - p j := by
  simp only [reliability_def, Finset.prod_mul_prod_compl_eq_prod_ite]

/-- At the indicator vector of a set `s` of components, the reliability function is `1` when `s`
is a working set and `0` otherwise: on `{0, 1}^ι` it is the structure function of the system. -/
@[simp]
theorem reliability_indicator_one (W : Finset (Finset ι)) (s : Finset ι) :
    reliability W ((s : Set ι).indicator 1) = if s ∈ W then 1 else 0 := by
  simp only [reliability_def, Finset.prod_indicator_mul_prod_compl_eq_ite, Finset.sum_ite_eq]

/-- The factors of the term of `s` at the coordinates other than `i`. -/
private noncomputable def offWeight (p : ι → ℝ) (i : ι) (s : Finset ι) : ℝ :=
  ∏ j ∈ univ.erase i, if j ∈ s then p j else 1 - p j

/-- The weight `offWeight p i s` is nonnegative when the other coordinates lie in `[0, 1]`. -/
private theorem offWeight_nonneg {p : ι → ℝ} {i : ι} (hp : ∀ j ≠ i, p j ∈ Icc 0 1)
    {s : Finset ι} : 0 ≤ offWeight p i s := by
  refine Finset.prod_nonneg fun j hj ↦ ?_
  have := hp j (Finset.ne_of_mem_erase hj)
  split_ifs
  · exact this.1
  · exact sub_nonneg.2 this.2

/-- The weight `offWeight p i s` is positive when the other coordinates lie in `(0, 1)`. -/
private theorem offWeight_pos {p : ι → ℝ} {i : ι} (hp : ∀ j ≠ i, p j ∈ Ioo 0 1)
    {s : Finset ι} : 0 < offWeight p i s := by
  refine Finset.prod_pos fun j hj ↦ ?_
  have := hp j (Finset.ne_of_mem_erase hj)
  split_ifs
  · exact this.1
  · exact sub_pos.2 this.2

/-- The term of `s` at `update p i a` is the factor of coordinate `i` times `offWeight p i s`. -/
private theorem prod_ite_update (s : Finset ι) (p : ι → ℝ) (i : ι) (a : ℝ) :
    (∏ j, if j ∈ s then update p i a j else 1 - update p i a j) =
      (if i ∈ s then a else 1 - a) * offWeight p i s := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self, offWeight]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The reliability function is affine in each coordinate. -/
theorem reliability_update (W : Finset (Finset ι)) (p : ι → ℝ) (i : ι) (a : ℝ) :
    reliability W (update p i a) =
      a * reliability W (update p i 1) + (1 - a) * reliability W (update p i 0) := by
  simp only [reliability_eq_sum_prod_ite, prod_ite_update, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> ring

/-- **Pivotal decomposition** of the reliability function along the coordinate `i`. -/
theorem reliability_eq_mul_update_one_add_mul_update_zero (W : Finset (Finset ι)) (p : ι → ℝ)
    (i : ι) :
    reliability W p =
      p i * reliability W (update p i 1) + (1 - p i) * reliability W (update p i 0) := by
  simpa only [update_eq_self] using reliability_update W p i (p i)

/-- The difference of the values at coordinate `i` equal to `1` and to `0` is the sum of the
weights of the working sets with `i`, minus the sum over the working sets without `i`. -/
private theorem reliability_update_one_sub_update_zero (W : Finset (Finset ι)) (p : ι → ℝ)
    (i : ι) :
    reliability W (update p i 1) - reliability W (update p i 0) =
      ∑ s ∈ W with i ∈ s, offWeight p i s - ∑ s ∈ W with i ∉ s, offWeight p i s := by
  simp only [reliability_eq_sum_prod_ite, prod_ite_update]
  rw [← Finset.sum_sub_distrib, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> ring

/-- The weight `offWeight p i s` does not depend on whether `i ∈ s`. -/
private theorem offWeight_insert (p : ι → ℝ) (i : ι) (s : Finset ι) :
    offWeight p i (insert i s) = offWeight p i s :=
  Finset.prod_congr rfl fun j hj ↦ by
    simp only [Finset.mem_insert, Finset.ne_of_mem_erase hj, false_or]

/-- For a system closed upwards, `insert i` maps the working sets without `i` into the working
sets with `i`, and does not change the weight. -/
private theorem sum_offWeight_notMem_eq {W : Finset (Finset ι)}
    (hW : IsUpperSet (W : Set (Finset ι))) (p : ι → ℝ) (i : ι) :
    (W.filter (i ∉ ·)).image (insert i) ⊆ W.filter (i ∈ ·) ∧
      ∑ s ∈ W with i ∉ s, offWeight p i s =
        ∑ s ∈ (W.filter (i ∉ ·)).image (insert i), offWeight p i s := by
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hs
    exact Finset.mem_filter.2 ⟨mem_coe.1 (hW (Finset.subset_insert i u)
      (mem_coe.2 (Finset.mem_filter.1 hu).1)), Finset.mem_insert_self i u⟩
  · rw [Finset.sum_image (s := W.filter (i ∉ ·)) (g := insert i) fun s hs u hu ↦
      Finset.insert_erase_invOn.2.injOn (Finset.mem_filter.1 hs).2 (Finset.mem_filter.1 hu).2]
    exact Finset.sum_congr rfl fun s _ ↦ (offWeight_insert p i s).symm

/-- For a system closed upwards, setting coordinate `i` to `1` does not decrease the reliability
function, when the other coordinates lie in `[0, 1]`. -/
theorem reliability_update_zero_le_one {W : Finset (Finset ι)}
    (hW : IsUpperSet (W : Set (Finset ι))) {p : ι → ℝ} {i : ι}
    (hp : ∀ j ≠ i, p j ∈ Icc 0 1) :
    reliability W (update p i 0) ≤ reliability W (update p i 1) := by
  obtain ⟨hsub, hsum⟩ := sum_offWeight_notMem_eq hW p i
  rw [← sub_nonneg, reliability_update_one_sub_update_zero, sub_nonneg, hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦ offWeight_nonneg hp

/-- For a system closed upwards, the reliability function is monotone in coordinate `i` when the
other coordinates lie in `[0, 1]`. -/
theorem monotone_reliability_update {W : Finset (Finset ι)}
    (hW : IsUpperSet (W : Set (Finset ι))) {p : ι → ℝ} {i : ι}
    (hp : ∀ j ≠ i, p j ∈ Icc 0 1) : Monotone fun a ↦ reliability W (update p i a) := by
  intro a b hab
  have h01 := reliability_update_zero_le_one hW hp
  simp only [reliability_update W p i a, reliability_update W p i b]
  nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 h01)]

/-- For a system closed upwards, the reliability function is monotone on `[0, 1]^ι`. -/
theorem reliability_mono {W : Finset (Finset ι)} (hW : IsUpperSet (W : Set (Finset ι)))
    {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hpq : p ≤ q) (hq : ∀ i, q i ≤ 1) :
    reliability W p ≤ reliability W q := by
  have key : ∀ S : Finset ι, reliability W p ≤ reliability W (S.piecewise q p) := by
    intro S
    induction S using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]
    | insert k S hk ih =>
      have hr : ∀ j, S.piecewise q p j ∈ Icc 0 1 := fun j ↦ by
        by_cases hj : j ∈ S
        · rw [Finset.piecewise_eq_of_mem _ _ _ hj]
          exact ⟨(hp j).trans (hpq j), hq j⟩
        · rw [Finset.piecewise_eq_of_notMem _ _ _ hj]
          exact ⟨hp j, (hpq j).trans (hq j)⟩
      refine ih.trans ?_
      rw [Finset.piecewise_insert]
      conv_lhs => rw [← update_eq_self k (S.piecewise q p)]
      refine monotone_reliability_update hW (fun j _ ↦ hr j) ?_
      rw [Finset.piecewise_eq_of_notMem _ _ _ hk]
      exact hpq k
  simpa only [Finset.piecewise_univ] using key univ

/-- For a system closed upwards in which component `i` is relevant, that is, `u ∉ W` and
`insert i u ∈ W` for some `u`, setting coordinate `i` to `1` strictly increases the reliability
function over setting it to `0`, when the other coordinates lie in `(0, 1)`. -/
theorem reliability_update_zero_lt_one_of_isUpperSet {W : Finset (Finset ι)}
    (hW : IsUpperSet (W : Set (Finset ι))) {i : ι} {u : Finset ι} (huW : u ∉ W)
    (hiuW : insert i u ∈ W) {p : ι → ℝ} (hp : ∀ j ≠ i, p j ∈ Ioo 0 1) :
    reliability W (update p i 0) < reliability W (update p i 1) := by
  have hiu : i ∉ u := fun h ↦ huW (by rwa [Finset.insert_eq_of_mem h] at hiuW)
  obtain ⟨hsub, hsum⟩ := sum_offWeight_notMem_eq hW p i
  rw [← sub_pos, reliability_update_one_sub_update_zero, sub_pos, hsum]
  refine Finset.sum_lt_sum_of_subset hsub (i := insert i u)
    (Finset.mem_filter.2 ⟨hiuW, Finset.mem_insert_self i u⟩) ?_ (offWeight_pos hp)
    fun s _ _ ↦ (offWeight_pos hp).le
  intro h
  obtain ⟨v, hv, hvu⟩ := Finset.mem_image.1 h
  obtain ⟨hvW, hiv⟩ := Finset.mem_filter.1 hv
  rw [Finset.insert_erase_invOn.2.injOn hiv hiu hvu] at hvW
  exact huW hvW

/-- For a coherent system, setting coordinate `i` to `1` strictly increases the reliability
function over setting it to `0`, when the other coordinates lie in `(0, 1)`. -/
theorem reliability_update_zero_lt_one {W : Finset (Finset ι)} (hW : IsCoherent W) {p : ι → ℝ}
    {i : ι} (hp : ∀ j ≠ i, p j ∈ Ioo 0 1) :
    reliability W (update p i 0) < reliability W (update p i 1) := by
  obtain ⟨u, -, huW, hiuW⟩ := hW.exists_notMem_insert_mem i
  exact reliability_update_zero_lt_one_of_isUpperSet hW.isUpperSet huW hiuW hp

end TauCeti.Reliability
