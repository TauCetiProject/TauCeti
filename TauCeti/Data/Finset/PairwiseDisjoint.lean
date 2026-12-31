/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Set.Pairwise.Lattice
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Preorder.Finite

/-!
# Pairwise disjoint families of finite sets

Filtering one member of a pairwise disjoint family by membership in the union of chosen subsets
recovers its own chosen subset (`Finset.filter_exists_mem_eq_of_pairwise_disjoint`).

If a property of finite subsets of `ℕ` can be satisfied outside every finite excluded set,
it can be satisfied by blocks in successive intervals with strictly increasing endpoints
(`Finset.exists_strictMono_blocks_of_forall_exists_disjoint`).

A finite family of finite sets has a subfamily of pairwise disjoint members that is maximal:
every member of the family that is disjoint from all members of the subfamily belongs to it
(`Finset.exists_subset_pairwiseDisjoint_forall_disjoint_biUnion_mem`). The union of such a
subfamily meets every nonempty member of the family
(`Finset.not_disjoint_biUnion_of_forall_disjoint_biUnion_mem`), which is how it is used in
covering and pigeonhole arguments.

From any finite family of sets `s i` with weights `w i` in a linear order, greedy selection picks a
pairwise disjoint subfamily indexed by `J ⊆ I` such that every `i ∈ I` has a representative `j ∈ J`
with `w i ≤ w j` and either `i = j` or `(s i ∩ s j).Nonempty`
(`Finset.exists_subset_pairwiseDisjoint`).
-/

public section

namespace Finset

/-- Filtering a member of a pairwise disjoint family by membership in the union of chosen
subsets recovers its own chosen subset. -/
theorem filter_exists_mem_eq_of_pairwise_disjoint {ι α : Type*} {s t : ι → Finset α}
    (hs : Pairwise (Function.onFun Disjoint s)) (ht : ∀ j, t j ⊆ s j) (k : ι)
    [DecidablePred fun i ↦ ∃ j, i ∈ t j] :
    (s k).filter (fun i ↦ ∃ j, i ∈ t j) = t k := by
  ext i
  simp only [mem_filter]
  constructor
  · rintro ⟨hi, j, hij⟩
    have hjk : j = k := by
      by_contra hne
      exact disjoint_left.1 (hs hne) (ht j hij) hi
    simpa only [hjk] using hij
  · intro hi
    exact ⟨ht k hi, k, hi⟩

/-- A property realized outside every finite excluded set is realized by blocks in successive
intervals with strictly increasing endpoints. -/
theorem exists_strictMono_blocks_of_forall_exists_disjoint {P : Finset ℕ → Prop}
    (hP : ∀ s : Finset ℕ, ∃ t : Finset ℕ, Disjoint t s ∧ P t) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∃ t : ℕ → Finset ℕ,
      (∀ k, t k ⊆ Ico (n k) (n (k + 1))) ∧ ∀ k, P (t k) := by
  classical
  have hb (N : ℕ) : ∃ t : Finset ℕ, (∀ i ∈ t, N ≤ i) ∧ P t := by
    obtain ⟨t, hdisj, ht⟩ := hP (range N)
    exact ⟨t, fun i hi ↦ Nat.le_of_not_lt fun h ↦
      Finset.disjoint_left.1 hdisj hi (mem_range.2 h), ht⟩
  choose b hbn hbp using hb
  let step (N : ℕ) := max (N + 1) ((b N).sup id + 1)
  let n (k : ℕ) := step^[k] 0
  have hn (k : ℕ) : n (k + 1) = step (n k) := Function.iterate_succ_apply' _ _ _
  have hmono : StrictMono n := strictMono_nat_of_lt_succ fun k ↦ by
    rw [hn]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  refine ⟨n, hmono, fun k ↦ b (n k), ?_, fun k ↦ hbp (n k)⟩
  intro k i hi
  rw [mem_Ico, hn]
  exact ⟨hbn _ i hi, lt_of_le_of_lt (Finset.le_sup (f := id) hi)
    (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))⟩

/-- **Weighted greedy disjoint selection.** From any finite family of sets `s i` with weights
`w i` in a linear order, one can choose a pairwise disjoint subfamily indexed by `J ⊆ I` such that
every `i ∈ I` has a representative `j ∈ J` with `w i ≤ w j` and either `i = j` or
`(s i ∩ s j).Nonempty`. -/
theorem exists_subset_pairwiseDisjoint {ι α β : Type*} [LinearOrder β]
    (I : Finset ι) (s : ι → Set α) (w : ι → β) :
    ∃ J ⊆ I, (J : Set ι).PairwiseDisjoint s ∧
      ∀ i ∈ I, ∃ j ∈ J, w i ≤ w j ∧ (i = j ∨ (s i ∩ s j).Nonempty) := by
  classical
  induction I using Finset.strongInduction with
  | H I ih =>
    rcases I.eq_empty_or_nonempty with rfl | hI
    · exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    -- Choose an index of largest weight and recurse on the sets disjoint from it.
    obtain ⟨i₀, hi₀, hmax⟩ := I.exists_max_image w hI
    set I' := (I.erase i₀).filter fun i => Disjoint (s i) (s i₀)
    have hI'I : I' ⊆ I := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
    obtain ⟨J', hJ'I', hJ'd, hJ'c⟩ :=
      ih I' (Finset.ssubset_of_subset_of_ssubset (Finset.filter_subset _ _)
        (Finset.erase_ssubset hi₀))
    refine ⟨insert i₀ J', Finset.insert_subset hi₀ (hJ'I'.trans hI'I), ?_, fun i hi => ?_⟩
    · rw [Finset.coe_insert]
      exact hJ'd.insert fun j hj _ => (Finset.mem_filter.1 (hJ'I' hj)).2.symm
    by_cases hi' : i ∈ I'
    · obtain ⟨j, hj, hrep⟩ := hJ'c i hi'
      exact ⟨j, Finset.mem_insert_of_mem hj, hrep⟩
    refine ⟨i₀, Finset.mem_insert_self _ _, hmax i hi, ?_⟩
    by_cases h : i = i₀
    · exact Or.inl h
    · right
      rw [← Set.not_disjoint_iff_nonempty_inter]
      intro hdisj
      exact hi' (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨h, hi⟩, hdisj⟩)

variable {β : Type*} [DecidableEq β]

/-- Every finite family of finite sets has a maximal subfamily of pairwise disjoint members:
a pairwise disjoint subfamily `D` such that every member of the family that is disjoint from the
union of `D` already belongs to `D`. -/
theorem exists_subset_pairwiseDisjoint_forall_disjoint_biUnion_mem (F : Finset (Finset β)) :
    ∃ D ⊆ F, (D : Set (Finset β)).PairwiseDisjoint id ∧
      ∀ A ∈ F, Disjoint A (D.biUnion id) → A ∈ D := by
  classical
  obtain ⟨D, -, hD⟩ := (F.powerset.filter fun D : Finset (Finset β) ↦
    (D : Set (Finset β)).PairwiseDisjoint id).exists_le_maximal (a := ∅) (by simp)
  have hD' := hD.prop
  simp only [mem_filter, mem_powerset] at hD'
  refine ⟨D, hD'.1, hD'.2, fun A hA hAD ↦ ?_⟩
  refine hD.le_of_ge (y := insert A D) ?_ (subset_insert A D) (mem_insert_self A D)
  simp only [mem_filter, mem_powerset, coe_insert]
  refine ⟨insert_subset hA hD'.1, hD'.2.insert fun B hB _ ↦ ?_⟩
  exact hAD.mono_right (subset_biUnion_of_mem id hB)

/-- The union of a maximal subfamily of pairwise disjoint members meets every nonempty member of
the family: if every member of `F` that is disjoint from the union of `D` belongs to `D`, then no
nonempty member of `F` is disjoint from the union of `D`. -/
theorem not_disjoint_biUnion_of_forall_disjoint_biUnion_mem {F D : Finset (Finset β)}
    (hD : ∀ A ∈ F, Disjoint A (D.biUnion id) → A ∈ D) {A : Finset β} (hA : A ∈ F)
    (hA0 : A.Nonempty) : ¬Disjoint A (D.biUnion id) := fun hAD ↦
  hA0.ne_empty <| (disjoint_self_iff_empty A).mp <|
    hAD.mono_right (subset_biUnion_of_mem id (hD A hA hAD))

end Finset
