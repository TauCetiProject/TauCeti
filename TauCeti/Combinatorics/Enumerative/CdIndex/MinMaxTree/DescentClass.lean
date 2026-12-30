/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.CdIndex.MinMaxTree.Equivalence
public import TauCeti.Combinatorics.Enumerative.Descent.Class
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import TauCeti.Combinatorics.Enumerative.Descent.Andre

/-!
# Descent classes of permutations compared by their sets `ω(S)`

For `S ⊆ {1, …, n - 1}` let `β_n(S)` be the number of permutations of `Fin n` with descent set `S`,
where positions are counted from `1` (`TauCeti.betaDescent`), and let `ω(S)` be the set of the
`q ∈ {1, …, n - 2}` such that exactly one of `q` and `q + 1` lies in `S` (`Nat.omegaSet`). This file
shows that `β_n(S)` grows with `ω(S)`: if `ω(S) ⊆ ω(T)` then `β_n(S) ≤ β_n(T)`, and if the inclusion
is strict then so is the inequality. The set `ω(S)` is largest when `S` consists of the odd or of
the even numbers in `{1, …, n - 1}`. So the zigzag number `E_n` is the largest of the numbers
`β_n(S)`, and it is attained at these two sets only. For example, for `n = 4` the sets `∅`, `{1}`
and `{2}` have `ω(S) = ∅`, `{1}` and `{1, 2}`, and `β_4(S) = 1`, `3` and `5 = E_4`.

The comparison rests on a description of `β_n(S)` as a number of permutations with another descent
set `T ⊆ {1, …, n - 1}`, where `ω(S) ⊆ ω(T)`. In this case every M-equivalence class that contains a
permutation with descent set `S` contains exactly one such permutation and exactly one permutation
`σ` with descent set `T`. These are the classes for which the positions, counted from `0`, of the
vertices with two children in the min-max tree of `σ` all lie in `ω(S)`. When `T` is the set of the
odd numbers in `{1, …, n - 1}`, this describes `β_n(S)` as a number of alternating permutations.

## Main results

* `TauCeti.betaDescent_eq_card_filter_descentSubset_eq_and_dPositions_subset`: for
  `S, T ⊆ {1, …, n - 1}` with `ω(S) ⊆ ω(T)`, `β_n(S)` is the number of permutations of `Fin n` with
  descent set `T` for which the positions, counted from `0`, of the vertices with two children in
  the min-max tree lie in `ω(S)`.
* `TauCeti.betaDescent_eq_card_filter_isAlternating_and_dPositions_subset`: for
  `S ⊆ {1, …, n - 1}`, `β_n(S)` is the number of alternating permutations of `Fin n` with the same
  condition on the min-max tree.
* `TauCeti.betaDescent_le_of_omegaSet_subset`, `TauCeti.betaDescent_lt_of_omegaSet_ssubset`: for
  `T ⊆ {1, …, n - 1}`, if `ω(S) ⊆ ω(T)` then `β_n(S) ≤ β_n(T)`, and if `ω(S) ⊂ ω(T)` then
  `β_n(S) < β_n(T)`.
* `TauCeti.betaDescent_le_zigzag`, `TauCeti.betaDescent_eq_zigzag_iff`: `β_n(S) ≤ E_n`, with
  equality exactly when `S` is the set of the odd or the set of the even numbers in
  `{1, …, n - 1}`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.6.3, Proposition 1.6.4
  and Corollary 1.6.5.
* AxiomMath/EnumerativeCombinatorics by Colin Defant (Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`: the results follow `betaDes_eq_card_dPositions`,
  `exists_isAlternating_dPositions_eq`, `betaDes_lt_of_omega_ssubset`, `betaDes_le_eulerNumber` and
  `betaDes_eq_eulerNumber_iff` in
  `EnumerativeCombinatorics/Permutation/CDIndex/BetaDescent.lean`. There a descent class is counted
  by alternating permutations only, and a permutation whose min-max tree has a single vertex with
  two children is written down and its tree is computed; here its existence follows from the number
  of permutations with descent set `{1, …, i}`.
-/

public section

open Finset TauCeti
open List (ofFn)

namespace TauCeti

variable {n : ℕ} {S T : Finset ℕ}

/-- **A descent class counted inside another one**: let `S` and `T` be subsets of `{1, …, n - 1}`
with `ω(S) ⊆ ω(T)`. The number `β_n(S)` of permutations of `Fin n` with descent set `S`, with
positions counted from `1`, is the number of permutations `σ` with descent set `T` such that the
first places of the letters `d` in the cd-word of the min-max tree of `σ` lie in `ω(S)`. By
`List.mem_dPositions_cdWord_minMaxTree_iff` these places are the positions, counted from `0`, of the
vertices with two children. -/
theorem betaDescent_eq_card_filter_descentSubset_eq_and_dPositions_subset
    (hS : S ⊆ Icc 1 (n - 1)) (hT : T ⊆ Icc 1 (n - 1)) (h : n.omegaSet S ⊆ n.omegaSet T) :
    betaDescent n S = #{σ : Equiv.Perm (Fin n) |
      descentSubset σ = T ∧ (ofFn σ).minMaxTree.cdWord.dPositions ⊆ n.omegaSet S} := by
  have hIcc : Icc 1 (n - 1) = Ioo 0 n := Icc_add_one_sub_one_eq_Ioo 0 n
  rw [hIcc] at hS hT
  rw [betaDescent_def]
  -- M-equivalence matches the permutations on the two sides one to one.
  refine (mul_one _).symm.trans <|
    (card_mul_eq_card_mul Equiv.Perm.MinMaxEquiv (fun τ hτ ↦ ?_) fun σ hσ ↦ ?_).trans (mul_one _)
  · obtain rfl := (mem_filter_univ τ).1 hτ
    have hsub := τ.injective.dPositions_cdWord_minMaxTree_subset_omegaSet
    refine card_eq_one_iff_existsUnique.2 <| (existsUnique_congr fun υ ↦ ?_).2 <|
      τ.existsUnique_minMaxEquiv_and_descentSubset_eq hT (hsub.trans h)
    grind [mem_bipartiteAbove, Equiv.Perm.MinMaxEquiv.cdWord_minMaxTree_ofFn_eq]
  · refine card_eq_one_iff_existsUnique.2 <| (existsUnique_congr fun υ ↦ ?_).2 <|
      σ.existsUnique_minMaxEquiv_and_descentSubset_eq hS ((mem_filter_univ σ).1 hσ).2
    grind [mem_bipartiteBelow, Equiv.Perm.MinMaxEquiv.symm]

/-- The set `ω(S)` is largest when `S` consists of the odd numbers in `{1, …, n - 1}`. -/
private theorem omegaSet_subset_omegaSet_filter_odd (n : ℕ) (S : Finset ℕ) :
    n.omegaSet S ⊆ n.omegaSet {s ∈ Icc 1 (n - 1) | Odd s} := by
  have hIcc : Icc 1 (n - 1) = Ioo 0 n := Icc_add_one_sub_one_eq_Ioo 0 n
  rw [hIcc, (Nat.omegaSet_eq_Ioo_iff (filter_subset _ _)).2 (.inl rfl)]
  exact n.omegaSet_subset_Ioo S

/-- **Descent classes are counted by alternating permutations**: for `S ⊆ {1, …, n - 1}`, the number
`β_n(S)` of permutations of `Fin n` with descent set `S`, with positions counted from `1`, is the
number of alternating permutations `σ` such that the first places of the letters `d` in the cd-word
of the min-max tree of `σ` lie in `ω(S)`. By `List.mem_dPositions_cdWord_minMaxTree_iff` these
places are the positions, counted from `0`, of the vertices with two children. -/
theorem betaDescent_eq_card_filter_isAlternating_and_dPositions_subset
    (hS : S ⊆ Icc 1 (n - 1)) :
    betaDescent n S = #{σ : Equiv.Perm (Fin n) |
      IsAlternating σ ∧ (ofFn σ).minMaxTree.cdWord.dPositions ⊆ n.omegaSet S} := by
  simp only [isAlternating_iff_descentSubset_eq]
  exact betaDescent_eq_card_filter_descentSubset_eq_and_dPositions_subset hS (filter_subset _ _)
    (omegaSet_subset_omegaSet_filter_odd n S)

/-- **The number `β_n(S)` grows with `ω(S)`**: if `ω(S) ⊆ ω(T)`, where `T ⊆ {1, …, n - 1}`, then
`β_n(S) ≤ β_n(T)`. -/
theorem betaDescent_le_of_omegaSet_subset (hT : T ⊆ Icc 1 (n - 1))
    (h : n.omegaSet S ⊆ n.omegaSet T) : betaDescent n S ≤ betaDescent n T := by
  by_cases hS : S ⊆ Icc 1 (n - 1)
  · rw [betaDescent_eq_card_filter_descentSubset_eq_and_dPositions_subset hS hT h, betaDescent_def]
    gcongr
    exact And.left
  · simp [betaDescent_eq_zero_iff.2 hS]

/-- If `T ⊆ {1, …, n - 1}` and `i ∈ ω(T)`, then there is a permutation of `Fin n` with descent set
`T` whose min-max tree has a vertex with two children at the position `i`, counted from `0`, and
nowhere else. -/
private theorem exists_descentSubset_eq_and_dPositions_eq_singleton {i : ℕ}
    (hT : T ⊆ Icc 1 (n - 1)) (hi : i ∈ n.omegaSet T) :
    ∃ σ : Equiv.Perm (Fin n),
      descentSubset σ = T ∧ (ofFn σ).minMaxTree.cdWord.dPositions = {i} := by
  have hin := mem_Ioo.1 (n.omegaSet_subset_Ioo T hi)
  -- More permutations have the descent set `{1, …, i}`, where `ω` is `{i}`, than `∅`.
  have h : betaDescent n ∅ < betaDescent n (Icc 1 i) := by
    rw [betaDescent_empty, betaDescent_Icc_one, Nat.one_lt_iff_ne_zero_and_ne_one, ne_eq, ne_eq,
      Nat.choose_eq_zero_iff, Nat.choose_eq_one_iff]
    omega
  have hω : n.omegaSet (Icc 1 i) = {i} := by grind
  rw [betaDescent_eq_card_filter_descentSubset_eq_and_dPositions_subset (empty_subset _) hT
      (by simp),
    betaDescent_eq_card_filter_descentSubset_eq_and_dPositions_subset
      (Icc_subset_Icc_right (by omega)) hT (by simpa [hω] using hi), hω] at h
  obtain ⟨σ, hσ, hσ'⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨σ, by grind [Nat.omegaSet_empty, subset_singleton_iff]⟩

/-- **The number `β_n(S)` grows strictly with `ω(S)`**: if `ω(S)` is a proper subset of `ω(T)`,
where `T ⊆ {1, …, n - 1}`, then `β_n(S) < β_n(T)`. -/
theorem betaDescent_lt_of_omegaSet_ssubset (hT : T ⊆ Icc 1 (n - 1))
    (h : n.omegaSet S ⊂ n.omegaSet T) : betaDescent n S < betaDescent n T := by
  by_cases hS : S ⊆ Icc 1 (n - 1)
  · obtain ⟨i, hiT, hiS⟩ := exists_of_ssubset h
    obtain ⟨σ, hσ, hi⟩ := exists_descentSubset_eq_and_dPositions_eq_singleton hT hiT
    rw [betaDescent_eq_card_filter_descentSubset_eq_and_dPositions_subset hS hT h.subset,
      betaDescent_def]
    refine card_lt_card <| (ssubset_iff_of_subset (by gcongr; exact And.left)).2 ⟨σ, ?_⟩
    simp [hσ, hi, hiS]
  · simpa [betaDescent_eq_zero_iff.2 hS] using hT

/-- **Descent classes have at most `E_n` elements**: for every `S`, at most as many permutations of
`Fin n` have descent set `S` as are alternating. -/
theorem betaDescent_le_zigzag (n : ℕ) (S : Finset ℕ) : betaDescent n S ≤ zigzag n := by
  rw [← betaDescent_filter_odd_eq_zigzag]
  exact betaDescent_le_of_omegaSet_subset (filter_subset _ _)
    (omegaSet_subset_omegaSet_filter_odd n S)

/-- **The largest descent classes**: `β_n(S) = E_n` exactly when `S` is the set of the odd or the
set of the even numbers in `{1, …, n - 1}`. These are the descent sets of the alternating and of the
reverse alternating permutations. -/
theorem betaDescent_eq_zigzag_iff :
    betaDescent n S = zigzag n ↔
      S = {s ∈ Icc 1 (n - 1) | Odd s} ∨ S = {s ∈ Icc 1 (n - 1) | Even s} := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hS : S ⊆ Icc 1 (n - 1) := betaDescent_pos_iff.1 (h ▸ zigzag_pos n)
    rw [← betaDescent_filter_odd_eq_zigzag] at h
    have hω := (omegaSet_subset_omegaSet_filter_odd n S).eq_of_not_ssubset fun hω ↦
      h.not_lt (betaDescent_lt_of_omegaSet_ssubset (filter_subset _ _) hω)
    have hIcc : Icc 1 (n - 1) = Ioo 0 n := Icc_add_one_sub_one_eq_Ioo 0 n
    rw [hIcc] at hS hω ⊢
    exact (Nat.omegaSet_eq_Ioo_iff hS).1 <|
      hω.trans ((Nat.omegaSet_eq_Ioo_iff (filter_subset _ _)).2 (.inl rfl))
  · rintro (rfl | rfl)
    exacts [betaDescent_filter_odd_eq_zigzag n, betaDescent_filter_even_eq_zigzag n]

end TauCeti
