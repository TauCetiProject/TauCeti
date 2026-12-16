/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Matroid.Rank.ENat

import Mathlib.Data.ENat.BigOperators
import Mathlib.Data.Set.Card.Arithmetic
import TauCeti.Combinatorics.Matroid.Union

/-!
# Packing and covering with bases of matroids

Let `M : ι → Matroid α` be a family of matroids on one type, indexed by a finite type. This file
derives two theorems of Edmonds from the matroid union theorem
(`Matroid.exists_iUnion_indep_encard_eq`).

* *Covering.* A set `X` of finite rank in every `M i` is a union of sets `I i` independent in
  `M i` if and only if `T.encard ≤ ∑ i, (M i).eRk T` for every `T ⊆ X`.
* *Packing.* If every `M i` has finite rank, there are pairwise disjoint sets `B i`, with `B i` a
  base of `M i`, if and only if
  `∑ i, (M i).eRank ≤ ∑ i, (M i).eRk T + ((⋃ i, (M i).E) \ T).encard` for every set `T`.

For the constant family these say when the ground set `M.E` of one matroid is covered by `k`
independent sets, namely when `T.encard ≤ k * M.eRk T` for every `T ⊆ M.E`, and when `M` has `k`
pairwise disjoint bases, namely when `k * M.eRank ≤ k * M.eRk T + (M.E \ T).encard` for every `T`.

Finite rank is needed in both. Let `M` be the matroid on `ℕ` whose bases are the complements of
the one-element sets. Finite sets are independent in `M` and infinite sets have infinite rank, so
both inequalities hold for every `T` and every `k ≥ 1`. But `ℕ` is not independent, so the covering
statement fails for `k = 1`, and no two bases are disjoint, so the packing statement fails for
`k = 2`.

## Main declarations

* `Matroid.exists_indep_iUnion_eq_iff`: covering a set by independent sets of a family.
* `Matroid.exists_iUnion_indep_eq_ground_iff`: covering the ground set by `k` independent sets.
* `Matroid.exists_isBase_pairwise_disjoint_iff`: pairwise disjoint bases of a family.
* `Matroid.exists_pairwise_disjoint_isBase_iff`: `k` pairwise disjoint bases of one matroid.

## References

* J. Edmonds, *Minimum partition of a matroid into independent subsets*, J. Res. Nat. Bur.
  Standards Sect. B 69B (1965), 67–72.
* J. Edmonds, *Lehman's switching game and a theorem of Tutte and Nash-Williams*, J. Res. Nat.
  Bur. Standards Sect. B 69B (1965), 73–77.
* A. Schrijver, *A Course in Combinatorial Optimization*, Exercises 10.28 and 10.31.
-/

public section

open Set
open scoped Function

namespace Matroid

variable {α ι : Type*}

/-- **Edmonds' covering theorem** for a family of matroids. A set `X` that has finite rank in each
matroid `M i`, for instance a finite set, is the union of sets `I i` independent in `M i` if and
only if every `T ⊆ X` has at most `∑ i, (M i).eRk T` elements. -/
theorem exists_indep_iUnion_eq_iff [Fintype ι] {M : ι → Matroid α} {X : Set α}
    (hX : ∀ i, (M i).IsRkFinite X) :
    (∃ I : ι → Set α, (∀ i, (M i).Indep (I i)) ∧ ⋃ i, I i = X) ↔
      ∀ T ⊆ X, T.encard ≤ ∑ i, (M i).eRk T := by
  constructor
  · rintro ⟨I, hI, rfl⟩ T hT
    have h := encard_iUnion_le_encard_sdiff_add_sum_eRk
      (fun i ↦ (hI i).subset (inter_subset_left (t := T))) (fun i ↦ inter_subset_right) T
    rwa [← iUnion_inter, inter_eq_right.2 hT, sdiff_self, encard_empty, zero_add] at h
  · intro h
    have hXfin : X.Finite := encard_ne_top_iff.1 <| ne_top_of_le_ne_top
      (ENat.sum_ne_top.2 fun i _ ↦ (hX i).eRk_lt_top.ne) (h X subset_rfl)
    obtain ⟨I, T, hT, hI, -, hIT⟩ := exists_iUnion_indep_encard_eq M hX
    refine ⟨I, fun i ↦ (hI i).1,
      hXfin.eq_of_subset_of_encard_le' (iUnion_subset fun i ↦ (hI i).2) ?_⟩
    rw [hIT, ← encard_sdiff_add_encard_of_subset hT]
    gcongr
    exact h T hT

/-- **Edmonds' covering theorem.** The ground set of a matroid `M` of finite rank is the union of
`k` independent sets if and only if every subset `T` of it has at most `k * M.eRk T` elements. -/
theorem exists_iUnion_indep_eq_ground_iff (M : Matroid α) [M.RankFinite] (k : ℕ) :
    (∃ I : Fin k → Set α, (∀ i, M.Indep (I i)) ∧ ⋃ i, I i = M.E) ↔
      ∀ T ⊆ M.E, T.encard ≤ k * M.eRk T := by
  simpa using exists_indep_iUnion_eq_iff (M := fun _ : Fin k ↦ M) fun _ ↦ M.isRkFinite_ground

/-- **Edmonds' packing theorem** for a family of matroids. Matroids `M i` of finite rank have
pairwise disjoint bases if and only if the sum of their ranks is at most
`∑ i, (M i).eRk T + ((⋃ i, (M i).E) \ T).encard` for every set `T`. -/
theorem exists_isBase_pairwise_disjoint_iff [Fintype ι] (M : ι → Matroid α)
    [∀ i, (M i).RankFinite] :
    (∃ B : ι → Set α, (∀ i, (M i).IsBase (B i)) ∧ Pairwise (Disjoint on B)) ↔
      ∀ T : Set α, ∑ i, (M i).eRank ≤ ∑ i, (M i).eRk T + ((⋃ i, (M i).E) \ T).encard := by
  constructor
  · rintro ⟨B, hB, hdisj⟩ T
    have h := encard_iUnion_le_encard_sdiff_add_sum_eRk (fun i ↦ (hB i).indep)
      (fun i ↦ (hB i).subset_ground.trans (subset_iUnion (fun i ↦ (M i).E) i)) T
    rw [encard_iUnion_of_finite hdisj, finsum_eq_sum_of_fintype, add_comm] at h
    simpa only [(hB _).encard_eq_eRank] using h
  · intro h
    obtain ⟨I, T, -, hI, hdisj, hIT⟩ :=
      exists_iUnion_indep_encard_eq M fun i ↦ (M i).isRkFinite_set (⋃ i, (M i).E)
    refine ⟨I, fun i ↦ ?_, hdisj⟩
    have hsum : ∑ i, (M i).eRank ≤ ∑ i, (I i).encard := by
      rw [← finsum_eq_sum_of_fintype fun i ↦ (I i).encard, ← encard_iUnion_of_finite hdisj, hIT,
        add_comm]
      exact h T
    -- no `I j` has more elements than a base, so `I i` cannot have fewer
    refine (hI i).1.isBase_of_eRk_ge (hI i).1.finite ?_
    classical
    have hrest : ∑ j ∈ Finset.univ.erase i, (M j).eRank ≠ ⊤ :=
      ENat.sum_ne_top.2 fun j _ ↦ (M j).eRank_ne_top_iff.2 inferInstance
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun i ↦ (I i).encard) (Finset.mem_univ i)] at hsum
    rw [(hI i).1.eRk_eq_encard, ← ENat.add_le_add_iff_right hrest]
    exact hsum.trans (by gcongr with j; exact (hI j).1.encard_le_eRank)

/-- **Edmonds' packing theorem.** A matroid `M` of finite rank has `k` pairwise disjoint bases if
and only if `k * M.eRank ≤ k * M.eRk T + (M.E \ T).encard` for every set `T`. -/
theorem exists_pairwise_disjoint_isBase_iff (M : Matroid α) [M.RankFinite] (k : ℕ) :
    (∃ B : Fin k → Set α, (∀ i, M.IsBase (B i)) ∧ Pairwise (Disjoint on B)) ↔
      ∀ T : Set α, k * M.eRank ≤ k * M.eRk T + (M.E \ T).encard := by
  rw [exists_isBase_pairwise_disjoint_iff]
  obtain rfl | hk := k.eq_zero_or_pos
  · simp
  · have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    simp [iUnion_const]

end Matroid
