/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Rank.ENat

import Mathlib.Data.ENat.BigOperators
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Order.Disjointed
import TauCeti.Combinatorics.Matroid.Intersection
import TauCeti.Combinatorics.Matroid.Sum

/-!
# The matroid union theorem

Let `M : ι → Matroid α` be a family of matroids on one type, indexed by a finite type. A *union*
is a set `⋃ i, I i` with `I i` independent in `M i` for every `i`. For a set `X` and sets
`I i ⊆ X`, every element of the union lies outside `T` or in some `I i ∩ T`, so
`(⋃ i, I i).encard ≤ (X \ T).encard + ∑ i, (M i).eRk T` for every set `T`. The matroid union
theorem of Nash-Williams and Edmonds says that this bound is attained: some union of subsets of
`X`, which may be taken pairwise disjoint, and some `T ⊆ X` give equality. So the maximum of
`(⋃ i, I i).encard` over the unions inside `X` is the least value of
`(X \ T).encard + ∑ i, (M i).eRk T`. Here `encard` takes the value `⊤` on every infinite set, so the
theorem does not compare the cardinalities of infinite unions.

For finite `X` the formula follows from the matroid intersection theorem
(`Matroid.exists_indep_encard_eq_eRk_sdiff_add_eRk`) on `ι × α`, applied to the sum
`Matroid.sum' M` and to the matroid on `ι × X` whose independent sets are those on which the
projection to `α` is injective. A common independent set of these two matroids is a family of
pairwise disjoint independent sets, indexed by its fibres. To compute ranks in the sum, its rank
function is the sum of the ranks of the fibres (`Matroid.eRk_sum'`). A set `X` of finite rank is
replaced by a finite subset `Y` that contains a largest union `J` and has the property that `Y \ D`
and `X \ D` have the same ranks for each of the finitely many sets `D ⊆ J`. If `X` has infinite
rank in some `M i`, then a basis of `X` in `M i` and `T = X` give `⊤ = ⊤`.

The unions are moreover the independent sets of a matroid on `⋃ i, (M i).E` when each `M i` has
finite rank. Given two unions `J` and `J'` with `J` smaller, write them as pairwise disjoint
unions of sets `I i` and `I' i`, with the total number of elements of the sets `I i ∩ I' i` as
large as possible. Some `I i` is smaller than `I' i`, so an element `e ∈ I' i \ I i` can be added
to `I i`. Moving `e` from the part of `J` containing it into `I i` would increase the total, so
`e ∉ J`, and `insert e J` is a union.

## Main declarations

* `Matroid.encard_iUnion_le_encard_sdiff_add_sum_eRk`: weak duality for matroid union.
* `Matroid.exists_iUnion_indep_encard_eq`: the matroid union theorem.
* `Matroid.exists_matroid_indep_iff_iUnion`: the unions are the independent sets of a matroid.

## References

* C. St. J. A. Nash-Williams, *An application of matroids to graph theory*, in Theory of Graphs
  (Rome, 1966), 263–265.
* J. Edmonds, *Matroid partition*, in Mathematics of the Decision Sciences, Part 1 (1968),
  335–345.
* A. Schrijver, *A Course in Combinatorial Optimization*, Exercise 10.27.
* M. X. Goemans, *Lecture notes on matroid intersection*, Theorem 5.10 and Exercise 5-2.
-/

public section

open Set
open scoped Function

namespace Matroid

variable {α ι : Type*} {M : ι → Matroid α}

/-- **Weak duality for matroid union.** If `I i ⊆ X` is independent in `M i` for every `i`, then
the union of the sets `I i` has at most `(X \ T).encard + ∑ i, (M i).eRk T` elements, for every
set `T`. -/
theorem encard_iUnion_le_encard_sdiff_add_sum_eRk [Fintype ι] {I : ι → Set α} {X : Set α}
    (hI : ∀ i, (M i).Indep (I i)) (hIX : ∀ i, I i ⊆ X) (T : Set α) :
    (⋃ i, I i).encard ≤ (X \ T).encard + ∑ i, (M i).eRk T := by
  calc (⋃ i, I i).encard ≤ (X \ T ∪ ⋃ i, I i ∩ T).encard := by
        refine encard_le_encard fun x hx ↦ ?_
        obtain ⟨i, hxi⟩ := mem_iUnion.1 hx
        by_cases hxT : x ∈ T
        · exact Or.inr (mem_iUnion.2 ⟨i, hxi, hxT⟩)
        · exact Or.inl ⟨hIX i hxi, hxT⟩
    _ ≤ (X \ T).encard + ∑ i, (I i ∩ T).encard :=
        (encard_union_le _ _).trans (add_le_add_right (encard_iUnion_le_of_fintype _) _)
    _ ≤ (X \ T).encard + ∑ i, (M i).eRk T := by
        gcongr with i
        exact ((hI i).subset inter_subset_left).encard_le_eRk_of_subset inter_subset_right

/-- The matroid union theorem for a finite set `X`. The general form is
`Matroid.exists_iUnion_indep_encard_eq`. -/
private theorem exists_iUnion_indep_encard_eq_of_finite [Fintype ι] (M : ι → Matroid α)
    {X : Set α} (hX : X.Finite) :
    ∃ (I : ι → Set α) (T : Set α), T ⊆ X ∧ (∀ i, (M i).Indep (I i) ∧ I i ⊆ X) ∧
      Pairwise (Disjoint on I) ∧ (⋃ i, I i).encard = (X \ T).encard + ∑ i, (M i).eRk T := by
  -- the matroid on `ι × X` in which a set is independent when its projection to `α` is injective
  set N : Matroid (ι × α) := (freeOn X).comap Prod.snd with hN
  have hNE : N.E = Prod.snd ⁻¹' X := by rw [hN, comap_ground_eq, freeOn_ground]
  have : N.Finite := ⟨by rw [hNE, ← univ_prod]; exact finite_univ.prod hX⟩
  obtain ⟨J, A, hA, hJ₁, hJ₂, hJ⟩ := exists_indep_encard_eq_eRk_sdiff_add_eRk (Matroid.sum' M) N
  rw [hNE] at hA hJ
  have hJX : J ⊆ Prod.snd ⁻¹' X := hNE ▸ hJ₂.subset_ground
  have hinj : InjOn Prod.snd J := (comap_indep_iff.1 hJ₂).2
  -- the elements of `X` all of whose copies lie outside `A`
  set T := {x | x ∈ X ∧ ∀ i, (i, x) ∉ A}
  have hfib : ∀ i, (M i).Indep (Prod.mk i ⁻¹' J) ∧ Prod.mk i ⁻¹' J ⊆ X :=
    fun i ↦ ⟨sum'_indep_iff.1 hJ₁ i, fun x hx ↦ hJX hx⟩
  refine ⟨fun i ↦ Prod.mk i ⁻¹' J, T, fun x hx ↦ hx.1, hfib, ?_, le_antisymm
    (encard_iUnion_le_encard_sdiff_add_sum_eRk (fun i ↦ (hfib i).1) (fun i ↦ (hfib i).2) T) ?_⟩
  · refine fun i j hij ↦ disjoint_left.2 fun x hxi hxj ↦ hij ?_
    exact (Prod.ext_iff.1 (hinj hxi hxj rfl)).1
  have hunion : (⋃ i, Prod.mk i ⁻¹' J) = Prod.snd '' J := by
    ext x
    simp
  rw [hunion, hinj.encard_image, hJ, add_comm ((Matroid.sum' M).eRk _)]
  gcongr
  · -- the copies of `X \ T` lie in `A`, so `X \ T` lies in the projection of `A`
    rw [hN, eRk_comap, eRk_freeOn (image_subset_iff.2 hA)]
    refine encard_le_encard fun x hx ↦ ?_
    obtain ⟨i, hi⟩ : ∃ i, (i, x) ∈ A := by
      by_contra! h
      exact hx.2 ⟨hx.1, h⟩
    exact ⟨(i, x), hi, rfl⟩
  · -- the copies of `T` lie outside `A`
    rw [eRk_sum']
    gcongr with i
    exact (M i).eRk_mono fun x hx ↦ ⟨hx.1, hx.2 i⟩

/-- If `X` has finite rank in each `M i`, there is a finite set `Y ⊆ X` containing a largest union
`J` of independent subsets of `X`, such that removing from `Y` any subset `D` of `J` leaves a set
of the same rank as `X \ D` in every `M i`. -/
private lemma exists_finite_subset_eRk_sdiff_eq [Finite ι] (M : ι → Matroid α) {X : Set α}
    (hX : ∀ i, (M i).IsRkFinite X) :
    ∃ (I : ι → Set α) (Y : Set α), Y.Finite ∧ Y ⊆ X ∧ (∀ i, (M i).Indep (I i) ∧ I i ⊆ Y) ∧
      (∀ I' : ι → Set α, (∀ i, (M i).Indep (I' i) ∧ I' i ⊆ X) →
        (⋃ i, I' i).encard ≤ (⋃ i, I i).encard) ∧
      ∀ D ⊆ ⋃ i, I i, ∀ i, (M i).eRk (Y \ D) = (M i).eRk (X \ D) := by
  have := Fintype.ofFinite ι
  -- the unions have boundedly many elements, so there is a largest one
  let S : Set ℕ∞ := {n | ∃ I : ι → Set α, (∀ i, (M i).Indep (I i) ∧ I i ⊆ X) ∧
    (⋃ i, I i).encard = n}
  have hfin : ∑ i, (M i).eRk X ≠ ⊤ := ENat.sum_ne_top.2 fun i _ ↦ (hX i).eRk_lt_top.ne
  have hle : ∀ I : ι → Set α, (∀ i, (M i).Indep (I i) ∧ I i ⊆ X) →
      (⋃ i, I i).encard ≤ ∑ i, (M i).eRk X := fun I hI ↦ by
    simpa using encard_iUnion_le_encard_sdiff_add_sum_eRk (fun i ↦ (hI i).1) (fun i ↦ (hI i).2) X
  have : Nonempty S := ⟨⟨0, fun _ ↦ ∅, by simp, by simp⟩⟩
  have hS : sSup S < ⊤ := (sSup_le <| by rintro _ ⟨I, hI, rfl⟩; exact hle I hI).trans_lt hfin.lt_top
  obtain ⟨I, hI, hIS⟩ := ENat.sSup_mem_of_nonempty_of_lt_top hS
  have hJ : (⋃ i, I i).Finite :=
    finite_iUnion fun i ↦ (hX i).finite_of_indep_subset (hI i).1 (hI i).2
  -- add to the union finite bases of the sets `X \ D`
  choose B hB using fun (D : Set α) (i : ι) ↦ (M i).exists_isBasis' (X \ D)
  have hYX : (⋃ i, I i) ∪ ⋃ D ∈ 𝒫 (⋃ i, I i), ⋃ i, B D i ⊆ X :=
    union_subset (iUnion_subset fun i ↦ (hI i).2)
      (iUnion₂_subset fun D _ ↦ iUnion_subset fun i ↦ (hB D i).subset.trans sdiff_subset)
  refine ⟨I, _, ?_, hYX, fun i ↦ ⟨(hI i).1, (subset_iUnion I i).trans subset_union_left⟩, ?_, ?_⟩
  · exact hJ.union (hJ.finite_subsets.biUnion fun D _ ↦ finite_iUnion fun i ↦
      ((hX i).subset sdiff_subset).finite_of_isBasis' (hB D i))
  · exact fun I' hI' ↦ hIS ▸ le_sSup ⟨I', hI', rfl⟩
  · intro D hD i
    refine le_antisymm ((M i).eRk_mono (sdiff_subset_sdiff_left hYX)) ?_
    rw [← (hB D i).eRk_eq_eRk]
    refine (M i).eRk_mono fun x hx ↦ ⟨Or.inr ?_, ((hB D i).subset hx).2⟩
    exact mem_biUnion (mem_powerset hD) (mem_iUnion.2 ⟨i, hx⟩)

/-- **The matroid union theorem** of Nash-Williams and Edmonds. For a family `M` of matroids on
one type, indexed by a finite type, and a set `X`, there are pairwise disjoint sets `I i ⊆ X`, with
`I i` independent in `M i`, and a set `T ⊆ X` such that
`(⋃ i, I i).encard = (X \ T).encard + ∑ i, (M i).eRk T`. By
`Matroid.encard_iUnion_le_encard_sdiff_add_sum_eRk`, the sets `I i` then maximize
`(⋃ i, I i).encard` among families of independent subsets of `X`, and `T` minimizes
`(X \ T).encard + ∑ i, (M i).eRk T`. Since `encard` is `⊤` on every infinite set, a maximum of `⊤`
says only that the union is infinite, not that its cardinality is greatest. -/
theorem exists_iUnion_indep_encard_eq [Fintype ι] (M : ι → Matroid α) (X : Set α) :
    ∃ (I : ι → Set α) (T : Set α), T ⊆ X ∧ (∀ i, (M i).Indep (I i) ∧ I i ⊆ X) ∧
      Pairwise (Disjoint on I) ∧ (⋃ i, I i).encard = (X \ T).encard + ∑ i, (M i).eRk T := by
  by_cases hX : ∀ i, (M i).IsRkFinite X
  swap
  · -- a basis of `X` in a matroid where `X` has infinite rank, and `T = X`, give `⊤ = ⊤`
    classical
    obtain ⟨i₀, hi₀⟩ := not_forall.1 hX
    obtain ⟨B, hB⟩ := (M i₀).exists_isBasis' X
    refine ⟨fun i ↦ if i = i₀ then B else ∅, X, subset_rfl, fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · exact h ▸ ⟨hB.indep, hB.subset⟩
      · exact ⟨(M i).empty_indep, empty_subset X⟩
    · simp only [Function.onFun]
      split_ifs with hi hj hj
      · exact absurd (hi.trans hj.symm) hij
      all_goals simp
    · rw [Set.sdiff_self, encard_empty, zero_add, ENat.sum_eq_top.2
        ⟨i₀, Finset.mem_univ i₀, eRk_eq_top_iff.2 hi₀⟩, ← eRk_eq_top_iff.2 hi₀,
        ← hB.encard_eq_eRk]
      refine congrArg encard (subset_antisymm (iUnion_subset fun i ↦ ?_) (subset_iUnion_of_subset i₀
        (by simp)))
      split_ifs <;> simp
  obtain ⟨K, Y, hY, hYX, hK, hmax, hrk⟩ := exists_finite_subset_eRk_sdiff_eq M hX
  obtain ⟨I, T, hTY, hI, hdisj, hIT⟩ := exists_iUnion_indep_encard_eq_of_finite M hY
  have hIX : ∀ i, (M i).Indep (I i) ∧ I i ⊆ X := fun i ↦ ⟨(hI i).1, (hI i).2.trans hYX⟩
  have hKY : ⋃ i, K i ⊆ Y := iUnion_subset fun i ↦ (hK i).2
  -- by maximality of `⋃ i, K i`, the elements of `Y` outside `T` all lie in it
  have hsub : (⋃ i, K i) \ T = Y \ T := by
    refine (hY.subset sdiff_subset).eq_of_subset_of_encard_le' (sdiff_subset_sdiff_left hKY) ?_
    have hT : ∑ i, (M i).eRk T ≠ ⊤ :=
      ENat.sum_ne_top.2 fun i _ ↦ ((hX i).subset (hTY.trans hYX)).eRk_lt_top.ne
    refine (ENat.add_le_add_iff_right hT).1 ?_
    rw [← hIT]
    exact (hmax I hIX).trans (encard_iUnion_le_encard_sdiff_add_sum_eRk (fun i ↦ (hK i).1)
      (fun i ↦ subset_iUnion K i) T)
  refine ⟨I, X \ (Y \ T), sdiff_subset, hIX, hdisj, ?_⟩
  have hD : Y \ T ⊆ ⋃ i, K i := hsub ▸ sdiff_subset
  rw [hIT, sdiff_sdiff_cancel_left (sdiff_subset.trans hYX)]
  simp_rw [← hrk _ hD, sdiff_sdiff_cancel_left hTY]

/-- The exchange step behind the matroid union: if `K` and `K'` are families of pairwise disjoint
sets, independent in `M i`, with `K i` smaller than `K' i`, then for some `e ∈ K' i \ K i` the
family obtained by moving `e` into `K i` is a family of pairwise disjoint independent sets with
union `insert e (⋃ j, K j)`, and it has one more element in common with `K'` than `K`. -/
private lemma exists_exchange [Fintype ι] [∀ i, (M i).RankFinite] {K K' : ι → Set α} {i : ι}
    (hK : ∀ j, (M j).Indep (K j)) (hK' : ∀ j, (M j).Indep (K' j))
    (hdisj : Pairwise (Disjoint on K)) (hdisj' : Pairwise (Disjoint on K'))
    (hlt : (K i).encard < (K' i).encard) :
    ∃ e ∈ K' i, ∃ L : ι → Set α, (∀ j, (M j).Indep (L j)) ∧ Pairwise (Disjoint on L) ∧
      ⋃ j, L j = insert e (⋃ j, K j) ∧
      ∑ j, (L j ∩ K' j).ncard = ∑ j, (K j ∩ K' j).ncard + 1 := by
  classical
  obtain ⟨e, ⟨heK', heK⟩, hins⟩ := (hK i).exists_insert_of_encard_lt (hK' i) hlt
  -- `e` is added to `K i` and removed from every other set
  refine ⟨e, heK', fun j ↦ if j = i then insert e (K j) else K j \ {e}, fun j ↦ ?_, ?_, ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact h ▸ hins
    · exact (hK j).subset sdiff_subset
  · intro j k hjk
    simp only [Function.onFun]
    split_ifs with hj hk hk
    · exact absurd (hj.trans hk.symm) hjk
    · subst hj
      exact disjoint_insert_left.2 ⟨fun h ↦ h.2 rfl,
        (hdisj hjk).mono_right sdiff_subset⟩
    · subst hk
      exact disjoint_insert_right.2 ⟨fun h ↦ h.2 rfl,
        (hdisj hjk).mono_left sdiff_subset⟩
    · exact (hdisj hjk).mono sdiff_subset sdiff_subset
  · ext x
    simp only [mem_iUnion, mem_insert_iff]
    constructor
    · rintro ⟨j, hj⟩
      split_ifs at hj with h
      · obtain rfl | hx := hj
        · exact Or.inl rfl
        · exact Or.inr ⟨j, hx⟩
      · exact Or.inr ⟨j, hj.1⟩
    · rintro (rfl | ⟨j, hx⟩)
      · exact ⟨i, by simp⟩
      by_cases hxe : x = e
      · exact ⟨i, by simp [hxe]⟩
      by_cases hj : j = i
      · exact ⟨i, by simp [← hj, hx]⟩
      · exact ⟨j, by simp [hj, hx, hxe]⟩
  · -- only the term of index `i` changes, by the element `e`
    have hterm : ∀ j, ((if j = i then insert e (K j) else K j \ {e}) ∩ K' j).ncard =
        (K j ∩ K' j).ncard + if j = i then 1 else 0 := by
      intro j
      split_ifs with h
      · subst h
        rw [insert_inter_of_mem heK',
          ncard_insert_of_notMem (notMem_subset inter_subset_left heK)
            ((hK' j).finite.subset inter_subset_right)]
      · have heK'j : e ∉ K' j := disjoint_left.1 (hdisj' (Ne.symm h)) heK'
        rw [← inter_sdiff_right_comm,
          sdiff_singleton_eq_self (notMem_subset inter_subset_right heK'j), add_zero]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Two unions of independent sets of matroids of finite rank satisfy the augmentation property:
if `⋃ i, I i` has fewer elements than `⋃ i, I' i`, some element of the second can be added to the
first so that the result is again such a union. -/
private lemma exists_insert_iUnion_indep [Finite ι] [∀ i, (M i).RankFinite]
    {I I' : ι → Set α} (hI : ∀ i, (M i).Indep (I i)) (hI' : ∀ i, (M i).Indep (I' i))
    (hlt : (⋃ i, I i).encard < (⋃ i, I' i).encard) :
    ∃ e ∈ ⋃ i, I' i, e ∉ ⋃ i, I i ∧
      ∃ L : ι → Set α, (∀ i, (M i).Indep (L i)) ∧ ⋃ i, L i = insert e (⋃ i, I i) := by
  have := Fintype.ofFinite ι
  set J := ⋃ i, I i
  have hJfin : J.Finite := finite_iUnion fun i ↦ (hI i).finite
  -- a disjoint decomposition of the larger union
  obtain ⟨K', hK'I', hK'eq, hdisj'⟩ := Fintype.exists_disjointed_le I'
  simp only [Finset.sup_univ_eq_iSup, iSup_eq_iUnion] at hK'eq
  have hK' : ∀ i, (M i).Indep (K' i) := fun i ↦ (hI' i).subset (hK'I' i)
  -- among the disjoint decompositions of `J`, one with the most elements in common with `K'`
  set S := {K : ι → Set α | (∀ i, (M i).Indep (K i)) ∧ Pairwise (Disjoint on K) ∧ ⋃ i, K i = J}
  have hSfin : S.Finite := (Finite.pi' fun _ ↦ hJfin.finite_subsets).subset
    fun K hK i ↦ hK.2.2 ▸ subset_iUnion K i
  have hSne : S.Nonempty := by
    obtain ⟨K, hKI, hKeq, hdisj⟩ := Fintype.exists_disjointed_le I
    simp only [Finset.sup_univ_eq_iSup, iSup_eq_iUnion] at hKeq
    exact ⟨K, fun i ↦ (hI i).subset (hKI i), hdisj, hKeq⟩
  obtain ⟨K, ⟨hK, hdisj, hKeq⟩, hmax⟩ :=
    exists_max_image S (fun K ↦ ∑ i, (K i ∩ K' i).ncard) hSfin hSne
  -- some part of `K` is smaller than the corresponding part of `K'`
  obtain ⟨i, hi⟩ : ∃ i, (K i).encard < (K' i).encard := by
    by_contra! h
    rw [← hK'eq, ← hKeq, encard_iUnion_of_finite hdisj', encard_iUnion_of_finite hdisj,
      finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at hlt
    exact (Finset.sum_le_sum fun i _ ↦ h i).not_gt hlt
  obtain ⟨e, heK', L, hL, hdisjL, hLeq, hLsum⟩ := exists_exchange hK hK' hdisj hdisj' hi
  rw [hKeq] at hLeq
  -- the new element lies outside `J`, since otherwise `L` would be a better decomposition of `J`
  have heJ : e ∉ J := fun heJ ↦ by
    have := hmax L ⟨hL, hdisjL, by rw [hLeq, insert_eq_of_mem heJ]⟩
    omega
  exact ⟨e, hK'eq ▸ mem_iUnion.2 ⟨i, heK'⟩, heJ, L, hL, hLeq⟩

/-- **The union matroid.** For a family `M` of matroids of finite rank on one type, indexed by a
finite type, there is a matroid with ground set `⋃ i, (M i).E` whose independent sets are exactly
the unions `⋃ i, I i` of sets `I i` independent in `M i`. -/
theorem exists_matroid_indep_iff_iUnion [Finite ι] (M : ι → Matroid α)
    [∀ i, (M i).RankFinite] :
    ∃ N : Matroid α, N.E = ⋃ i, (M i).E ∧
      ∀ J, N.Indep J ↔ ∃ I : ι → Set α, (∀ i, (M i).Indep (I i)) ∧ ⋃ i, I i = J := by
  have := Fintype.ofFinite ι
  -- a union has at most as many elements as the sum of the ranks
  lift ∑ i, (M i).eRank to ℕ using
    ENat.sum_ne_top.2 fun i _ ↦ (M i).eRank_ne_top_iff.2 inferInstance with n hn
  let P : Set α → Prop := fun J ↦ ∃ I : ι → Set α, (∀ i, (M i).Indep (I i)) ∧ ⋃ i, I i = J
  refine ⟨(IndepMatroid.ofBddAugment (⋃ i, (M i).E) P ⟨fun _ ↦ ∅, fun i ↦ (M i).empty_indep,
    iUnion_empty⟩ ?_ ?_ ⟨n, ?_⟩ ?_).matroid, rfl, fun J ↦ Iff.rfl⟩
  · rintro J J' ⟨I, hI, rfl⟩ hJJ'
    exact ⟨fun i ↦ I i ∩ J, fun i ↦ (hI i).subset inter_subset_left,
      by rw [← iUnion_inter, inter_eq_right.2 hJJ']⟩
  · rintro J J' ⟨I, hI, rfl⟩ ⟨I', hI', rfl⟩ hlt
    exact exists_insert_iUnion_indep hI hI' hlt
  · rintro J ⟨I, hI, rfl⟩
    rw [hn]
    exact (encard_iUnion_le_of_fintype I).trans
      (Finset.sum_le_sum fun i _ ↦ (hI i).encard_le_eRank)
  · rintro J ⟨I, hI, rfl⟩
    exact iUnion_mono fun i ↦ (hI i).subset_ground

end Matroid
