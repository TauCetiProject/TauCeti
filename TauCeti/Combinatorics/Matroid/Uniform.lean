/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Matroid.Loop
public import Mathlib.Combinatorics.Matroid.Map
public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import TauCeti.Combinatorics.Matroid.Flat.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite

/-!
# Uniform matroids

The uniform matroid `Matroid.uniformOn E k` on a set `E` has as its independent sets the subsets of
`E` with at most `k` elements. On a ground set with `n ≥ k` elements it is the matroid `U_{k,n}`.
The ground set may be infinite, and it may have fewer than `k` elements, in which case every subset
is independent.

The proper flats of a uniform matroid are the proper subsets of `E` with fewer than `k` elements,
the restrictions to these flats are free, and the contractions by them are again uniform. So sums
over the lattice of flats of a uniform matroid, such as its characteristic polynomial and the
recursion for its Kazhdan–Lusztig polynomial, become sums over the subsets of a set.

## Main definitions

* `Matroid.uniformOn E k`: the uniform matroid of rank at most `k` on `E`.

## Main results

* `Matroid.eRk_uniformOn`, `Matroid.eRank_uniformOn`: ranks.
* `Matroid.uniformOn_isBase_iff`, `Matroid.uniformOn_spanning_iff`: the bases and the spanning sets.
* `Matroid.uniformOn_closure_eq`: the closure of a set.
* `Matroid.isFlat_uniformOn_iff`: the flats are `E` and its subsets with fewer than `k` elements.
* `Matroid.uniformOn_restrict`, `Matroid.uniformOn_restrict_of_encard_le`,
  `Matroid.uniformOn_contract`: the minors of a uniform matroid.
* `Matroid.map_uniformOn`: relabelling the ground set of a uniform matroid.

## References

* J. G. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011, Example 1.2.7.
-/

public section

open Set

namespace Matroid

variable {α : Type*} {E I X C R : Set α} {k : ℕ}

/-- The **uniform matroid** on `E` whose independent sets are the subsets of `E` with at most `k`
elements. -/
def uniformOn (E : Set α) (k : ℕ) : Matroid α :=
  (IndepMatroid.ofBddAugment E (fun I ↦ I ⊆ E ∧ I.encard ≤ k)
    (by simp)
    (fun _ _ hJ hIJ ↦ ⟨hIJ.trans hJ.1, (encard_le_encard hIJ).trans hJ.2⟩)
    (fun I J hI hJ hIJ ↦ by
      obtain ⟨e, heJ, heI⟩ := not_subset.1 fun h ↦ (encard_le_encard h).not_gt hIJ
      refine ⟨e, heJ, heI, insert_subset (hJ.1 heJ) hI.1, ?_⟩
      rw [encard_insert_of_notMem heI]
      exact (Order.add_one_le_of_lt hIJ).trans hJ.2)
    ⟨k, fun _ hI ↦ hI.2⟩
    fun _ hI ↦ hI.1).matroid

@[simp] lemma uniformOn_ground (E : Set α) (k : ℕ) : (uniformOn E k).E = E := (rfl)

@[simp] lemma uniformOn_indep_iff : (uniformOn E k).Indep I ↔ I ⊆ E ∧ I.encard ≤ k := (Iff.rfl)

instance uniformOn_rankFinite (E : Set α) (k : ℕ) : (uniformOn E k).RankFinite := by
  rw [uniformOn]
  exact IndepMatroid.ofBddAugment_rankFinite ..

instance uniformOn_finite (E : Set α) [Finite E] (k : ℕ) : (uniformOn E k).Finite :=
  ⟨by simpa using toFinite E⟩

/-- If `E` has at most `k` elements, then every subset of `E` is independent in
`uniformOn E k`. -/
lemma uniformOn_eq_freeOn (h : E.encard ≤ k) : uniformOn E k = freeOn E :=
  eq_freeOn_iff.2 ⟨uniformOn_ground E k, uniformOn_indep_iff.2 ⟨Subset.rfl, h⟩⟩

@[simp] lemma uniformOn_zero (E : Set α) : uniformOn E 0 = loopyOn E :=
  ext_indep (by simp) fun I hI ↦ by
    rw [uniformOn_ground] at hI
    simp [hI]

@[simp] lemma uniformOn_empty (α : Type*) (k : ℕ) : uniformOn (∅ : Set α) k = emptyOn α := by
  rw [uniformOn_eq_freeOn (by simp), freeOn_empty]

/-! ### Rank -/

/-- The rank of a set `X` in `uniformOn E k` is the number of elements of `X` in `E`, or `k` if
there are more than `k` of them. -/
@[simp] lemma eRk_uniformOn (E X : Set α) (k : ℕ) :
    (uniformOn E k).eRk X = min (X ∩ E).encard k := by
  refine le_antisymm (eRk_le_iff.2 fun I hIX hI ↦ ?_) ?_
  · rw [uniformOn_indep_iff] at hI
    exact le_min (encard_le_encard (subset_inter hIX hI.1)) hI.2
  · obtain ⟨I, hI, hIc⟩ := exists_subset_encard_eq (min_le_left (X ∩ E).encard k)
    exact le_eRk_iff.2 ⟨I, hI.trans inter_subset_left,
      uniformOn_indep_iff.2 ⟨hI.trans inter_subset_right, hIc.trans_le (min_le_right _ _)⟩, hIc⟩

@[simp] lemma eRank_uniformOn (E : Set α) (k : ℕ) :
    (uniformOn E k).eRank = min E.encard k := by
  rw [← eRk_ground, eRk_uniformOn, uniformOn_ground, inter_self]

/-- If `E` has at least `k` elements, the bases of `uniformOn E k` are the subsets of `E` with
exactly `k` elements. -/
lemma uniformOn_isBase_iff (hk : k ≤ E.encard) :
    (uniformOn E k).IsBase X ↔ X ⊆ E ∧ X.encard = k := by
  refine ⟨fun h ↦ ⟨by simpa using h.subset_ground, ?_⟩, fun h ↦ ?_⟩
  · rw [h.encard_eq_eRank, eRank_uniformOn, min_eq_right hk]
  · have hX : (uniformOn E k).Indep X := uniformOn_indep_iff.2 ⟨h.1, h.2.le⟩
    refine hX.isBase_of_eRk_ge hX.finite ?_
    rw [hX.eRk_eq_encard, h.2, eRank_uniformOn, min_eq_right hk]

/-- A uniform matroid of positive rank has no loops. -/
instance uniformOn_loopless (E : Set α) (k : ℕ) [NeZero k] : (uniformOn E k).Loopless :=
  loopless_iff_forall_isNonloop.2 fun e he ↦ by
    rw [uniformOn_ground] at he
    rw [← indep_singleton, uniformOn_indep_iff, singleton_subset_iff, encard_singleton]
    exact ⟨he, by exact_mod_cast NeZero.one_le⟩

/-- The spanning sets of `uniformOn E k` are the subsets of `E` with at least `k` elements, or only
`E` itself if `E` has fewer than `k` elements. -/
@[simp] lemma uniformOn_spanning_iff :
    (uniformOn E k).Spanning X ↔ X ⊆ E ∧ min E.encard k ≤ X.encard := by
  rw [spanning_iff_eRk_le', eRk_uniformOn, eRank_uniformOn, uniformOn_ground, and_comm]
  refine and_congr_right fun hX ↦ ?_
  rw [inter_eq_left.2 hX, le_min_iff, and_iff_left (min_le_right _ _)]

/-! ### Closure and flats -/

/-- The closure of `X` in `uniformOn E k` is `X ∩ E` if this set has fewer than `k` elements, and
`E` otherwise. -/
@[simp] lemma uniformOn_closure_eq (E X : Set α) (k : ℕ) :
    (uniformOn E k).closure X = if (X ∩ E).encard < k then X ∩ E else E := by
  rw [← closure_inter_ground, uniformOn_ground]
  split_ifs with h
  · have hX : (uniformOn E k).Indep (X ∩ E) := uniformOn_indep_iff.2 ⟨inter_subset_right, h.le⟩
    refine (subset_closure _ _ hX.subset_ground).antisymm' fun e he ↦ ?_
    by_contra heX
    have heE : e ∈ E := by simpa using (uniformOn E k).mem_ground_of_mem_closure he
    refine ((hX.mem_closure_iff_of_notMem heX).1 he).not_indep
      (uniformOn_indep_iff.2 ⟨insert_subset heE inter_subset_right, ?_⟩)
    rw [encard_insert_of_notMem heX]
    exact Order.add_one_le_of_lt h
  · have hX : (uniformOn E k).Spanning (X ∩ E) :=
      uniformOn_spanning_iff.2 ⟨inter_subset_right, min_le_of_right_le (not_lt.1 h)⟩
    rw [hX.closure_eq, uniformOn_ground]

/-- The flats of `uniformOn E k` are the whole set `E` and its subsets with fewer than `k`
elements. -/
@[simp] lemma isFlat_uniformOn_iff :
    (uniformOn E k).IsFlat X ↔ X = E ∨ X ⊆ E ∧ X.encard < k := by
  rw [isFlat_iff_closure_eq, uniformOn_closure_eq]
  split_ifs with h
  · refine inter_eq_left.trans ⟨fun hX ↦ .inr ⟨hX, by rwa [inter_eq_left.2 hX] at h⟩, ?_⟩
    rintro (rfl | hX)
    exacts [Subset.rfl, hX.1]
  · refine ⟨fun hX ↦ .inl hX.symm, ?_⟩
    rintro (rfl | ⟨hX, hXk⟩)
    exacts [rfl, absurd (by rwa [inter_eq_left.2 hX]) h]

/-- If the finite set `E` has at least `k` elements, then a sum over the lattice of flats of
`uniformOn E k` is a sum over the subsets of `E` with fewer than `k` elements, and one further term
for `E` itself. -/
lemma sum_flat_uniformOn {N : Type*} [AddCommMonoid N] [Finite E] (hk : k ≤ E.ncard)
    (f : Set α → N) :
    ∑ F ∈ Finset.Icc (⊥ : (uniformOn E k).Flat) ⊤, f F =
      f E + ∑ A ∈ E.toFinite.toFinset.powerset with A.card < k, f A := by
  classical
  have hlt {A : Finset α} : (A : Set α).encard < k ↔ A.card < k := by
    rw [encard_coe_eq_coe_finsetCard, Nat.cast_lt]
  rw [← Finset.add_sum_Ico_eq_sum_Icc bot_le]
  refine congr_arg₂ _ (by simp) (Eq.symm (Finset.sum_bij'
    (fun A hA ↦ ⟨A, isFlat_uniformOn_iff.2 (.inr ?_)⟩)
    (fun F _ ↦ (E.toFinite.subset
      (F.coe_subset_ground.trans_eq (uniformOn_ground E k))).toFinset)
    (fun A hA ↦ ?_) (fun F hF ↦ ?_) ?_ ?_ ?_))
  · simpa [hlt] using hA
  · simp only [Finset.mem_filter, Finset.mem_powerset, Finite.subset_toFinset] at hA
    refine Finset.mem_Ico.2 ⟨bot_le, lt_top_iff_ne_top.2 fun h ↦ ?_⟩
    have hAE : (A : Set α) = E := by simpa using congr_arg SetLike.coe h
    rw [← hAE, ncard_coe_finset] at hk
    omega
  · have hFE : (F : Set α) ≠ E := fun h ↦
      (Finset.mem_Ico.1 hF).2.ne (SetLike.coe_injective (h.trans (by simp)))
    obtain ⟨hFE', hFk⟩ := (isFlat_uniformOn_iff.1 F.isFlat).resolve_left hFE
    simp only [Finset.mem_filter, Finset.mem_powerset, Finite.subset_toFinset, Finite.coe_toFinset]
    exact ⟨hFE', hlt.1 (by simpa using hFk)⟩
  · simp
  · exact fun F _ ↦ SetLike.coe_injective (by simp)
  · simp

/-! ### Minors -/

/-- The restriction of a uniform matroid to a subset of its ground set is uniform. -/
lemma uniformOn_restrict (hR : R ⊆ E) (k : ℕ) : uniformOn E k ↾ R = uniformOn R k :=
  ext_indep (by simp) fun I hI ↦ by
    rw [restrict_ground_eq] at hI
    simp [hI, hI.trans hR]

/-- A uniform matroid restricts to a free matroid on a set with at most `k` elements. In
particular, its restriction to a proper flat is free. -/
lemma uniformOn_restrict_of_encard_le (hR : R ⊆ E) (hk : R.encard ≤ k) :
    uniformOn E k ↾ R = freeOn R := by
  rw [uniformOn_restrict hR, uniformOn_eq_freeOn hk]

/-- The contraction of a uniform matroid by a finite set `C` is uniform. If `C` has at least `k`
elements, it has rank zero. -/
lemma uniformOn_contract (hC : C ⊆ E) (hCfin : C.Finite) (k : ℕ) :
    uniformOn E k ／ C = uniformOn (E \ C) (k - C.ncard) := by
  obtain hk | hk := le_total C.ncard k
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hind : (uniformOn E (C.ncard + r)).Indep C :=
      uniformOn_indep_iff.2 ⟨hC, by rw [← hCfin.cast_ncard_eq]; exact_mod_cast hk⟩
    refine ext_indep (by simp) fun I hI ↦ ?_
    rw [contract_ground, uniformOn_ground] at hI
    have hIC : Disjoint I C := (subset_sdiff.1 hI).2
    rw [hind.contract_indep_iff, uniformOn_indep_iff, uniformOn_indep_iff, encard_union_eq hIC,
      Nat.add_sub_cancel_left, Nat.cast_add, hCfin.cast_ncard_eq, add_comm I.encard,
      ENat.add_le_add_iff_left (encard_ne_top_iff.2 hCfin)]
    simp [hIC, hC, subset_sdiff]
  · -- Here `C` spans, so the contraction consists of loops.
    have hkC : (k : ℕ∞) ≤ C.encard := by rw [← hCfin.cast_ncard_eq]; exact_mod_cast hk
    have hC' : (uniformOn E k).Spanning C :=
      uniformOn_spanning_iff.2 ⟨hC, min_le_of_right_le hkC⟩
    rw [Nat.sub_eq_zero_of_le hk, uniformOn_zero, hC'.contract_eq_loopyOn, uniformOn_ground]

/-! ### Relabelling -/

/-- Relabelling the ground set of a uniform matroid gives the uniform matroid on the image. -/
@[simp] lemma map_uniformOn {β : Type*} {f : α → β} (hf : InjOn f (uniformOn E k).E) :
    (uniformOn E k).map f hf = uniformOn (f '' E) k := by
  refine ext_indep (by simp) fun I hI ↦ ?_
  rw [map_ground] at hI
  obtain ⟨J, hJE, rfl⟩ := subset_image_iff.1 hI
  rw [map_image_indep_iff hJE, uniformOn_indep_iff, uniformOn_indep_iff,
    (hf.mono hJE).encard_image]
  rw [uniformOn_ground] at hJE
  simp [hJE, image_mono hJE]

end Matroid
