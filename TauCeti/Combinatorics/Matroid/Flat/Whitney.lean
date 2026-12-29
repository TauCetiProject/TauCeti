/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Card
public import TauCeti.Combinatorics.Matroid.Flat.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Prod
import TauCeti.Combinatorics.Matroid.Rank.ENat

/-!
# Doubly indexed Whitney numbers of a matroid

The doubly indexed Whitney number of the second kind `W_{i,j}` of a matroid `M` is the number of
pairs of flats `F ≤ G` with `r(F) = i` and `r(G) = j`. For `i = 0` it is the number of flats of
rank `j`, a Whitney number of the second kind. These numbers express the low-degree coefficients
of the Kazhdan–Lusztig polynomial of a matroid.

Counting the pairs by their smaller flat writes `W_{i,j}` as a sum, over the flats `F` of rank
`i`, of the number of flats of rank `j - i` of the contraction `M ／ F`. Counting them by their
larger flat writes it as a sum, over the flats `G` of rank `j`, of the number of flats of rank `i`
of the restriction `M ↾ G`.

## Main definitions

* `Matroid.doublyIndexedWhitneyNumber M i j`: the number `W_{i,j}`.

## Main results

* `Matroid.doublyIndexedWhitneyNumber_zero_left`: `W_{0,j}` is the number of flats of rank `j`.
  `Matroid.doublyIndexedWhitneyNumber_zero_left_eq_card` counts them as a `Finset`.
* `Matroid.doublyIndexedWhitneyNumber_zero_zero`, `Matroid.doublyIndexedWhitneyNumber_self`,
  `Matroid.doublyIndexedWhitneyNumber_eq_zero_of_lt`,
  `Matroid.doublyIndexedWhitneyNumber_eq_zero_of_toNat_eRank_lt`: the boundary values,
  `W_{0,0} = 1`, `W_{i,i} = W_{0,i}`, and `W_{i,j} = 0` for `j < i` or `r(M) < j`.
* `Matroid.doublyIndexedWhitneyNumber_eq_of_orderIso`: `W_{i,j}` depends only on the lattice of
  flats.
* `Matroid.ncard_setOf_le_toNat_eRk_eq_contract`, `Matroid.ncard_setOf_le_toNat_eRk_eq_restrict`:
  the flats of rank `j` above a flat `F`, and those of rank `i` below a flat `G`, counted in the
  contraction `M ／ F` and in the restriction `M ↾ G`.
* `Matroid.doublyIndexedWhitneyNumber_eq_sum_contract`,
  `Matroid.doublyIndexedWhitneyNumber_eq_sum_restrict`: the two ways of counting the pairs.

## References

* B. Elias, N. Proudfoot and M. Wakefield, *The Kazhdan–Lusztig polynomial of a matroid*,
  arXiv:1412.7408v2, Propositions 2.12 and 2.16, where these numbers give the linear and
  quadratic coefficients of Kazhdan–Lusztig polynomials.
-/

public section

open Set

namespace Matroid

variable {α : Type*} (M : Matroid α)

/-- The **doubly indexed Whitney number of the second kind** `W_{i,j}` of a matroid: the number of
pairs of flats `F ≤ G` with `r(F) = i` and `r(G) = j`. Ranks are read as natural numbers, so the
number is meaningful for matroids of finite rank with finitely many flats. -/
noncomputable def doublyIndexedWhitneyNumber (i j : ℕ) : ℕ :=
  {p : M.Flat × M.Flat | p.1 ≤ p.2 ∧ (M.eRk p.1).toNat = i ∧ (M.eRk p.2).toNat = j}.ncard

/-- `W_{i,j}` is the number of pairs of flats `F ≤ G` with `r(F) = i` and `r(G) = j`. -/
theorem doublyIndexedWhitneyNumber_def (i j : ℕ) :
    M.doublyIndexedWhitneyNumber i j =
      {p : M.Flat × M.Flat | p.1 ≤ p.2 ∧ (M.eRk p.1).toNat = i ∧ (M.eRk p.2).toNat = j}.ncard :=
  (rfl)

/-- In a matroid of finite rank, `W_{0,j}` is the number of flats of rank `j`, as the only flat of
rank zero is the flat of loops. -/
theorem doublyIndexedWhitneyNumber_zero_left [M.RankFinite] (j : ℕ) :
    M.doublyIndexedWhitneyNumber 0 j = {G : M.Flat | (M.eRk G).toNat = j}.ncard := by
  rw [doublyIndexedWhitneyNumber_def]
  refine ncard_congr (fun p _ ↦ p.2) (fun p hp ↦ hp.2.2) (fun p q hp hq h ↦ ?_) fun G hG ↦
    ⟨(⊥, G), ⟨bot_le, (Flat.toNat_eRk_eq_zero_iff (M.isRkFinite_set _)).2 rfl, hG⟩, rfl⟩
  have hp₁ := (Flat.toNat_eRk_eq_zero_iff (M.isRkFinite_set _)).1 hp.2.1
  have hq₁ := (Flat.toNat_eRk_eq_zero_iff (M.isRkFinite_set _)).1 hq.2.1
  exact Prod.ext (hp₁.trans hq₁.symm) h

/-- In a matroid of finite rank with finitely many flats, `W_{0,j}` is the cardinality of the
finite set of flats of rank `j`. -/
theorem doublyIndexedWhitneyNumber_zero_left_eq_card [M.RankFinite] [Fintype M.Flat] (j : ℕ) :
    M.doublyIndexedWhitneyNumber 0 j =
      (Finset.univ.filter fun G : M.Flat ↦ (M.eRk G).toNat = j).card := by
  rw [doublyIndexedWhitneyNumber_zero_left, ← ncard_coe_finset, Finset.coe_filter_univ]

/-- In a matroid of finite rank, `W_{0,0} = 1`: the flat of loops is the only flat of rank zero. -/
@[simp]
theorem doublyIndexedWhitneyNumber_zero_zero [M.RankFinite] :
    M.doublyIndexedWhitneyNumber 0 0 = 1 := by
  rw [doublyIndexedWhitneyNumber_zero_left, ← ncard_singleton (⊥ : M.Flat)]
  congr 1
  ext G
  exact Flat.toNat_eRk_eq_zero_iff (M.isRkFinite_set _)

/-- `W_{i,i} = W_{0,i}`: a flat of finite rank contained in a flat of the same rank is equal to
it, and a flat of nonzero finite rank only contains flats of finite rank. -/
theorem doublyIndexedWhitneyNumber_self (i : ℕ) :
    M.doublyIndexedWhitneyNumber i i = M.doublyIndexedWhitneyNumber 0 i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rfl
  -- A flat whose rank, read as a natural number, is `i > 0` has finite rank.
  have hfin {F : M.Flat} (hF : (M.eRk F).toNat = i) : M.IsRkFinite F :=
    eRk_ne_top_iff.1 fun h ↦ hi.ne' (by rw [← hF, h, ENat.toNat_top])
  have key {F G : M.Flat} (hle : F ≤ G) (hG : (M.eRk G).toNat = i)
      (h : (M.eRk F).toNat = (M.eRk G).toNat) : F = G := by
    have hF := hfin (h.trans hG)
    refine hle.eq_of_not_lt fun hlt ↦ ?_
    have := Flat.eRk_lt_eRk_of_lt hlt hF
    rw [← ENat.natCast_toNat (eRk_ne_top_iff.2 hF),
      ← ENat.natCast_toNat (eRk_ne_top_iff.2 (hfin hG)), h] at this
    exact lt_irrefl _ this
  rw [doublyIndexedWhitneyNumber_def, doublyIndexedWhitneyNumber_def]
  refine ncard_congr (fun p _ ↦ (⊥, p.2)) (fun p hp ↦ ⟨bot_le, by simp, hp.2.2⟩)
    (fun p q hp hq h ↦ ?_) fun q hq ↦ ⟨(q.2, q.2), ⟨le_rfl, hq.2.2, hq.2.2⟩, ?_⟩
  · have h₂ : p.2 = q.2 := (Prod.ext_iff.1 h).2
    exact Prod.ext ((key hp.1 hp.2.2 (hp.2.1.trans hp.2.2.symm)).trans
      (h₂.trans (key hq.1 hq.2.2 (hq.2.1.trans hq.2.2.symm)).symm)) h₂
  · have hq₁ : M.IsRkFinite q.1 :=
      (hfin hq.2.2).subset (SetLike.coe_subset_coe.2 hq.1)
    exact Prod.ext ((Flat.toNat_eRk_eq_zero_iff hq₁).1 hq.2.1).symm rfl

/-- In a matroid of finite rank, `W_{i,j} = 0` for `j < i`, as a flat contained in another has at
most its rank. -/
theorem doublyIndexedWhitneyNumber_eq_zero_of_lt [M.RankFinite] {i j : ℕ} (h : j < i) :
    M.doublyIndexedWhitneyNumber i j = 0 := by
  rw [doublyIndexedWhitneyNumber_def]
  refine (congrArg ncard (eq_empty_iff_forall_notMem.2 ?_)).trans (ncard_empty _)
  rintro ⟨F, G⟩ ⟨hFG, rfl, rfl⟩
  exact h.not_ge (M.toNat_eRk_mono hFG)

/-- In a matroid of finite rank, `W_{i,j} = 0` for `r(M) < j`, as no flat has rank above the rank
of the matroid. -/
theorem doublyIndexedWhitneyNumber_eq_zero_of_toNat_eRank_lt [M.RankFinite] {i j : ℕ}
    (h : M.eRank.toNat < j) : M.doublyIndexedWhitneyNumber i j = 0 := by
  rw [doublyIndexedWhitneyNumber_def]
  refine (congrArg ncard (eq_empty_iff_forall_notMem.2 ?_)).trans (ncard_empty _)
  rintro ⟨F, G⟩ ⟨-, -, rfl⟩
  exact h.not_ge (M.toNat_eRk_le_toNat_eRank G)

variable {M}

/-- The doubly indexed Whitney numbers depend only on the lattice of flats. -/
theorem doublyIndexedWhitneyNumber_eq_of_orderIso {β : Type*} {N : Matroid β}
    (e : M.Flat ≃o N.Flat) (i j : ℕ) :
    M.doublyIndexedWhitneyNumber i j = N.doublyIndexedWhitneyNumber i j := by
  rw [doublyIndexedWhitneyNumber_def, doublyIndexedWhitneyNumber_def]
  refine ncard_congr (fun p _ ↦ (e p.1, e p.2)) (fun p hp ↦ ?_)
    (fun p q _ _ h ↦ Prod.ext (e.injective (Prod.ext_iff.1 h).1) (e.injective (Prod.ext_iff.1 h).2))
    fun q hq ↦ ⟨(e.symm q.1, e.symm q.2), ?_, by simp⟩
  · simpa only [mem_ofPred_eq, e.le_iff_le, Flat.eRk_orderIso_apply] using hp
  · rw [mem_ofPred_eq, ← e.le_iff_le, ← Flat.eRk_orderIso_apply e, ← Flat.eRk_orderIso_apply e]
    simpa using hq

/-- In a matroid of finite rank, the flats of rank `j` containing a flat `F` of rank at most `j`
correspond to the flats of rank `j - r(F)` of the contraction `M ／ F`. -/
theorem ncard_setOf_le_toNat_eRk_eq_contract [M.RankFinite] (F : M.Flat) {j : ℕ}
    (hj : (M.eRk F).toNat ≤ j) :
    {G : M.Flat | F ≤ G ∧ (M.eRk G).toNat = j}.ncard =
      (M ／ (F : Set α)).doublyIndexedWhitneyNumber 0 (j - (M.eRk F).toNat) := by
  -- Read as natural numbers, the ranks of `H` in `M` and of `H \ F` in `M ／ F` differ by `r(F)`.
  have hrk (H : Ici F) : ((M ／ (F : Set α)).eRk (Flat.iciOrderIso F H)).toNat =
      (M.eRk (H : M.Flat)).toNat - (M.eRk F).toNat := by
    rw [← Flat.eRk_iciOrderIso_add_eRk F H, ENat.toNat_add
      (eRk_ne_top_iff.2 (isRkFinite_set _ _)) (eRk_ne_top_iff.2 (isRkFinite_set _ _)),
      Nat.add_sub_cancel]
  rw [doublyIndexedWhitneyNumber_zero_left]
  refine ncard_congr (fun G hG ↦ Flat.iciOrderIso F ⟨G, hG.1⟩) (fun G hG ↦ ?_)
    (fun G G' _ _ h ↦ congrArg Subtype.val ((Flat.iciOrderIso F).injective h)) fun H hH ↦ ?_
  · rw [mem_ofPred_eq, hrk, hG.2]
  · refine ⟨(Flat.iciOrderIso F).symm H, ⟨((Flat.iciOrderIso F).symm H).property, ?_⟩, by simp⟩
    have h := hrk ((Flat.iciOrderIso F).symm H)
    have hH' : ((M ／ (F : Set α)).eRk H).toNat = j - (M.eRk F).toNat := hH
    have hle := M.toNat_eRk_mono ((Flat.iciOrderIso F).symm H).property
    rw [OrderIso.apply_symm_apply, hH'] at h
    omega

/-- In a matroid of finite rank, the flats of rank `i` contained in a flat `G` are the flats of rank
`i` of the restriction `M ↾ G`. -/
theorem ncard_setOf_le_toNat_eRk_eq_restrict [M.RankFinite] (G : M.Flat) (i : ℕ) :
    {F : M.Flat | F ≤ G ∧ (M.eRk F).toNat = i}.ncard =
      (M ↾ (G : Set α)).doublyIndexedWhitneyNumber 0 i := by
  rw [doublyIndexedWhitneyNumber_zero_left]
  refine ncard_congr (fun F hF ↦ Flat.iicOrderIso G ⟨F, hF.1⟩) (fun F hF ↦ ?_)
    (fun F F' _ _ h ↦ congrArg Subtype.val ((Flat.iicOrderIso G).injective h)) fun H hH ↦ ?_
  · rw [mem_ofPred_eq, Flat.coe_iicOrderIso, restrict_eRk_eq M (SetLike.coe_subset_coe.2 hF.1),
      hF.2]
  · refine ⟨(Flat.iicOrderIso G).symm H, ⟨((Flat.iicOrderIso G).symm H).property, ?_⟩, by simp⟩
    have hHG : (H : Set α) ⊆ G := H.coe_subset_ground
    rw [Flat.coe_iicOrderIso_symm, ← restrict_eRk_eq M hHG]
    exact hH

variable (M)

/-- Counting the pairs of flats `F ≤ G` by their smaller flat. -/
private theorem doublyIndexedWhitneyNumber_eq_sum_ncard_le [Fintype M.Flat] (i j : ℕ) :
    M.doublyIndexedWhitneyNumber i j = ∑ F : M.Flat with (M.eRk (F : M.Flat)).toNat = i,
      {G : M.Flat | F ≤ G ∧ (M.eRk G).toNat = j}.ncard := by
  classical
  simp only [doublyIndexedWhitneyNumber_def, ncard_eq_toFinset_card', toFinset_ofPred,
    Finset.card_filter, Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  by_cases hF : (M.eRk F).toNat = i <;> simp [hF]

/-- Counting the pairs of flats `F ≤ G` by their larger flat. -/
private theorem doublyIndexedWhitneyNumber_eq_sum_ncard_ge [Fintype M.Flat] (i j : ℕ) :
    M.doublyIndexedWhitneyNumber i j = ∑ G : M.Flat with (M.eRk (G : M.Flat)).toNat = j,
      {F : M.Flat | F ≤ G ∧ (M.eRk F).toNat = i}.ncard := by
  classical
  simp only [doublyIndexedWhitneyNumber_def, ncard_eq_toFinset_card', toFinset_ofPred,
    Finset.card_filter, Fintype.sum_prod_type_right, Finset.sum_filter]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  by_cases hG : (M.eRk G).toNat = j <;> simp [hG]

/-- For `i ≤ j`, the number `W_{i,j}` is the sum, over the flats `F` of rank `i`, of the number of
flats of rank `j - i` of the contraction `M ／ F`. -/
theorem doublyIndexedWhitneyNumber_eq_sum_contract [Fintype M.Flat] {i j : ℕ} (hij : i ≤ j) :
    M.doublyIndexedWhitneyNumber i j = ∑ F : M.Flat with (M.eRk (F : M.Flat)).toNat = i,
      (M ／ (F : Set α)).doublyIndexedWhitneyNumber 0 (j - i) := by
  rw [doublyIndexedWhitneyNumber_eq_sum_ncard_le]
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  rw [← (Finset.mem_filter.1 hF).2]
  exact ncard_setOf_le_toNat_eRk_eq_contract F ((Finset.mem_filter.1 hF).2.trans_le hij)

/-- The number `W_{i,j}` is the sum, over the flats `G` of rank `j`, of the number of flats of rank
`i` of the restriction `M ↾ G`. -/
theorem doublyIndexedWhitneyNumber_eq_sum_restrict [Fintype M.Flat] (i j : ℕ) :
    M.doublyIndexedWhitneyNumber i j = ∑ G : M.Flat with (M.eRk (G : M.Flat)).toNat = j,
      (M ↾ (G : Set α)).doublyIndexedWhitneyNumber 0 i := by
  rw [doublyIndexedWhitneyNumber_eq_sum_ncard_ge]
  exact Finset.sum_congr rfl fun G _ ↦ ncard_setOf_le_toNat_eRk_eq_restrict G i

end Matroid
