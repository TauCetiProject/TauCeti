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

variable {M}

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
    have hle := ENat.toNat_le_toNat (M.eRk_mono ((Flat.iciOrderIso F).symm H).property)
      (eRk_ne_top_iff.2 (M.isRkFinite_set _))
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
