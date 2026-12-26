/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Cooperative.Banzhaf
public import TauCeti.GameTheory.Cooperative.Dividend
public import TauCeti.GameTheory.Cooperative.Shapley.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Properties and dividend formula of the Banzhaf value

This file develops the standard properties of the Banzhaf value `TauCeti.banzhafValue` of a
set function `v : Finset ι → ℝ` on a finite player set, without assuming `v ∅ = 0`:

* Linear-map packaging (`TauCeti.banzhafValueLinearMap`), recovery of additive games, and affine
  covariance (`TauCeti.banzhafValue_fun_mul_add_sum`).
* Anonymity (`TauCeti.banzhafValue_comp_finsetCongr`), strong monotonicity, marginality, constant
  marginal contributions, null players, desirability, equal treatment of symmetric players, and
  duality (`TauCeti.banzhafValue_fun_sub_compl`).
* Evaluation on unanimity games (`TauCeti.banzhafValue_unanimity`) and the Harsanyi dividend
  formula (`TauCeti.banzhafValue_eq_sum_dividend`):
  `banzhafValue v i = ∑ S with i ∈ S, dividend v S / 2 ^ (S.card - 1)`.
* Coincidence with the Shapley value for at most two players
  (`TauCeti.banzhafValue_eq_shapleyValue_of_card_le_two`).
* The swing-coalition count formula for monotone `{0, 1}`-valued set functions
  (`TauCeti.banzhafValue_eq_card_swing_div`).

## References

* P. Dubey and L. S. Shapley, *Mathematical properties of the Banzhaf power index*,
  *Math. Oper. Res.* **4** (1979), 99–131.
-/

public noncomputable section

namespace TauCeti

open Finset Equiv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The linear map sending a worth function to its Banzhaf payoff vector. -/
def banzhafValueLinearMap : (Finset ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun := banzhafValue
  map_add' := banzhafValue_add
  map_smul' := banzhafValue_smul

/-- Evaluating the Banzhaf linear map gives the Banzhaf value. -/
@[simp]
theorem banzhafValueLinearMap_apply (v : Finset ι → ℝ) :
    banzhafValueLinearMap v = banzhafValue v := (rfl)

/-- **Anonymity**: relabelling the players along an equivalence relabels the Banzhaf values. -/
@[simp]
theorem banzhafValue_comp_finsetCongr {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (v : Finset κ → ℝ) (i : ι) :
    banzhafValue (v ∘ e.finsetCongr) i = banzhafValue v (e i) := by
  rw [banzhafValue_eq_sum, banzhafValue_eq_sum, Fintype.card_congr e]
  congr 1
  refine sum_equiv e.finsetCongr (fun S ↦ ?_) fun S _ ↦ ?_
  · simp [subset_erase, finsetCongr_apply]
  · simp [finsetCongr_apply, map_insert]

private theorem notMem_of_mem_powerset_univ_erase_banzhaf {i : ι} {S : Finset ι}
    (hS : S ∈ (univ.erase i).powerset) : i ∉ S :=
  notMem_of_mem_powerset_of_notMem hS (notMem_erase i univ)

/-- **Strong monotonicity**: if every marginal contribution of `i` in `v` is at most that in `w`,
then `banzhafValue v i ≤ banzhafValue w i`. -/
theorem banzhafValue_le_banzhafValue_of_forall_sub_le {v w : Finset ι → ℝ} {i : ι}
    (h : ∀ S, i ∉ S → v (insert i S) - v S ≤ w (insert i S) - w S) :
    banzhafValue v i ≤ banzhafValue w i := by
  rw [banzhafValue_eq_sum, banzhafValue_eq_sum]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun S hS ↦ h S (notMem_of_mem_powerset_univ_erase_banzhaf hS)) (by positivity)

/-- **Marginality**: a player with identical marginal contributions in two set functions has the
same Banzhaf value in both. -/
theorem banzhafValue_eq_banzhafValue_of_forall_sub_eq {v w : Finset ι → ℝ} {i : ι}
    (h : ∀ S, i ∉ S → v (insert i S) - v S = w (insert i S) - w S) :
    banzhafValue v i = banzhafValue w i :=
  le_antisymm (banzhafValue_le_banzhafValue_of_forall_sub_le fun S hS ↦ (h S hS).le)
    (banzhafValue_le_banzhafValue_of_forall_sub_le fun S hS ↦ (h S hS).ge)

private theorem sum_const_powerset_univ_erase (i : ι) (c : ℝ) :
    (∑ _S ∈ (univ.erase i).powerset, c) / (2 : ℝ) ^ (Fintype.card ι - 1) = c := by
  have hcard : (univ.erase i).powerset.card = 2 ^ (Fintype.card ι - 1) := by
    rw [card_powerset, card_erase_of_mem (mem_univ i), card_univ]
  rw [sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_div_cancel_left₀ c (by positivity)

/-- A lower bound on every marginal contribution of `i` bounds its Banzhaf value below. -/
theorem le_banzhafValue_of_forall_le {v : Finset ι → ℝ} {i : ι} {c : ℝ}
    (h : ∀ S, i ∉ S → c ≤ v (insert i S) - v S) : c ≤ banzhafValue v i := by
  rw [banzhafValue_eq_sum, ← sum_const_powerset_univ_erase i c]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun S hS ↦ h S (notMem_of_mem_powerset_univ_erase_banzhaf hS)) (by positivity)

/-- An upper bound on every marginal contribution of `i` bounds its Banzhaf value above. -/
theorem banzhafValue_le_of_forall_le {v : Finset ι → ℝ} {i : ι} {c : ℝ}
    (h : ∀ S, i ∉ S → v (insert i S) - v S ≤ c) : banzhafValue v i ≤ c := by
  rw [banzhafValue_eq_sum, ← sum_const_powerset_univ_erase i c]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun S hS ↦ h S (notMem_of_mem_powerset_univ_erase_banzhaf hS)) (by positivity)

/-- A player with constant marginal contribution `c` has Banzhaf value `c`. -/
theorem banzhafValue_eq_of_forall_sub_eq {v : Finset ι → ℝ} {i : ι} {c : ℝ}
    (h : ∀ S, i ∉ S → v (insert i S) - v S = c) : banzhafValue v i = c :=
  le_antisymm (banzhafValue_le_of_forall_le fun S hS ↦ (h S hS).le)
    (le_banzhafValue_of_forall_le fun S hS ↦ (h S hS).ge)

/-- **Null players**: a player that adds nothing to any coalition has Banzhaf value zero. -/
theorem banzhafValue_eq_zero_of_forall_insert_eq {v : Finset ι → ℝ} {i : ι}
    (h : ∀ S, i ∉ S → v (insert i S) = v S) : banzhafValue v i = 0 :=
  banzhafValue_eq_of_forall_sub_eq fun S hS ↦ sub_eq_zero.mpr (h S hS)

/-- The Banzhaf value of an additive worth function is its vector of singleton payoffs. -/
@[simp]
theorem banzhafValue_fun_sum_eq_self (a : ι → ℝ) :
    banzhafValue (fun S ↦ ∑ j ∈ S, a j) = a := by
  ext i
  exact banzhafValue_eq_of_forall_sub_eq fun S hS ↦ by simp [sum_insert hS]

/-- **Covariance**: scaling by `c` and adding an additive worth function scales the Banzhaf value
by `c` and adds the player weights. -/
theorem banzhafValue_fun_mul_add_sum (c : ℝ) (v : Finset ι → ℝ) (a : ι → ℝ) :
    banzhafValue (fun S ↦ c * v S + ∑ j ∈ S, a j) = c • banzhafValue v + a := by
  have hv : (fun S ↦ c * v S + ∑ j ∈ S, a j) = c • v + fun S ↦ ∑ j ∈ S, a j := by
    ext S
    simp
  rw [hv, banzhafValue_add, banzhafValue_smul, banzhafValue_fun_sum_eq_self]

/-- **Desirability**: if adding `i` to every coalition containing neither `i` nor `j` yields at
most what adding `j` yields, then `banzhafValue v i ≤ banzhafValue v j`. -/
theorem banzhafValue_le_banzhafValue_of_forall_insert_le {v : Finset ι → ℝ} {i j : ι}
    (h : ∀ S, i ∉ S → j ∉ S → v (insert i S) ≤ v (insert j S)) :
    banzhafValue v i ≤ banzhafValue v j := by
  have map_swap_of_notMem (T : Finset ι) (hi : i ∉ T) (hj : j ∉ T) :
      T.map (swap i j).toEmbedding = T := by
    ext x
    simp only [mem_map_equiv, symm_swap, swap_apply_def]
    grind
  rw [← swap_apply_left i j, ← banzhafValue_comp_finsetCongr]
  refine banzhafValue_le_banzhafValue_of_forall_sub_le fun S hi ↦ ?_
  simp only [Function.comp_apply, finsetCongr_apply, map_insert, toEmbedding_apply,
    swap_apply_left]
  by_cases hj : j ∈ S
  · obtain ⟨T, rfl, hjT⟩ : ∃ T, S = insert j T ∧ j ∉ T :=
      ⟨S.erase j, (insert_erase hj).symm, notMem_erase j S⟩
    have hiT : i ∉ T := fun h' ↦ hi (mem_insert_of_mem h')
    simp only [map_insert, toEmbedding_apply, swap_apply_right, map_swap_of_notMem T hiT hjT,
      insert_comm j i]
    linarith [h T hiT hjT]
  · rw [map_swap_of_notMem S hi hj]
    linarith [h S hi hj]

/-- **Symmetric players**: players with equal marginal contributions to all coalitions containing
neither have equal Banzhaf values. -/
theorem banzhafValue_eq_banzhafValue_of_forall_insert_eq {v : Finset ι → ℝ} {i j : ι}
    (h : ∀ S, i ∉ S → j ∉ S → v (insert i S) = v (insert j S)) :
    banzhafValue v i = banzhafValue v j :=
  le_antisymm (banzhafValue_le_banzhafValue_of_forall_insert_le fun S hi hj ↦ (h S hi hj).le)
    (banzhafValue_le_banzhafValue_of_forall_insert_le fun S hj hi ↦ (h S hi hj).ge)

/-- **Duality**: the dual set function `S ↦ v univ - v Sᶜ` has the same Banzhaf value as `v`. -/
@[simp]
theorem banzhafValue_fun_sub_compl (v : Finset ι → ℝ) :
    banzhafValue (fun S ↦ v univ - v Sᶜ) = banzhafValue v := by
  ext i
  rw [banzhafValue_eq_sum, banzhafValue_eq_sum]
  congr 1
  have hmem (S : Finset ι) : (insert i S)ᶜ ∈ (univ.erase i).powerset := by simp [subset_erase]
  have hinv (S : Finset ι) (hS : S ∈ (univ.erase i).powerset) :
      (insert i (insert i S)ᶜ)ᶜ = S := by
    rw [insert_compl_insert (notMem_of_mem_powerset_univ_erase_banzhaf hS), compl_compl]
  refine sum_nbij' (fun S ↦ (insert i S)ᶜ) (fun S ↦ (insert i S)ᶜ) (fun S _ ↦ hmem S)
    (fun S _ ↦ hmem S) hinv hinv fun S hS ↦ ?_
  rw [insert_compl_insert (notMem_of_mem_powerset_univ_erase_banzhaf hS)]
  ring

private theorem card_filter_subset_powerset_erase {S : Finset ι} {i : ι} (hi : i ∈ S) :
    ((univ.erase i).powerset.filter fun T ↦ S.erase i ⊆ T).card =
      2 ^ (Fintype.card ι - S.card) := by
  have hbij : ((univ.erase i).powerset.filter fun T ↦ S.erase i ⊆ T).card =
      (univ \ S).powerset.card := by
    refine card_nbij' (fun T ↦ T \ S.erase i) (fun U ↦ U ∪ S.erase i) ?_ ?_ ?_ ?_
    · intro T hT
      simp only [mem_coe, mem_filter, mem_powerset, subset_erase] at hT
      simp only [mem_coe, mem_powerset]
      intro x hx
      rw [mem_sdiff] at hx ⊢
      exact ⟨mem_univ x, fun hxS ↦ by
        by_cases hxi : x = i
        · exact hT.1.2 (hxi ▸ hx.1)
        · exact hx.2 (mem_erase.mpr ⟨hxi, hxS⟩)⟩
    · intro U hU
      simp only [mem_coe, mem_powerset] at hU
      simp only [mem_coe, mem_filter, mem_powerset, subset_erase]
      refine ⟨⟨subset_univ _, fun hmem ↦ ?_⟩, subset_union_right⟩
      rcases mem_union.mp hmem with h | h
      · exact (mem_sdiff.mp (hU h)).2 hi
      · exact notMem_erase i S h
    · intro T hT
      simp only [mem_coe, mem_filter] at hT
      exact sdiff_union_of_subset hT.2
    · intro U hU
      simp only [mem_coe, mem_powerset] at hU
      ext x
      simp only [mem_sdiff, mem_union, mem_erase]
      refine ⟨fun ⟨hx, hnot⟩ ↦ hx.resolve_right hnot, fun hx ↦ ⟨Or.inl hx, fun h ↦ ?_⟩⟩
      exact (mem_sdiff.mp (hU hx)).2 h.2
  rw [hbij, card_powerset, card_sdiff_of_subset (subset_univ S), card_univ]

/-- The Banzhaf value of the unanimity game `unanimity S` is `1 / 2 ^ (|S| - 1)` for each
member of `S` and `0` for players outside `S` (including `S = ∅`). -/
@[simp]
theorem banzhafValue_unanimity (S : Finset ι) (i : ι) :
    banzhafValue (unanimity S) i = if i ∈ S then ((2 : ℝ) ^ (S.card - 1))⁻¹ else 0 := by
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    rw [banzhafValue_eq_sum]
    have hterm : ∀ T ∈ (univ.erase i).powerset,
        unanimity S (insert i T) - unanimity S T = if S.erase i ⊆ T then 1 else 0 := by
      intro T hT
      have hiT := notMem_of_mem_powerset_univ_erase_banzhaf hT
      have hnot : ¬ S ⊆ T := fun h ↦ hiT (h hi)
      have hiff : S ⊆ insert i T ↔ S.erase i ⊆ T :=
        ⟨fun h x hx ↦ (mem_insert.mp (h (mem_of_mem_erase hx))).resolve_left (ne_of_mem_erase hx),
          fun h x hx ↦ by
            by_cases hxi : x = i
            · simp [hxi]
            · exact mem_insert_of_mem (h (mem_erase.mpr ⟨hxi, hx⟩))⟩
      rw [unanimity_of_not_subset hnot, sub_zero, unanimity_apply]
      by_cases hsub : S.erase i ⊆ T <;> simp [hiff, hsub]
    rw [sum_congr rfl hterm, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
      card_filter_subset_powerset_erase hi, Nat.cast_pow, Nat.cast_ofNat]
    have hpos : 1 ≤ S.card := Finset.Nonempty.card_pos ⟨i, hi⟩
    have hle : S.card ≤ Fintype.card ι := card_le_univ S
    have hpow : (2 : ℝ) ^ (Fintype.card ι - 1) =
        (2 : ℝ) ^ (Fintype.card ι - S.card) * (2 : ℝ) ^ (S.card - 1) := by
      rw [← pow_add, show Fintype.card ι - S.card + (S.card - 1) = Fintype.card ι - 1 by omega]
    rw [hpow, div_mul_eq_div_div, div_self (by positivity), one_div]
  · simp only [hi, ↓reduceIte]
    refine banzhafValue_eq_zero_of_forall_insert_eq fun T _ ↦ ?_
    have h : S ⊆ insert i T ↔ S ⊆ T :=
      ⟨fun hS x hx ↦ (mem_insert.mp (hS hx)).resolve_left (fun hxi ↦ hi (hxi ▸ hx)),
        fun hS ↦ hS.trans (subset_insert i T)⟩
    by_cases hST : S ⊆ T <;> simp [h, hST]

/-- **The dividend formula for the Banzhaf value.** No normalization `v ∅ = 0` is required. -/
theorem banzhafValue_eq_sum_dividend (v : Finset ι → ℝ) (i : ι) :
    banzhafValue v i = ∑ S with i ∈ S, dividend v S / 2 ^ (S.card - 1) := by
  have hv : v = ∑ S, dividend v S • unanimity S :=
    (eq_sum_smul_unanimity_iff v (dividend v)).mpr rfl
  calc
    banzhafValue v i = banzhafValueLinearMap (∑ S, dividend v S • unanimity S) i := by
      rw [← hv, banzhafValueLinearMap_apply]
    _ = ∑ S, dividend v S * banzhafValue (unanimity S) i := by
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        banzhafValueLinearMap_apply]
    _ = ∑ S, if i ∈ S then dividend v S / 2 ^ (S.card - 1) else 0 :=
      sum_congr rfl fun S _ ↦ by
        rw [banzhafValue_unanimity]
        split_ifs <;> simp [div_eq_mul_inv]
    _ = ∑ S with i ∈ S, dividend v S / 2 ^ (S.card - 1) := (sum_filter _ _).symm

/-- For at most two players, the Banzhaf value coincides with the Shapley value. -/
theorem banzhafValue_eq_shapleyValue_of_card_le_two (hcard : Fintype.card ι ≤ 2)
    (v : Finset ι → ℝ) : banzhafValue v = shapleyValue v := by
  ext i
  rw [banzhafValue_eq_sum, shapleyValue_def, div_eq_inv_mul, mul_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  congr 1
  have hn1 : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hS_le : S.card ≤ Fintype.card ι - 1 := by
    simpa [card_erase_of_mem] using card_le_card (mem_powerset.mp hS)
  have hcase : Fintype.card ι = 1 ∨ Fintype.card ι = 2 := by omega
  rcases hcase with h1 | h2
  · have hS0 : S.card = 0 := by omega
    norm_num [h1, hS0, Nat.shapleyWeight_def]
  · have hS01 : S.card = 0 ∨ S.card = 1 := by omega
    rcases hS01 with hS | hS <;> norm_num [h2, hS, Nat.shapleyWeight_def, Nat.factorial]

/-- For a monotone `{0, 1}`-valued set function, `banzhafValue v i` is the fraction of coalitions
of the other players for which player `i` is a swing (`v S = 0` and `v (insert i S) = 1`). -/
theorem banzhafValue_eq_card_swing_div {v : Finset ι → ℝ} (hmono : Monotone v)
    (h01 : ∀ S, v S = 0 ∨ v S = 1) (i : ι) :
    banzhafValue v i =
      (((univ.erase i).powerset.filter fun S ↦ v S = 0 ∧ v (insert i S) = 1).card : ℝ) /
        2 ^ (Fintype.card ι - 1) := by
  rw [banzhafValue_eq_sum]
  congr 1
  have hterm : ∀ S ∈ (univ.erase i).powerset,
      v (insert i S) - v S = if v S = 0 ∧ v (insert i S) = 1 then 1 else 0 := by
    intro S _
    have hle : v S ≤ v (insert i S) := hmono (subset_insert i S)
    rcases h01 S with hS | hS <;> rcases h01 (insert i S) with hI | hI <;> simp [hS, hI]
    linarith
  rw [sum_congr rfl hterm, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

/-! ### Examples and sharpness checks -/

-- On the three-player majority game, each player has Banzhaf value `1/2` (total `3/2 ≠ 1`),
-- whereas `unanimity univ` on `Fin 3` has Banzhaf value `1/4 ≠ 1/3 = shapleyValue`.
example :
    banzhafValue (fun S : Finset (Fin 3) ↦ if 2 ≤ S.card then (1 : ℝ) else 0) 0 = 1 / 2 ∧
      banzhafValue (unanimity (univ : Finset (Fin 3))) 0 = 1 / 4 := by
  have hp : (univ.erase (0 : Fin 3)).powerset = {∅, {1}, {2}, {1, 2}} := by decide
  constructor
  · rw [banzhafValue_eq_sum, hp]
    simp (disch := decide) only [sum_insert, sum_singleton]
    norm_num
  · norm_num [banzhafValue_unanimity]

-- Monotonicity is necessary in `banzhafValue_eq_card_swing_div`: on `Fin 2`, the `{0, 1}`-valued
-- set function equal to `1` on singletons and `0` on `∅` and `univ` has `banzhafValue v 0 = 0`,
-- while player `0` swings on `∅` (giving fraction `1/2`).
example :
    let v : Finset (Fin 2) → ℝ := fun S ↦ if S.card = 1 then 1 else 0
    (∀ S, v S = 0 ∨ v S = 1) ∧ banzhafValue v 0 = 0 ∧
      (((univ.erase (0 : Fin 2)).powerset.filter fun S ↦
          v S = 0 ∧ v (insert 0 S) = 1).card : ℝ) / 2 ^ (Fintype.card (Fin 2) - 1) = 1 / 2 := by
  intro v
  have hp : (univ.erase (0 : Fin 2)).powerset = {∅, {1}} := by decide
  refine ⟨fun S ↦ by simp only [v]; split_ifs <;> simp, ?_, ?_⟩
  · rw [banzhafValue_eq_sum, hp]
    simp (disch := decide) only [sum_insert, sum_singleton]
    norm_num [v]
  · have hfilt : ((univ.erase (0 : Fin 2)).powerset.filter fun S ↦
        v S = 0 ∧ v (insert 0 S) = 1) = {∅} := by
      rw [hp]
      ext S
      simp only [mem_filter, mem_insert, mem_singleton, v]
      constructor
      · rintro ⟨rfl | rfl, h1, _⟩
        · rfl
        · norm_num at h1
      · rintro rfl
        refine ⟨Or.inl rfl, by norm_num, by norm_num⟩
    rw [hfilt]
    norm_num

end TauCeti
