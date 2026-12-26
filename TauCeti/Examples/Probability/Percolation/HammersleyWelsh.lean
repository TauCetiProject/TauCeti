/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.HammersleyWelsh
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Probability.ProductMeasure

/-!
# Worked examples: sharpness of the Hammersley–Welsh inequality

Four examples verify the necessity of each hypothesis in
`TauCeti.FirstPassage.timeConstant_lt_lintegral` and evaluate the quantitative detour bound on a
concrete distribution:

* The uniform law on `{1, 2}` has mean `3 / 2`, fails the strict inequality in dimension `d = 1`
  (showing necessity of `2 ≤ d`), and satisfies `timeConstant (d := 2) ν + 1 / 768 ≤ 3 / 2`.
* The point mass `Measure.dirac 1` has finite mean and `timeConstant (d := 2) ν = 1 = E τ`,
  showing necessity of the non-Dirac hypothesis.
* The zero measure satisfies `timeConstant (d := 2) 0 = 0 = E τ`, showing necessity of
  `[IsProbabilityMeasure ν]`.
* A heavy-tailed non-Dirac edge-weight law on `ℝ≥0` has `timeConstant (d := 2) ν = ∞ = E τ`
  (`TauCeti.Examples.Percolation.exists_nonDirac_timeConstant_eq_top`), showing that the
  finite-mean hypothesis cannot simply be dropped.
-/

open MeasureTheory TauCeti.FirstPassage
open scoped NNReal ENNReal

namespace TauCeti.Examples.Percolation

private noncomputable def uniformOneTwo : Measure ℝ≥0 :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2

private theorem isProbabilityMeasure_uniformOneTwo : IsProbabilityMeasure uniformOneTwo := ⟨by
  simp only [uniformOneTwo, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.inv_two_add_inv_two⟩

private theorem lintegral_uniformOneTwo :
    (∫⁻ t, (t : ℝ≥0∞) ∂uniformOneTwo) = 3 / 2 := by
  rw [uniformOneTwo, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ measurable_coe_nnreal_ennreal,
    lintegral_dirac' _ measurable_coe_nnreal_ennreal]
  simp only [ENNReal.coe_one, ENNReal.coe_ofNat, smul_eq_mul, mul_one,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  rw [show (1 : ℝ≥0∞) = 2 / 2 by rw [ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top],
    ← one_div, ← ENNReal.add_div]
  norm_num

private theorem uniformOneTwo_ne_dirac (c : ℝ≥0) : uniformOneTwo ≠ Measure.dirac c := by
  intro hc
  have h1 := congrArg (fun μ : Measure ℝ≥0 ↦ μ {1}) hc
  simp only [uniformOneTwo, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one] at h1
  have h12 : (2 : ℝ≥0) ∉ ({1} : Set ℝ≥0) := by simp
  rw [Set.indicator_of_notMem h12, mul_zero, add_zero] at h1
  by_cases hc1 : c = 1
  · subst hc1
    simp only [Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply] at h1
    rw [ENNReal.inv_eq_one] at h1
    norm_num at h1
  · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hc1)] at h1
    exact ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top h1

/-- Uniform law on `{1, 2}` has mean `3 / 2`, is a non-Dirac probability measure, fails the strict
inequality in dimension `d = 1` (showing necessity of `2 ≤ d`), and satisfies the explicit bound
`timeConstant ν + 1 / 768 ≤ 3 / 2` in dimension `d = 2`. -/
example :
    IsProbabilityMeasure uniformOneTwo ∧ (∫⁻ t, (t : ℝ≥0∞) ∂uniformOneTwo) = 3 / 2 ∧
      (∀ c : ℝ≥0, uniformOneTwo ≠ Measure.dirac c) ∧
      ¬ timeConstant (d := 1) uniformOneTwo < ∫⁻ t, (t : ℝ≥0∞) ∂uniformOneTwo ∧
      timeConstant (d := 2) uniformOneTwo + 1 / 768 ≤ 3 / 2 := by
  have hprob := isProbabilityMeasure_uniformOneTwo
  refine ⟨hprob, lintegral_uniformOneTwo, uniformOneTwo_ne_dirac, ?_, ?_⟩
  · rw [timeConstant_fin_one uniformOneTwo]
    exact lt_irrefl _
  · have hbound := timeConstantAt_single_add_le (ι := Fin 2) uniformOneTwo (i := 0) (j := 1)
      (by decide) 3 1 2
    rw [lintegral_uniformOneTwo] at hbound
    have h12 : ¬ (2 : ℝ≥0) ≤ 1 := by norm_num
    have hIci : uniformOneTwo (Set.Ici (2 : ℝ≥0)) = 2⁻¹ := by
      simp [uniformOneTwo, Measure.dirac_apply' _ measurableSet_Ici, h12]
    have hIic : uniformOneTwo (Set.Iic (1 : ℝ≥0)) = 2⁻¹ := by
      simp [uniformOneTwo, Measure.dirac_apply' _ measurableSet_Iic, h12]
    have hδ : ((3 : ℕ) * (2 : ℝ≥0) - ((3 : ℕ) + 2) * (1 : ℝ≥0)) = 1 :=
      tsub_eq_of_eq_add (by norm_num)
    rw [hIci, hIic, hδ] at hbound
    have hcalc : ((1 : ℝ≥0) : ℝ≥0∞) * ((2⁻¹ : ℝ≥0∞) ^ 3 * (2⁻¹ : ℝ≥0∞) ^ (3 + 2)) / (3 : ℕ) =
        1 / 768 := by
      rw [ENNReal.coe_one, one_mul, ← pow_add, show 3 + (3 + 2) = 8 by norm_num, ← ENNReal.inv_pow,
        show (2 : ℝ≥0∞) ^ 8 = 256 by norm_num, Nat.cast_ofNat, ENNReal.div_eq_inv_mul,
        ENNReal.div_eq_inv_mul, mul_one,
        ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    simpa only [timeConstant_def, hcalc] using hbound

/-- Point mass at `1` shows necessity of the non-Dirac hypothesis `∀ c, ν ≠ Measure.dirac c`. -/
example :
    let ν : Measure ℝ≥0 := Measure.dirac 1
    IsProbabilityMeasure ν ∧ (∫⁻ t, (t : ℝ≥0∞) ∂ν) < ∞ ∧
      ¬ timeConstant (d := 2) ν < ∫⁻ t, (t : ℝ≥0∞) ∂ν := by
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [lintegral_dirac' _ measurable_coe_nnreal_ennreal]
    simp
  · rw [timeConstant_dirac, lintegral_dirac' _ measurable_coe_nnreal_ennreal]
    exact lt_irrefl _

/-- The zero measure shows necessity of `[IsProbabilityMeasure ν]`. -/
example :
    let ν : Measure ℝ≥0 := 0
    (∫⁻ t, (t : ℝ≥0∞) ∂ν) < ∞ ∧ (∀ c : ℝ≥0, ν ≠ Measure.dirac c) ∧
      ¬ timeConstant (d := 2) ν < ∫⁻ t, (t : ℝ≥0∞) ∂ν := by
  refine ⟨by simp, fun c hc ↦ ?_, ?_⟩
  · have h := congrArg (fun μ : Measure ℝ≥0 ↦ μ Set.univ) hc
    simp at h
  · simp

private theorem origin_edges_le_passageTime {n : ℕ} (hn : 0 < n) (c : ℝ≥0)
    (τ : Fin 2 × (Fin 2 → ℤ) → ℝ≥0)
    (hτ : ∀ e ∈ ({(0, 0), (0, -Pi.single 0 1), (1, 0), (1, -Pi.single 1 1)} :
        Finset (Fin 2 × (Fin 2 → ℤ))), c ≤ τ e) :
    c ≤ passageTime τ 0 (n • Pi.single (0 : Fin 2) 1) := by
  refine le_passageTime τ (exists_pathEnd_eq 0 _) fun p hp ↦ ?_
  cases p with
  | nil =>
    exfalso
    have h0 := congrFun hp 0
    simp [Pi.single_eq_same] at h0
    omega
  | cons s q =>
    rcases s with ⟨r, b⟩
    rw [pathWeight_cons]
    refine le_trans ?_ le_self_add
    refine hτ _ ?_
    fin_cases r <;> cases b <;> simp

private theorem pow_four_le_meanPassageTime (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    {n : ℕ} (hn : 0 < n) (c : ℝ≥0) :
    (c : ℝ≥0∞) * ν (Set.Ici c) ^ 4 ≤ meanPassageTime ν (n • Pi.single (0 : Fin 2) 1) := by
  let F : Finset (Fin 2 × (Fin 2 → ℤ)) :=
    {(0, 0), (0, -Pi.single 0 1), (1, 0), (1, -Pi.single 1 1)}
  let A : Set (Fin 2 × (Fin 2 → ℤ) → ℝ≥0) := (F : Set _).pi fun _ ↦ Set.Ici c
  have hA : MeasurableSet A := MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦
    measurableSet_Ici
  have hcard : F.card ≤ 4 := by
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  have hprob : ν (Set.Ici c) ^ 4 ≤ Measure.infinitePi (fun _ : Fin 2 × (Fin 2 → ℤ) ↦ ν) A := by
    rw [TauCeti.infinitePi_pi', Finset.prod_const]
    exact pow_le_pow_of_le_one zero_le (prob_le_one (μ := ν)) hcard
  calc (c : ℝ≥0∞) * ν (Set.Ici c) ^ 4
        ≤ (c : ℝ≥0∞) * Measure.infinitePi (fun _ : Fin 2 × (Fin 2 → ℤ) ↦ ν) A :=
          mul_le_mul_right hprob _
    _ = ∫⁻ τ, A.indicator (fun _ ↦ (c : ℝ≥0∞)) τ
          ∂(Measure.infinitePi fun _ : Fin 2 × (Fin 2 → ℤ) ↦ ν) := by
          rw [lintegral_indicator hA, setLIntegral_const]
    _ ≤ meanPassageTime ν (n • Pi.single (0 : Fin 2) 1) := by
          rw [meanPassageTime_def]
          refine lintegral_mono fun τ ↦ ?_
          by_cases hτ : τ ∈ A
          · rw [Set.indicator_of_mem hτ]
            exact ENNReal.coe_le_coe.mpr (origin_edges_le_passageTime hn c τ fun e he ↦
              hτ e (Finset.mem_coe.mpr he))
          · rw [Set.indicator_of_notMem hτ]
            exact zero_le

private noncomputable def heavyTailLaw : Measure ℝ≥0 :=
  Measure.sum fun k : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (k + 1) • Measure.dirac (32 ^ k : ℝ≥0)

private theorem isProbabilityMeasure_heavyTailLaw : IsProbabilityMeasure heavyTailLaw := ⟨by
  rw [heavyTailLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one,
    ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩

private theorem heavyTailLaw_ge_term (k : ℕ) {s : Set ℝ≥0} (hs : MeasurableSet s)
    (hk : (32 ^ k : ℝ≥0) ∈ s) : (2⁻¹ : ℝ≥0∞) ^ (k + 1) ≤ heavyTailLaw s := by
  rw [heavyTailLaw, Measure.sum_apply _ hs]
  refine (le_of_eq ?_).trans (le_tsum _ k)
  simp [Measure.dirac_apply' _ hs, hk]

private theorem heavyTailLaw_ne_dirac (c : ℝ≥0) : heavyTailLaw ≠ Measure.dirac c := by
  intro hc
  have h1 : 0 < Measure.dirac c {(1 : ℝ≥0)} := by
    rw [← hc]
    exact (ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) 1).trans_le
      (heavyTailLaw_ge_term 0 (measurableSet_singleton 1) (by simp))
  have h32 : 0 < Measure.dirac c {(32 : ℝ≥0)} := by
    rw [← hc]
    exact (ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) 2).trans_le
      (heavyTailLaw_ge_term 1 (measurableSet_singleton 32) (by simp))
  rw [Measure.dirac_apply' _ (measurableSet_singleton _)] at h1 h32
  have hc1 : c = 1 := by
    by_contra h
    simp [h] at h1
  have hc32 : c = 32 := by
    by_contra h
    simp [h] at h32
  norm_num [hc1] at hc32

private theorem meanPassageTime_heavyTailLaw_eq_top {n : ℕ} (hn : 0 < n) :
    meanPassageTime heavyTailLaw (n • Pi.single (0 : Fin 2) 1) = ∞ := by
  have := isProbabilityMeasure_heavyTailLaw
  refine eq_top_iff.mpr (le_of_forall_lt fun r hr ↦ ?_)
  obtain ⟨m, hm'⟩ := ENNReal.exists_nat_gt hr.ne
  refine hm'.trans_le ?_
  have hk := pow_four_le_meanPassageTime heavyTailLaw hn (32 ^ (m + 4))
  have htail : (2⁻¹ : ℝ≥0∞) ^ (m + 5) ≤ heavyTailLaw (Set.Ici (32 ^ (m + 4) : ℝ≥0)) :=
    heavyTailLaw_ge_term (m + 4) measurableSet_Ici le_rfl
  have hpow : (2 : ℝ≥0∞) ^ m = ((32 ^ (m + 4) : ℝ≥0) : ℝ≥0∞) * ((2⁻¹ : ℝ≥0∞) ^ (m + 5)) ^ 4 := by
    rw [ENNReal.coe_pow, ENNReal.coe_ofNat, ← pow_mul,
      show (32 : ℝ≥0∞) = 2 * 2 ^ 4 by norm_num, mul_pow, ← pow_mul,
      show (m + 5) * 4 = 4 * (m + 4) + 4 by omega, pow_add, pow_add]
    calc (2 : ℝ≥0∞) ^ m
          = 2 ^ m * ((2 ^ 4 * (2⁻¹ : ℝ≥0∞) ^ 4) *
              (2 ^ (4 * (m + 4)) * (2⁻¹ : ℝ≥0∞) ^ (4 * (m + 4)))) := by
              simp only [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
                one_pow, mul_one]
      _ = 2 ^ m * 2 ^ 4 * 2 ^ (4 * (m + 4)) *
            ((2⁻¹ : ℝ≥0∞) ^ (4 * (m + 4)) * (2⁻¹ : ℝ≥0∞) ^ 4) := by ring
  have hm_le : (m : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ m := by
    exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  exact hm_le.trans (hpow.le.trans ((mul_le_mul_right (pow_le_pow_left htail 4) _).trans hk))

/-- A heavy-tailed non-Dirac edge-weight law on `ℝ≥0` whose time constant on `ℤ²` is `∞`; it shows
that the finite-mean hypothesis cannot simply be dropped. -/
public theorem exists_nonDirac_timeConstant_eq_top :
    ∃ ν : Measure ℝ≥0, IsProbabilityMeasure ν ∧ (∀ c : ℝ≥0, ν ≠ Measure.dirac c) ∧
      timeConstant (d := 2) ν = ∞ ∧
      ¬ timeConstant (d := 2) ν < ∫⁻ t, (t : ℝ≥0∞) ∂ν := by
  have htc : timeConstant (d := 2) heavyTailLaw = ∞ := by
    rw [timeConstant_def, timeConstantAt_def]
    refine eq_top_iff.mpr (le_iInf₂ fun n hn ↦ ?_)
    rw [meanPassageTime_heavyTailLaw_eq_top hn,
      ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n)]
  exact ⟨heavyTailLaw, isProbabilityMeasure_heavyTailLaw, heavyTailLaw_ne_dirac, htc, by
    rw [htc]
    exact not_top_lt⟩

end TauCeti.Examples.Percolation
