/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.TentSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.MaximalFunction.Doubling.Basic

/-!
# Tent space `T¹₂`–`T^∞₂` duality

This file proves the Coifman–Meyer–Stein `T¹₂`–`T^∞₂` pairing inequality on a space of
homogeneous type `(X, d, μ)` equipped with a locally finite, open-positive doubling measure `μ`
with doubling constant `D` (`TauCeti.IsDoubling μ D`):

* `TauCeti.Carleson.lintegral_enorm_mul_le_lintegral_lusinAreaFunctional_mul_carlesonNorm`:
  `∫⁻ p, ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ ≤ 16 D³ (∫ A(F) dμ) * ‖μ_G‖_C^(1/2)`.
* `TauCeti.Carleson.MemTentOne.lintegral_enorm_mul_lt_top`: bundled corollary showing that the
  pairing of any `F ∈ T¹₂` and `G ∈ T^∞₂` is finite.

## References

* R. R. Coifman, Y. Meyer, E. M. Stein, *Some new function spaces and their applications to
  harmonic analysis*, J. Funct. Anal. 62 (1985), 304–335.
-/

public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace TauCeti.Carleson

section Duality

variable {X E₁ E₂ : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [ENorm E₁] [ENorm E₂] {μ : Measure X} {D : ℝ≥0}

private theorem two_zpow_eq_ofReal (k : ℤ) :
    (2 : ℝ≥0∞) ^ k = ENNReal.ofReal ((2 : ℝ) ^ k) := by
  cases k with
  | ofNat n =>
    simp [ENNReal.ofReal_pow]
  | negSucc n =>
    simp [zpow_negSucc, ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < 2 ^ (n + 1)),
      ENNReal.ofReal_pow]

private theorem exists_zpow_two_lt_le {x : ℝ} (hx : 0 < x) :
    ∃ m : ℤ, (2 : ℝ) ^ m < x ∧ x ≤ (2 : ℝ) ^ (m + 1) := by
  refine ⟨Int.ceil (Real.logb 2 x) - 1, ?_, ?_⟩
  · have hlt : ((Int.ceil (Real.logb 2 x) - 1 : ℤ) : ℝ) < Real.logb 2 x := by
      push_cast; linarith [Int.ceil_lt_add_one (Real.logb 2 x)]
    calc (2 : ℝ) ^ (Int.ceil (Real.logb 2 x) - 1 : ℤ)
        = (2 : ℝ) ^ ((Int.ceil (Real.logb 2 x) - 1 : ℤ) : ℝ) := (Real.rpow_intCast 2 _).symm
      _ < (2 : ℝ) ^ (Real.logb 2 x) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt
      _ = x := Real.rpow_logb zero_lt_two (by norm_num) hx
  · have hle : Real.logb 2 x ≤ ((Int.ceil (Real.logb 2 x) - 1 + 1 : ℤ) : ℝ) := by
      push_cast; linarith [Int.le_ceil (Real.logb 2 x)]
    calc x = (2 : ℝ) ^ (Real.logb 2 x) := (Real.rpow_logb zero_lt_two (by norm_num) hx).symm
      _ ≤ (2 : ℝ) ^ ((Int.ceil (Real.logb 2 x) - 1 + 1 : ℤ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hle
      _ = (2 : ℝ) ^ (Int.ceil (Real.logb 2 x) - 1 + 1 : ℤ) := Real.rpow_intCast 2 _

private theorem tsum_zpow_two_sub_nat (m : ℤ) :
    ∑' n : ℕ, (2 : ℝ≥0∞) ^ (m - (n : ℤ)) = (2 : ℝ≥0∞) ^ (m + 1) := by
  have hfac : ∀ n : ℕ, (2 : ℝ≥0∞) ^ (m - (n : ℤ)) =
      (2 : ℝ≥0∞) ^ m * ((2 : ℝ≥0∞)⁻¹) ^ n := fun n => by
    rw [two_zpow_eq_ofReal, two_zpow_eq_ofReal, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),
      div_eq_mul_inv, zpow_natCast, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.inv_pow]
  simp_rw [hfac, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ :=
    ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.2 (by norm_num))
      ENNReal.inv_two_add_inv_two.symm
  rw [hsub, inv_inv, two_zpow_eq_ofReal, two_zpow_eq_ofReal,
    zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_ofNat]

private theorem tsum_zpow_two_mul_indicator_le (a : ℝ≥0∞) :
    ∑' k : ℤ, (2 : ℝ≥0∞) ^ k * (if (2 : ℝ≥0∞) ^ k < a then 1 else 0) ≤ 2 * a := by
  rcases eq_or_ne a 0 with rfl | ha0; · simp
  rcases eq_or_ne a ∞ with rfl | hatop; · simp
  obtain ⟨m, hm1, hm2⟩ := exists_zpow_two_lt_le (ENNReal.toReal_pos ha0 hatop)
  have hle_sum : ∑' k : ℤ, (2 : ℝ≥0∞) ^ k * (if (2 : ℝ≥0∞) ^ k < a then 1 else 0) ≤
      ∑' n : ℕ, (2 : ℝ≥0∞) ^ (m - (n : ℤ)) := by
    have hsplit : ∑' k : ℤ, (2 : ℝ≥0∞) ^ k * (if (2 : ℝ≥0∞) ^ k < a then 1 else 0) ≤
        ∑' k : ℤ, if k ≤ m then (2 : ℝ≥0∞) ^ k else 0 := tsum_le_tsum fun k => by
      by_cases hk : k ≤ m
      · split_ifs <;> simp
      · have hnot : ¬ ((2 : ℝ≥0∞) ^ k < a) := not_lt_of_ge <| by
          rw [two_zpow_eq_ofReal, ← ENNReal.ofReal_toReal hatop]
          exact ENNReal.ofReal_le_ofReal (hm2.trans (zpow_le_zpow_right₀ one_le_two (not_le.1 hk)))
        simp [hk, hnot]
    refine hsplit.trans_eq ?_
    have heq : (fun n : ℕ => (2 : ℝ≥0∞) ^ (m - (n : ℤ))) =
        (fun k : ℤ => if k ≤ m then (2 : ℝ≥0∞) ^ k else 0) ∘ (fun n : ℕ => m - (n : ℤ)) := by
      ext n; simp
    rw [heq]; symm
    refine Function.Injective.tsum_eq (g := fun n : ℕ => m - (n : ℤ))
      (f := fun k : ℤ => if k ≤ m then (2 : ℝ≥0∞) ^ k else 0)
      (fun a b (hab : m - (a : ℤ) = m - (b : ℤ)) => by omega) fun k hk => ?_
    by_cases hkm : k ≤ m
    · exact ⟨(m - k).toNat, by dsimp; omega⟩
    · exfalso; simp [hkm] at hk
  refine hle_sum.trans ?_
  rw [tsum_zpow_two_sub_nat, two_zpow_eq_ofReal, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat, mul_comm]
  have hm1' : ENNReal.ofReal ((2 : ℝ) ^ m) ≤ a := by
    rw [← ENNReal.ofReal_toReal hatop]; exact ENNReal.ofReal_le_ofReal hm1.le
  gcongr

omit [PseudoMetricSpace X] [OpensMeasurableSpace X] in
private theorem tsum_zpow_two_mul_measure_lt_le {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∑' k : ℤ, (2 : ℝ≥0∞) ^ k * μ {x | (2 : ℝ≥0∞) ^ k < f x} ≤ 2 * ∫⁻ x, f x ∂μ := by
  have h1 : ∀ k : ℤ, (2 : ℝ≥0∞) ^ k * μ {x | (2 : ℝ≥0∞) ^ k < f x} =
      ∫⁻ x, (2 : ℝ≥0∞) ^ k * (if (2 : ℝ≥0∞) ^ k < f x then 1 else 0) ∂μ := by
    intro k
    have hm : MeasurableSet {x | (2 : ℝ≥0∞) ^ k < f x} :=
      measurableSet_lt measurable_const hf
    rw [← setLIntegral_const, ← lintegral_indicator hm]
    refine lintegral_congr fun x => ?_
    by_cases hx : (2 : ℝ≥0∞) ^ k < f x <;> simp [hx]
  simp_rw [h1]
  rw [← lintegral_tsum fun k => ?_]
  · calc ∫⁻ x, ∑' k : ℤ, (2 : ℝ≥0∞) ^ k * (if (2 : ℝ≥0∞) ^ k < f x then 1 else 0) ∂μ
        ≤ ∫⁻ x, 2 * f x ∂μ := lintegral_mono fun x => tsum_zpow_two_mul_indicator_le (f x)
      _ = 2 * ∫⁻ x, f x ∂μ := lintegral_const_mul 2 hf
  · refine (measurable_const.mul ?_).aemeasurable
    have hm : MeasurableSet {x | (2 : ℝ≥0∞) ^ k < f x} :=
      measurableSet_lt measurable_const hf
    have hEq : (fun x : X => if (2 : ℝ≥0∞) ^ k < f x then (1 : ℝ≥0∞) else 0) =
        ({x : X | (2 : ℝ≥0∞) ^ k < f x}).indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext x; by_cases hx : (2 : ℝ≥0∞) ^ k < f x <;> simp [hx]
    rw [hEq]
    exact measurable_const.indicator hm

/-- Density property outside the enlarged tent: if `p ∉ tent {M_u(1_O) > 1/2}` and `0 < p.2`,
then `μ(B(p.1, p.2)) ≤ 2 * μ(B(p.1, p.2)  O)`. -/
private theorem measure_ball_le_two_mul_diff_of_not_mem_tent
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (hD : IsDoubling μ D)
    {O : Set X} (hO : MeasurableSet O) {p : X × ℝ} (hp : 0 < p.2)
    (hnot : p ∉ tent {x : X | (1 / 2 : ℝ≥0∞) <
      uncenteredMaximalFunction μ (O.indicator (fun _ => (1 : ℝ≥0∞))) x}) :
    μ (ball p.1 p.2) ≤ 2 * μ (ball p.1 p.2 \ O) := by
  have hsub : ¬ ball p.1 p.2 ⊆ {x : X | (1 / 2 : ℝ≥0∞) <
      uncenteredMaximalFunction μ (O.indicator (fun _ => (1 : ℝ≥0∞))) x} :=
    fun hs => hnot (mem_tent.2 ⟨hp, hs⟩)
  rw [not_subset] at hsub
  obtain ⟨x, hxball, hxnot⟩ := hsub
  have hle : uncenteredMaximalFunction μ (O.indicator (fun _ => (1 : ℝ≥0∞))) x ≤ 1 / 2 :=
    not_lt.1 hxnot
  have havg : μ (ball p.1 p.2 ∩ O) / μ (ball p.1 p.2) ≤ 1 / 2 := by
    have h1 := setLAverage_le_uncenteredMaximalFunction μ (O.indicator (fun _ => (1 : ℝ≥0∞))) hxball
    have h2 : ⨍⁻ y in ball p.1 p.2, ‖O.indicator (fun _ => (1 : ℝ≥0∞)) y‖ₑ ∂μ =
        μ (ball p.1 p.2 ∩ O) / μ (ball p.1 p.2) := by
      rw [setLAverage_eq]
      congr 1
      have hEq : (fun y => ‖O.indicator (fun _ => (1 : ℝ≥0∞)) y‖ₑ) =
          O.indicator (fun _ => (1 : ℝ≥0∞)) := by
        ext y; by_cases hy : y ∈ O <;> simp [hy]
      rw [hEq, lintegral_indicator hO, Measure.restrict_restrict hO, setLIntegral_const,
        one_mul, inter_comm]
    rw [← h2]
    exact h1.trans hle
  have hfin : μ (ball p.1 p.2) ≠ ∞ := hD.measure_ball_ne_top p.1 p.2
  have hpos : μ (ball p.1 p.2) ≠ 0 := (measure_ball_pos μ p.1 hp).ne'
  have hinter : 2 * μ (ball p.1 p.2 ∩ O) ≤ μ (ball p.1 p.2) := by
    have h3 := (ENNReal.div_le_iff hpos hfin).1 havg
    have h2half : (2 : ℝ≥0∞) * (1 / 2) = 1 := by
      rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    calc 2 * μ (ball p.1 p.2 ∩ O) ≤ 2 * ((1 / 2 : ℝ≥0∞) * μ (ball p.1 p.2)) := by gcongr
      _ = μ (ball p.1 p.2) := by rw [← mul_assoc, h2half, one_mul]
  have hadd : μ (ball p.1 p.2) = μ (ball p.1 p.2 ∩ O) + μ (ball p.1 p.2 \ O) := by
    rw [← measure_union disjoint_sdiff_inter.symm (measurableSet_ball.diff hO), inter_union_sdiff]
  have hcancel : μ (ball p.1 p.2) + μ (ball p.1 p.2) ≤
      μ (ball p.1 p.2) + 2 * μ (ball p.1 p.2 \ O) := by
    calc μ (ball p.1 p.2) + μ (ball p.1 p.2) = 2 * μ (ball p.1 p.2) := (two_mul _).symm
      _ = 2 * μ (ball p.1 p.2 ∩ O) + 2 * μ (ball p.1 p.2 \ O) := by rw [hadd, mul_add]
      _ ≤ μ (ball p.1 p.2) + 2 * μ (ball p.1 p.2 \ O) := by gcongr
  exact (ENNReal.add_le_add_iff_left hfin).1 hcancel

/-- `L²` bound for `F` on a measurable set `S ⊆ X × ℝ` where every point `p ∈ S` with
`0 < p.2` satisfies `μ(B(p.1, p.2)) ≤ 2 * μ(B(p.1, p.2) ∩ E)`. -/
private theorem setLIntegral_sq_le_two_mul_setLIntegral_lusinAreaFunctional_sq
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (hD : IsDoubling μ D)
    {F : X × ℝ → E₁} (hF : AEMeasurable (fun p => ‖F p‖ₑ) (tentMeasure μ))
    {S : Set (X × ℝ)} (hS : MeasurableSet S) {E : Set X}
    (hdens : ∀ p ∈ S, 0 < p.2 → μ (ball p.1 p.2) ≤ 2 * μ (ball p.1 p.2 ∩ E)) :
    ∫⁻ p in S, ‖F p‖ₑ ^ 2 ∂tentMeasure μ ≤
      2 * ∫⁻ x in E, lusinAreaFunctional μ F x ^ 2 ∂μ := by
  -- Use the density hypothesis `μ(B) ≤ 2 μ(B ∩ E)` pointwise and swap the integrals by Tonelli.
  have : SecondCountableTopology X := secondCountableTopology_of_isDoubling hD
  have : SFinite μ := inferInstance
  obtain ⟨g, hg_meas, hFg⟩ := hF
  have hopen : IsOpen {q : X × (X × ℝ) | dist q.2.1 q.1 < q.2.2} :=
    isOpen_lt ((continuous_fst.comp continuous_snd).dist continuous_fst)
      (continuous_snd.comp continuous_snd)
  let K : X × (X × ℝ) → ℝ≥0∞ :=
    ({q : X × (X × ℝ) | dist q.2.1 q.1 < q.2.2}).indicator
      (fun q => g q.2 ^ 2 / μ (ball q.2.1 q.2.2))
  have hK_meas : Measurable K :=
    ((hg_meas.comp measurable_snd).pow_const 2 |>.div
      ((measurable_measure_ball μ).comp measurable_snd)).indicator hopen.measurableSet
  have hpos : ∀ᵐ p ∂(tentMeasure μ).restrict S, 0 < p.2 := by
    rw [ae_restrict_iff' hS]
    have h0 : ∀ᵐ p ∂tentMeasure μ, 0 < p.2 := by
      rw [ae_iff]; simpa [not_lt] using tentMeasure_snd_nonpos (μ := μ)
    filter_upwards [h0] with p hp _ using hp
  have hstep1 : ∫⁻ p in S, ‖F p‖ₑ ^ 2 ∂tentMeasure μ ≤
      2 * ∫⁻ p in S, (∫⁻ x in E, K (x, p) ∂μ) ∂tentMeasure μ := by
    rw [← lintegral_const_mul 2 (hK_meas.lintegral_prod_left')]
    refine lintegral_mono_ae ?_
    filter_upwards [hpos, ae_restrict_of_ae hFg, ae_restrict_mem hS] with p hp hgp hpS
    have hInd : (fun x : X => K (x, p)) =
        (ball p.1 p.2).indicator (fun _ => g p ^ 2 / μ (ball p.1 p.2)) := by
      ext x
      have hiff : dist p.1 x < p.2 ↔ x ∈ ball p.1 p.2 := by rw [mem_ball, dist_comm]
      by_cases hx : x ∈ ball p.1 p.2 <;> simp [K, hx, hiff.mpr, mt hiff.mp]
    rw [hInd, lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
      setLIntegral_const, hgp]
    calc g p ^ 2 = g p ^ 2 / μ (ball p.1 p.2) * μ (ball p.1 p.2) :=
          (ENNReal.div_mul_cancel (measure_ball_pos μ p.1 hp).ne'
            (hD.measure_ball_ne_top p.1 p.2)).symm
      _ ≤ g p ^ 2 / μ (ball p.1 p.2) * (2 * μ (ball p.1 p.2 ∩ E)) := by
          gcongr; exact hdens p hpS hp
      _ = 2 * (g p ^ 2 / μ (ball p.1 p.2) * μ (ball p.1 p.2 ∩ E)) := by ring
  refine hstep1.trans ?_
  rw [lintegral_lintegral_swap (f := fun p x => K (x, p))
    (hK_meas.comp measurable_swap).aemeasurable]
  gcongr with x
  rw [lusinAreaFunctional_sq, ← lintegral_indicator (measurableSet_nontangentialCone x)]
  refine (setLIntegral_le_lintegral S _).trans_eq (lintegral_congr_ae ?_)
  filter_upwards [hFg] with p hp
  by_cases hxp : dist p.1 x < p.2 <;> simp [K, hxp, hp]

private theorem tentSpace_duality_layer_F_bound {X E₁ : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [ENorm E₁]
    {μ : Measure X} {D : ℝ≥0} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    [SecondCountableTopology X] [SFinite μ]
    (hD : IsDoubling μ D) {F : X × ℝ → E₁}
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) (tentMeasure μ)) (k : ℤ) :
    let O : ℤ → Set X := fun j => {x : X | (2 : ℝ≥0∞) ^ j < lusinAreaFunctional μ F x}
    let Ω : ℤ → Set X := fun j =>
      {x : X | (1 / 2 : ℝ≥0∞) <
        uncenteredMaximalFunction μ ((O j).indicator (fun _ => (1 : ℝ≥0∞))) x}
    ∫⁻ p in tent (Ω k) \ tent (Ω (k + 1)), ‖F p‖ₑ ^ 2 ∂tentMeasure μ ≤
      8 * ((2 : ℝ≥0∞) ^ k) ^ 2 * μ (Ω k) := by
  intro O Ω
  have hO_meas : ∀ j : ℤ, MeasurableSet (O j) := fun j =>
    measurableSet_lt measurable_const (measurable_lusinAreaFunctional hF)
  have hΩ_meas : ∀ j : ℤ, MeasurableSet (Ω j) := fun j =>
    measurableSet_lt measurable_const (measurable_uncenteredMaximalFunction μ _)
  have h1 := setLIntegral_sq_le_two_mul_setLIntegral_lusinAreaFunctional_sq hD hF
    ((measurableSet_tent (Ω k)).diff (measurableSet_tent (Ω (k + 1)))) (fun p hp hpos => by
      have hball_sub : ball p.1 p.2 ⊆ Ω k := (mem_tent.1 hp.1).2
      have hEq : ball p.1 p.2 ∩ (Ω k \ O (k + 1)) = ball p.1 p.2 \ O (k + 1) := by
        ext x; simp only [mem_inter_iff, Set.mem_sdiff]
        exact ⟨fun ⟨a, _, c⟩ => ⟨a, c⟩, fun ⟨a, c⟩ => ⟨a, hball_sub a, c⟩⟩
      rw [hEq]
      exact measure_ball_le_two_mul_diff_of_not_mem_tent hD (hO_meas (k + 1)) hpos hp.2)
  have h2 : ∫⁻ x in Ω k \ O (k + 1), lusinAreaFunctional μ F x ^ 2 ∂μ ≤
      ((2 : ℝ≥0∞) ^ (k + 1)) ^ 2 * μ (Ω k) :=
    calc ∫⁻ x in Ω k \ O (k + 1), lusinAreaFunctional μ F x ^ 2 ∂μ
        ≤ ∫⁻ _ in Ω k \ O (k + 1), ((2 : ℝ≥0∞) ^ (k + 1)) ^ 2 ∂μ :=
          setLIntegral_mono' ((hΩ_meas k).diff (hO_meas (k + 1))) fun x hx => by
            have hxle : lusinAreaFunctional μ F x ≤ (2 : ℝ≥0∞) ^ (k + 1) := not_lt.1 hx.2; gcongr
      _ = ((2 : ℝ≥0∞) ^ (k + 1)) ^ 2 * μ (Ω k \ O (k + 1)) := by rw [setLIntegral_const]
      _ ≤ ((2 : ℝ≥0∞) ^ (k + 1)) ^ 2 * μ (Ω k) := by gcongr; exact sdiff_subset
  have h2k1 : (2 : ℝ≥0∞) ^ (k + 1) = (2 : ℝ≥0∞) ^ k * 2 := by
    rw [two_zpow_eq_ofReal, two_zpow_eq_ofReal, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
  calc ∫⁻ p in tent (Ω k) \ tent (Ω (k + 1)), ‖F p‖ₑ ^ 2 ∂tentMeasure μ
      ≤ 2 * ∫⁻ x in Ω k \ O (k + 1), lusinAreaFunctional μ F x ^ 2 ∂μ := h1
    _ ≤ 2 * (((2 : ℝ≥0∞) ^ (k + 1)) ^ 2 * μ (Ω k)) := by gcongr
    _ = 8 * ((2 : ℝ≥0∞) ^ k) ^ 2 * μ (Ω k) := by rw [h2k1, mul_pow]; ring

private theorem tentSpace_duality_layer_bound {X E₁ E₂ : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [ENorm E₁] [ENorm E₂]
    {μ : Measure X} {D : ℝ≥0} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    [SecondCountableTopology X] [SFinite μ]
    (hD : IsDoubling μ D) {F : X × ℝ → E₁} {G : X × ℝ → E₂}
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) (tentMeasure μ))
    (hG : AEMeasurable (fun p => ‖G p‖ₑ) (tentMeasure μ))
    (k : ℤ) :
    let O : ℤ → Set X := fun j => {x : X | (2 : ℝ≥0∞) ^ j < lusinAreaFunctional μ F x}
    let Ω : ℤ → Set X := fun j =>
      {x : X | (1 / 2 : ℝ≥0∞) <
        uncenteredMaximalFunction μ ((O j).indicator (fun _ => (1 : ℝ≥0∞))) x}
    let T : ℤ → Set (X × ℝ) := fun j => tent (Ω j)
    let R : ℤ → Set (X × ℝ) := fun j => T j \ T (j + 1)
    ∫⁻ p in R k, ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ ≤
      4 * (D : ℝ≥0∞) * carlesonNorm (tentL2Measure μ G) μ ^ (1 / 2 : ℝ) *
        ((2 : ℝ≥0∞) ^ k * μ (Ω k)) := by
  intro O Ω T R
  have hR_meas : MeasurableSet (R k) :=
    (measurableSet_tent (Ω k)).diff (measurableSet_tent (Ω (k + 1)))
  have hF_Rk := tentSpace_duality_layer_F_bound hD hF k
  have hG_Rk : ∫⁻ p in R k, ‖G p‖ₑ ^ 2 ∂tentMeasure μ ≤
      (D : ℝ≥0∞) ^ 2 * carlesonNorm (tentL2Measure μ G) μ * μ (Ω k) := by
    rw [← withDensity_apply _ hR_meas, ← tentL2Measure_def]
    exact (measure_mono sdiff_subset).trans (measure_tent_le_carlesonNorm_mul hD _ (Ω k))
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq ((tentMeasure μ).restrict (R k))
    Real.HolderConjugate.two_two hF.restrict hG.restrict
  simp only [ENNReal.rpow_two] at hcs
  have h8 : (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤ 4 := by
    have h := ENNReal.rpow_le_rpow (by norm_num : (8 : ℝ≥0∞) ≤ 4 ^ (2 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← ENNReal.rpow_mul] at h; norm_num at h; exact h
  have hsq : ∀ a : ℝ≥0∞, (a ^ 2) ^ (1 / 2 : ℝ) = a := fun a => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  calc ∫⁻ p in R k, ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ
      ≤ (∫⁻ p in R k, ‖F p‖ₑ ^ 2 ∂tentMeasure μ) ^ (1 / 2 : ℝ) *
          (∫⁻ p in R k, ‖G p‖ₑ ^ 2 ∂tentMeasure μ) ^ (1 / 2 : ℝ) := hcs
    _ ≤ (8 * ((2 : ℝ≥0∞) ^ k) ^ 2 * μ (Ω k)) ^ (1 / 2 : ℝ) *
          ((D : ℝ≥0∞) ^ 2 * carlesonNorm (tentL2Measure μ G) μ * μ (Ω k)) ^ (1 / 2 : ℝ) := by
        gcongr
    _ = (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * (D : ℝ≥0∞) * carlesonNorm (tentL2Measure μ G) μ ^ (1 / 2 : ℝ) *
          ((2 : ℝ≥0∞) ^ k * (μ (Ω k) ^ (1 / 2 : ℝ) * μ (Ω k) ^ (1 / 2 : ℝ))) := by
        simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), hsq]; ring
    _ = (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * (D : ℝ≥0∞) * carlesonNorm (tentL2Measure μ G) μ ^ (1 / 2 : ℝ) *
          ((2 : ℝ≥0∞) ^ k * μ (Ω k)) := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← sq, hsq]
    _ ≤ 4 * (D : ℝ≥0∞) * carlesonNorm (tentL2Measure μ G) μ ^ (1 / 2 : ℝ) *
          ((2 : ℝ≥0∞) ^ k * μ (Ω k)) := by gcongr

private theorem exists_two_pow_mul_ge {M : ℝ≥0∞} (hM : M ≠ ∞) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ k : ℕ, M ≤ (2 : ℝ≥0∞) ^ k * (ε : ℝ≥0∞) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (M.toReal / (ε : ℝ))
  refine ⟨k, ?_⟩
  have hε' : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.2 hε
  have h1 : M.toReal ≤ (k : ℝ) * (ε : ℝ) := ((div_lt_iff₀ hε').1 hk).le
  have h2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
  rw [← ENNReal.ofReal_toReal hM]
  calc ENNReal.ofReal M.toReal ≤ ENNReal.ofReal ((2 : ℝ) ^ k * (ε : ℝ)) :=
        ENNReal.ofReal_le_ofReal (h1.trans (by gcongr))
    _ = (2 : ℝ≥0∞) ^ k * (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]

private theorem tentSpace_duality_iInter_zero {X E₁ E₂ : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [ENorm E₁] [ENorm E₂]
    {μ : Measure X} {D : ℝ≥0} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    [SecondCountableTopology X] [SFinite μ]
    (hD : IsDoubling μ D) {F : X × ℝ → E₁} {G : X × ℝ → E₂}
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) (tentMeasure μ))
    (hG : AEMeasurable (fun p => ‖G p‖ₑ) (tentMeasure μ))
    (hGtop : carlesonNorm (tentL2Measure μ G) μ ≠ ∞)
    (hFtop : ∫⁻ x, lusinAreaFunctional μ F x ∂μ ≠ ∞)
    (hΩ_bound : ∀ k : ℤ, μ {x : X | (1 / 2 : ℝ≥0∞) <
      uncenteredMaximalFunction μ (({y : X | (2 : ℝ≥0∞) ^ k < lusinAreaFunctional μ F y}).indicator
        (fun _ => (1 : ℝ≥0∞))) x} ≤
      2 * (D : ℝ≥0∞) ^ 2 * μ {y : X | (2 : ℝ≥0∞) ^ k < lusinAreaFunctional μ F y}) :
    let O : ℤ → Set X := fun j => {x : X | (2 : ℝ≥0∞) ^ j < lusinAreaFunctional μ F x}
    let Ω : ℤ → Set X := fun j =>
      {x : X | (1 / 2 : ℝ≥0∞) <
        uncenteredMaximalFunction μ ((O j).indicator (fun _ => (1 : ℝ≥0∞))) x}
    let T : ℤ → Set (X × ℝ) := fun j => tent (Ω j)
    ∫⁻ p in (⋂ k : ℤ, T k), ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ = 0 := by
  intro O Ω T
  have hO_meas : ∀ j : ℤ, MeasurableSet (O j) := fun j =>
    measurableSet_lt measurable_const (measurable_lusinAreaFunctional hF)
  have hT_meas : ∀ j : ℤ, MeasurableSet (T j) := fun j => measurableSet_tent (Ω j)
  have hG_inter : tentL2Measure μ G (⋂ k : ℤ, T k) = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
    rw [zero_add]
    set M : ℝ≥0∞ := 2 * (D : ℝ≥0∞) ^ 4 * carlesonNorm (tentL2Measure μ G) μ *
        ∫⁻ x, lusinAreaFunctional μ F x ∂μ
    have hC_fin : M ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
        (ENNReal.pow_ne_top ENNReal.coe_ne_top)) hGtop) hFtop
    obtain ⟨k, hk⟩ := exists_two_pow_mul_ge hC_fin hε
    have hmarkov : (2 : ℝ≥0∞) ^ (k : ℤ) * μ (O k) ≤ ∫⁻ x, lusinAreaFunctional μ F x ∂μ := by
      calc (2 : ℝ≥0∞) ^ (k : ℤ) * μ (O k)
          = ∫⁻ _ in O k, (2 : ℝ≥0∞) ^ (k : ℤ) ∂μ := by rw [setLIntegral_const]
        _ ≤ ∫⁻ x in O k, lusinAreaFunctional μ F x ∂μ :=
            setLIntegral_mono' (hO_meas k) fun x hx => hx.le
        _ ≤ ∫⁻ x, lusinAreaFunctional μ F x ∂μ := setLIntegral_le_lintegral _ _
    have hle_k : (2 : ℝ≥0∞) ^ k * tentL2Measure μ G (⋂ j : ℤ, T j) ≤ M :=
      calc (2 : ℝ≥0∞) ^ k * tentL2Measure μ G (⋂ j : ℤ, T j)
          ≤ (2 : ℝ≥0∞) ^ k * tentL2Measure μ G (T k) := by gcongr; exact iInter_subset T (k : ℤ)
        _ ≤ (2 : ℝ≥0∞) ^ k * ((D : ℝ≥0∞) ^ 2 * carlesonNorm (tentL2Measure μ G) μ * μ (Ω k)) := by
            gcongr; exact measure_tent_le_carlesonNorm_mul hD _ (Ω k)
        _ ≤ (2 : ℝ≥0∞) ^ k * ((D : ℝ≥0∞) ^ 2 * carlesonNorm (tentL2Measure μ G) μ *
              (2 * (D : ℝ≥0∞) ^ 2 * μ (O k))) := by gcongr; exact hΩ_bound k
        _ = 2 * (D : ℝ≥0∞) ^ 4 * carlesonNorm (tentL2Measure μ G) μ *
              ((2 : ℝ≥0∞) ^ (k : ℤ) * μ (O k)) := by rw [zpow_natCast]; ring
        _ ≤ M := by dsimp only [M]; gcongr
    exact (ENNReal.mul_le_mul_iff_right (pow_ne_zero k (by norm_num))
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).1 (hle_k.trans hk)
  rw [tentL2Measure_def, withDensity_apply _ (MeasurableSet.iInter hT_meas)] at hG_inter
  refine (lintegral_eq_zero_iff' (hF.mul hG).restrict).2 ?_
  filter_upwards [(lintegral_eq_zero_iff' (hG.pow_const 2).restrict).1 hG_inter] with p hp
  have hGp : ‖G p‖ₑ = 0 := by simpa using hp
  simp [hGp]

omit [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
private theorem iInter_sdiff_level_eq_inter_zero {f : X → ℝ≥0∞} (s : Set X) :
    (⋂ n : ℕ, s \ {x : X | (2 : ℝ≥0∞) ^ (-(n : ℤ)) < f x}) = s ∩ {x : X | f x = 0} := by
  ext x
  simp only [mem_iInter, Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq]
  refine ⟨fun hx => ⟨(hx 0).1, le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
    zero_le⟩, fun ⟨hx1, hx2⟩ n => ⟨hx1, by simp [hx2]⟩⟩
  rw [zero_add]
  obtain ⟨n, hn⟩ := exists_nat_gt ((ε : ℝ)⁻¹)
  have hε' : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.2 hε
  have hpow : ((2 : ℝ) ^ n)⁻¹ ≤ (ε : ℝ) := by
    have h2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
    exact (inv_anti₀ (by linarith [inv_pos.2 hε']) h2n).trans
      ((inv_le_comm₀ (by linarith [inv_pos.2 hε']) hε').2 hn.le)
  refine (not_lt.1 (hx n).2).trans ?_
  rw [two_zpow_eq_ofReal, zpow_neg, zpow_natCast, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hpow

private theorem tentSpace_duality_compl_iUnion_zero {X E₁ E₂ : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [ENorm E₁] [ENorm E₂]
    {μ : Measure X} {D : ℝ≥0} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    [SecondCountableTopology X] [SFinite μ]
    (hD : IsDoubling μ D) {F : X × ℝ → E₁} {G : X × ℝ → E₂}
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) (tentMeasure μ))
    (hG : AEMeasurable (fun p => ‖G p‖ₑ) (tentMeasure μ)) :
    let O : ℤ → Set X := fun j => {x : X | (2 : ℝ≥0∞) ^ j < lusinAreaFunctional μ F x}
    let Ω : ℤ → Set X := fun j =>
      {x : X | (1 / 2 : ℝ≥0∞) <
        uncenteredMaximalFunction μ ((O j).indicator (fun _ => (1 : ℝ≥0∞))) x}
    let T : ℤ → Set (X × ℝ) := fun j => tent (Ω j)
    ∫⁻ p in (⋃ k : ℤ, T k)ᶜ, ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ = 0 := by
  intro O Ω T
  have hO_meas : ∀ j : ℤ, MeasurableSet (O j) := fun j =>
    measurableSet_lt measurable_const (measurable_lusinAreaFunctional hF)
  have hT_meas : ∀ j : ℤ, MeasurableSet (T j) := fun j => measurableSet_tent (Ω j)
  have hO_anti : Antitone O := fun k₁ k₂ hk x hx => by
    have h2 : (2 : ℝ≥0∞) ^ k₁ ≤ (2 : ℝ≥0∞) ^ k₂ := by
      rw [two_zpow_eq_ofReal, two_zpow_eq_ofReal]
      exact ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ one_le_two hk)
    exact h2.trans_lt hx
  -- On `(⋃ k, T k)ᶜ`, `A(F) = 0` on at least half of every ball `B(p.1, p.2)`, forcing `F = 0`.
  let Z : Set X := {x : X | lusinAreaFunctional μ F x = 0}
  have hZ_meas : MeasurableSet Z :=
    measurableSet_eq_fun (measurable_lusinAreaFunctional hF) measurable_const
  have hF_compl : ∫⁻ p in (⋃ k : ℤ, T k)ᶜ, ‖F p‖ₑ ^ 2 ∂tentMeasure μ = 0 := by
    have h1 := setLIntegral_sq_le_two_mul_setLIntegral_lusinAreaFunctional_sq hD hF
      (MeasurableSet.iUnion hT_meas).compl (fun p hp hpos => by
        have hdec : Antitone fun n : ℕ => ball p.1 p.2 \ O (-(n : ℤ)) := fun m n hmn =>
          sdiff_subset_sdiff_right (hO_anti (by omega))
        have htend : Tendsto (fun n : ℕ => μ (ball p.1 p.2 \ O (-(n : ℤ)))) atTop
            (𝓝 (μ (ball p.1 p.2 ∩ Z))) := by
          rw [← iInter_sdiff_level_eq_inter_zero (f := lusinAreaFunctional μ F)]
          exact tendsto_measure_iInter_atTop
            (fun n => (measurableSet_ball.diff (hO_meas _)).nullMeasurableSet) hdec
            ⟨0, ne_top_of_le_ne_top (hD.measure_ball_ne_top p.1 p.2) (measure_mono sdiff_subset)⟩
        exact ge_of_tendsto (ENNReal.Tendsto.const_mul htend (Or.inr (by norm_num)))
          (Eventually.of_forall fun n =>
            measure_ball_le_two_mul_diff_of_not_mem_tent hD (hO_meas _) hpos
              (fun hk => hp (mem_iUnion.2 ⟨-(n : ℤ), hk⟩))))
    have hZ0 : ∫⁻ x in Z, lusinAreaFunctional μ F x ^ 2 ∂μ = 0 := by
      refine (lintegral_eq_zero_iff'
        ((measurable_lusinAreaFunctional hF).pow_const 2).aemeasurable.restrict).2 ?_
      refine ae_restrict_of_forall_mem hZ_meas fun x hx => by simp [Z] at hx; simp [hx]
    rw [hZ0, mul_zero] at h1
    exact le_antisymm h1 zero_le
  refine (lintegral_eq_zero_iff' (hF.mul hG).restrict).2 ?_
  filter_upwards [(lintegral_eq_zero_iff' (hF.pow_const 2).restrict).1 hF_compl] with p hp
  have hFp : ‖F p‖ₑ = 0 := by simpa using hp
  simp [hFp]

private theorem univ_eq_iUnion_sdiff_union_iInter_union_compl {α : Type*} {T : ℤ → Set α}
    (hT_anti : Antitone T) :
    (univ : Set α) = (⋃ k : ℤ, T k \ T (k + 1)) ∪ (⋂ k : ℤ, T k) ∪ (⋃ k : ℤ, T k)ᶜ := by
  let R : ℤ → Set α := fun k => T k \ T (k + 1)
  -- `change` unfolds the local set definitions to expose the set identity.
  change (univ : Set α) = (⋃ k : ℤ, R k) ∪ (⋂ k : ℤ, T k) ∪ (⋃ k : ℤ, T k)ᶜ
  ext p
  simp only [mem_univ, mem_union, mem_iUnion, mem_iInter, mem_compl_iff, true_iff]
  by_cases hu : ∃ k : ℤ, p ∈ T k
  · by_cases hi : ∀ k : ℤ, p ∈ T k
    · exact Or.inl (Or.inr hi)
    · push Not at hi
      obtain ⟨k₁, hk₁⟩ := hu
      obtain ⟨k₂, hk₂⟩ := hi
      -- Find the largest `k` with `p ∈ T k` between `k₁` and `k₂`.
      have hklt : k₁ < k₂ := by
        by_contra h
        push Not at h
        exact hk₂ (hT_anti h hk₁)
      let P : ℕ → Prop := fun m => p ∉ T (k₁ + (m : ℤ))
      have hex : ∃ m : ℕ, P m := ⟨(k₂ - k₁).toNat, by
        have hEq : k₁ + ((k₂ - k₁).toNat : ℤ) = k₂ := by omega
        dsimp only [P]
        rw [hEq]
        exact hk₂⟩
      classical
      let m₀ := Nat.find hex
      have hm₀ : P m₀ := Nat.find_spec hex
      have hm₀_pos : 0 < m₀ := by
        rcases Nat.eq_zero_or_pos m₀ with h0 | hpos
        · exfalso; simp only [P, h0, Nat.cast_zero, add_zero] at hm₀; exact hm₀ hk₁
        · exact hpos
      have hprev : p ∈ T (k₁ + ((m₀ - 1 : ℕ) : ℤ)) := by
        by_contra hnot
        exact Nat.find_min hex (Nat.sub_lt hm₀_pos one_pos) hnot
      refine Or.inl (Or.inl ⟨k₁ + ((m₀ - 1 : ℕ) : ℤ), hprev, ?_⟩)
      have heq : k₁ + ((m₀ - 1 : ℕ) : ℤ) + 1 = k₁ + (m₀ : ℤ) := by omega
      rw [heq]; exact hm₀
  · exact Or.inr hu
private theorem lintegral_enorm_mul_eq_zero_of_carlesonNorm_zero
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (hD : IsDoubling μ D)
    {F : X × ℝ → E₁} {G : X × ℝ → E₂}
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) (tentMeasure μ))
    (hG : AEMeasurable (fun p => ‖G p‖ₑ) (tentMeasure μ))
    (hG0 : carlesonNorm (tentL2Measure μ G) μ = 0) :
    ∫⁻ p, ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ = 0 := by
  have htent0 : tentL2Measure μ G (tent (univ : Set X)) = 0 := by
    have h := measure_tent_le_carlesonNorm_mul hD (tentL2Measure μ G) univ
    simp only [hG0, mul_zero, zero_mul, nonpos_iff_eq_zero] at h; exact h
  rw [tent_univ, tentL2Measure_def,
    withDensity_apply _ (MeasurableSet.univ.prod measurableSet_Ioi)] at htent0
  have hpos : ∀ᵐ p ∂tentMeasure μ, p ∈ (univ : Set X) ×ˢ Ioi (0 : ℝ) := by
    rw [ae_iff]
    have hEq : {p : X × ℝ | p ∉ (univ : Set X) ×ˢ Ioi (0 : ℝ)} = {p | p.2 ≤ 0} := by
      ext p; simp [not_lt]
    rw [hEq]; exact tentMeasure_snd_nonpos
  have hsq : ∀ᵐ p ∂(tentMeasure μ).restrict ((univ : Set X) ×ˢ Ioi 0), ‖G p‖ₑ ^ 2 = 0 :=
    (lintegral_eq_zero_iff' (hG.pow_const 2).restrict).1 htent0
  rw [ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioi)] at hsq
  refine (lintegral_eq_zero_iff' (hF.mul hG)).2 ?_
  filter_upwards [hpos, hsq] with p hp hsqp
  have hGp : ‖G p‖ₑ = 0 := by simpa using hsqp hp
  simp [hGp]

private theorem lintegral_enorm_mul_eq_zero_of_lusinArea_zero
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (hD : IsDoubling μ D)
    {F : X × ℝ → E₁} {G : X × ℝ → E₂}
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) (tentMeasure μ))
    (hG : AEMeasurable (fun p => ‖G p‖ₑ) (tentMeasure μ))
    (hF0 : ∫⁻ x, lusinAreaFunctional μ F x ∂μ = 0) :
    ∫⁻ p, ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ = 0 := by
  have : SecondCountableTopology X := secondCountableTopology_of_isDoubling hD
  have : SFinite μ := inferInstance
  have hA0 : ∀ᵐ x ∂μ, lusinAreaFunctional μ F x = 0 :=
    (lintegral_eq_zero_iff (measurable_lusinAreaFunctional hF)).1 hF0
  have hsq0 : ∫⁻ p, ‖F p‖ₑ ^ 2 ∂tentMeasure μ = 0 := by
    rw [← lintegral_lusinAreaFunctional_sq hD hF]
    refine (lintegral_eq_zero_iff ((measurable_lusinAreaFunctional hF).pow_const 2)).2 ?_
    filter_upwards [hA0] with x hx; simp [hx]
  refine (lintegral_eq_zero_iff' (hF.mul hG)).2 ?_
  filter_upwards [(lintegral_eq_zero_iff' (hF.pow_const 2)).1 hsq0] with p hp
  have hFp : ‖F p‖ₑ = 0 := by simpa using hp
  simp [hFp]

private theorem measure_enlarged_level_le (hD : IsDoubling μ D) {s : Set X}
    (hs : MeasurableSet s) :
    μ {x : X | (1 / 2 : ℝ≥0∞) < uncenteredMaximalFunction μ (s.indicator (fun _ => (1 : ℝ≥0∞))) x} ≤
      2 * (D : ℝ≥0∞) ^ 2 * μ s := by
  have hw := mul_meas_lt_uncenteredMaximalFunction_le hD (s.indicator (fun _ => (1 : ℝ≥0∞))) (1 / 2)
  have hlint : ∫⁻ x, ‖s.indicator (fun _ => (1 : ℝ≥0∞)) x‖ₑ ∂μ = μ s := by
    have hEq : (fun x => ‖s.indicator (fun _ => (1 : ℝ≥0∞)) x‖ₑ) =
        s.indicator (fun _ => (1 : ℝ≥0∞)) := by ext x; by_cases hx : x ∈ s <;> simp [hx]
    rw [hEq, lintegral_indicator hs, setLIntegral_const, one_mul]
  rw [hlint] at hw
  have h2half : (2 : ℝ≥0∞) * (1 / 2) = 1 := by
    rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  calc μ {x : X | (1 / 2 : ℝ≥0∞) <
          uncenteredMaximalFunction μ (s.indicator (fun _ => (1 : ℝ≥0∞))) x}
      = 2 * ((1 / 2 : ℝ≥0∞) * μ {x : X | (1 / 2 : ℝ≥0∞) <
          uncenteredMaximalFunction μ (s.indicator (fun _ => (1 : ℝ≥0∞))) x}) := by
        rw [← mul_assoc, h2half, one_mul]
    _ ≤ 2 * ((D : ℝ≥0∞) ^ 2 * μ s) := by gcongr
    _ = 2 * (D : ℝ≥0∞) ^ 2 * μ s := by ring

omit [OpensMeasurableSpace X] in
private theorem antitone_tent_enlarged_level {f : X → ℝ≥0∞} :
    Antitone fun k : ℤ => tent {x : X | (1 / 2 : ℝ≥0∞) <
      uncenteredMaximalFunction μ (({y : X | (2 : ℝ≥0∞) ^ k < f y}).indicator
        (fun _ => (1 : ℝ≥0∞))) x} := fun k₁ k₂ hk => tent_mono fun x hx => by
  have hO : {y : X | (2 : ℝ≥0∞) ^ k₂ < f y} ⊆ {y : X | (2 : ℝ≥0∞) ^ k₁ < f y} := fun y hy => by
    have h2 : (2 : ℝ≥0∞) ^ k₁ ≤ (2 : ℝ≥0∞) ^ k₂ := by
      rw [two_zpow_eq_ofReal, two_zpow_eq_ofReal]
      exact ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ one_le_two hk)
    exact h2.trans_lt hy
  have hx' : (1 / 2 : ℝ≥0∞) < uncenteredMaximalFunction μ
      (({y : X | (2 : ℝ≥0∞) ^ k₂ < f y}).indicator (fun _ => (1 : ℝ≥0∞))) x := hx
  refine lt_of_lt_of_le hx' ?_
  rw [uncenteredMaximalFunction_def]
  refine iSup_le fun y => iSup_le fun r => iSup_le fun hy =>
    le_trans ?_ (setLAverage_le_uncenteredMaximalFunction μ _ hy)
  rw [setLAverage_eq, setLAverage_eq]
  gcongr with z
  by_cases hz : z ∈ {y : X | (2 : ℝ≥0∞) ^ k₂ < f y}
  · simp [hz, hO hz]
  · simp [hz]

private theorem lintegral_enorm_mul_le_of_finite
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] [SecondCountableTopology X] [SFinite μ]
    (hD : IsDoubling μ D) {F : X × ℝ → E₁} {G : X × ℝ → E₂}
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) (tentMeasure μ))
    (hG : AEMeasurable (fun p => ‖G p‖ₑ) (tentMeasure μ))
    (hGtop : carlesonNorm (tentL2Measure μ G) μ ≠ ∞)
    (hFtop : ∫⁻ x, lusinAreaFunctional μ F x ∂μ ≠ ∞) :
    ∫⁻ p, ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ ≤
      16 * (D : ℝ≥0∞) ^ 3 * (∫⁻ x, lusinAreaFunctional μ F x ∂μ) *
        carlesonNorm (tentL2Measure μ G) μ ^ (1 / 2 : ℝ) := by
  -- Decompose `X × ℝ` into stopping-time layers `R_k = T(Ω_k) \ T(Ω_{k+1})` plus two null pieces.
  let O : ℤ → Set X := fun k => {x : X | (2 : ℝ≥0∞) ^ k < lusinAreaFunctional μ F x}
  let Ω : ℤ → Set X := fun k =>
    {x : X | (1 / 2 : ℝ≥0∞) <
      uncenteredMaximalFunction μ ((O k).indicator (fun _ => (1 : ℝ≥0∞))) x}
  let T : ℤ → Set (X × ℝ) := fun k => tent (Ω k)
  let R : ℤ → Set (X × ℝ) := fun k => T k \ T (k + 1)
  have hΩ_bound : ∀ k : ℤ, μ (Ω k) ≤ 2 * (D : ℝ≥0∞) ^ 2 * μ (O k) := fun k =>
    measure_enlarged_level_le hD
      (measurableSet_lt measurable_const (measurable_lusinAreaFunctional hF))
  have hsum : ∫⁻ p, ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ ≤
      ∑' k : ℤ, ∫⁻ p in R k, ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ := by
    rw [← setLIntegral_univ,
      univ_eq_iUnion_sdiff_union_iInter_union_compl (antitone_tent_enlarged_level (μ := μ))]
    calc ∫⁻ p in ((⋃ k : ℤ, R k) ∪ (⋂ k : ℤ, T k)) ∪ (⋃ k : ℤ, T k)ᶜ,
            ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ
        ≤ (∫⁻ p in (⋃ k : ℤ, R k) ∪ (⋂ k : ℤ, T k), ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ) +
            ∫⁻ p in (⋃ k : ℤ, T k)ᶜ, ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ := lintegral_union_le _ _ _
      _ ≤ ((∫⁻ p in (⋃ k : ℤ, R k), ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ) +
            ∫⁻ p in (⋂ k : ℤ, T k), ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ) + 0 := by
          rw [tentSpace_duality_compl_iUnion_zero hD hF hG]; gcongr; exact lintegral_union_le _ _ _
      _ = ∫⁻ p in (⋃ k : ℤ, R k), ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ := by
          rw [tentSpace_duality_iInter_zero hD hF hG hGtop hFtop hΩ_bound, add_zero, add_zero]
      _ ≤ ∑' k : ℤ, ∫⁻ p in R k, ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ := lintegral_iUnion_le _ _
  calc ∫⁻ p, ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ
      ≤ ∑' k : ℤ, ∫⁻ p in R k, ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ := hsum
    _ ≤ ∑' k : ℤ, 4 * (D : ℝ≥0∞) * carlesonNorm (tentL2Measure μ G) μ ^ (1 / 2 : ℝ) *
          ((2 : ℝ≥0∞) ^ k * μ (Ω k)) :=
        tsum_le_tsum fun k => tentSpace_duality_layer_bound hD hF hG k
    _ = 4 * (D : ℝ≥0∞) * carlesonNorm (tentL2Measure μ G) μ ^ (1 / 2 : ℝ) *
          ∑' k : ℤ, (2 : ℝ≥0∞) ^ k * μ (Ω k) := ENNReal.tsum_mul_left
    _ ≤ 4 * (D : ℝ≥0∞) * carlesonNorm (tentL2Measure μ G) μ ^ (1 / 2 : ℝ) *
          ∑' k : ℤ, (2 : ℝ≥0∞) ^ k * (2 * (D : ℝ≥0∞) ^ 2 * μ (O k)) := by
        gcongr with k; exact hΩ_bound k
    _ = 8 * (D : ℝ≥0∞) ^ 3 * carlesonNorm (tentL2Measure μ G) μ ^ (1 / 2 : ℝ) *
          ∑' k : ℤ, (2 : ℝ≥0∞) ^ k * μ (O k) := by
        have hfac : ∀ k : ℤ, (2 : ℝ≥0∞) ^ k * (2 * (D : ℝ≥0∞) ^ 2 * μ (O k)) =
            (2 * (D : ℝ≥0∞) ^ 2) * ((2 : ℝ≥0∞) ^ k * μ (O k)) := fun k => by ring
        simp_rw [hfac, ENNReal.tsum_mul_left]; ring
    _ ≤ 8 * (D : ℝ≥0∞) ^ 3 * carlesonNorm (tentL2Measure μ G) μ ^ (1 / 2 : ℝ) *
          (2 * ∫⁻ x, lusinAreaFunctional μ F x ∂μ) := by
        gcongr; exact tsum_zpow_two_mul_measure_lt_le (measurable_lusinAreaFunctional hF)
    _ = 16 * (D : ℝ≥0∞) ^ 3 * (∫⁻ x, lusinAreaFunctional μ F x ∂μ) *
          carlesonNorm (tentL2Measure μ G) μ ^ (1 / 2 : ℝ) := by ring

/-- **Coifman–Meyer–Stein `T¹₂`–`T^∞₂` duality inequality** (1985). On a space of homogeneous
type `(X, d, μ)` with doubling constant `D`, for any `F, G` with `‖F ·‖ₑ` and `‖G ·‖ₑ`
a.e. measurable with respect to `tentMeasure μ`,

`∫⁻ p, ‖F p‖ₑ * ‖G p‖ₑ ∂(tentMeasure μ) ≤ 16 D³ (∫⁻ x, A(F)(x) ∂μ) ‖tentL2Measure μ G‖_C^(1/2)`. -/
theorem lintegral_enorm_mul_le_lintegral_lusinAreaFunctional_mul_carlesonNorm
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (hD : IsDoubling μ D)
    {F : X × ℝ → E₁} {G : X × ℝ → E₂}
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) (tentMeasure μ))
    (hG : AEMeasurable (fun p => ‖G p‖ₑ) (tentMeasure μ)) :
    ∫⁻ p, ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ ≤
      16 * (D : ℝ≥0∞) ^ 3 * (∫⁻ x, lusinAreaFunctional μ F x ∂μ) *
        carlesonNorm (tentL2Measure μ G) μ ^ (1 / 2 : ℝ) := by
  have : SecondCountableTopology X := secondCountableTopology_of_isDoubling hD
  have : SFinite μ := inferInstance
  rcases eq_or_ne (carlesonNorm (tentL2Measure μ G) μ) 0 with hG0 | hG0
  · simp [lintegral_enorm_mul_eq_zero_of_carlesonNorm_zero hD hF hG hG0]
  rcases eq_or_ne (∫⁻ x, lusinAreaFunctional μ F x ∂μ) 0 with hF0 | hF0
  · simp [lintegral_enorm_mul_eq_zero_of_lusinArea_zero hD hF hG hF0]
  have hD0 : (D : ℝ≥0∞) ≠ 0 := fun hDz => by
    have hD' : D = 0 := by exact_mod_cast hDz
    rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
    · exact hF0 (by simp)
    · have hle := hD.measure_ball_two_mul_le x₀ 1
      rw [hD'] at hle; simp only [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero] at hle
      exact (measure_ball_pos μ x₀ (by norm_num : (0 : ℝ) < 2 * 1)).ne' hle
  rcases eq_or_ne (carlesonNorm (tentL2Measure μ G) μ) ∞ with hGtop | hGtop
  · rw [hGtop, ENNReal.top_rpow_of_pos (by norm_num),
      ENNReal.mul_top (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hD0)) hF0)]
    exact le_top
  rcases eq_or_ne (∫⁻ x, lusinAreaFunctional μ F x ∂μ) ∞ with hFtop | hFtop
  · rw [hFtop, ENNReal.mul_top (mul_ne_zero (by norm_num) (pow_ne_zero 3 hD0)),
      ENNReal.top_mul (ENNReal.rpow_pos (pos_iff_ne_zero.2 hG0) hGtop).ne']
    exact le_top
  exact lintegral_enorm_mul_le_of_finite hD hF hG hGtop hFtop

/-- Bundled `T¹₂`–`T^∞₂` pairing: if `F ∈ T¹₂` and `G ∈ T^∞₂`, then `‖F ·‖ₑ * ‖G ·‖ₑ` has
finite integral against `tentMeasure μ`. -/
theorem MemTentOne.lintegral_enorm_mul_lt_top
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (hD : IsDoubling μ D)
    {F : X × ℝ → E₁} {G : X × ℝ → E₂}
    (hF : MemTentOne μ F) (hG : MemTentInfty μ G) :
    ∫⁻ p, ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ < ∞ := by
  obtain ⟨hF_meas, hF_lt⟩ := memTentOne_iff.1 hF
  obtain ⟨hG_meas, hG_car⟩ := memTentInfty_iff.1 hG
  exact (lintegral_enorm_mul_le_lintegral_lusinAreaFunctional_mul_carlesonNorm
      hD hF_meas hG_meas).trans_lt <|
    ENNReal.mul_lt_top
      (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (by norm_num) (ENNReal.pow_lt_top ENNReal.coe_lt_top))
        hF_lt)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hG_car.carlesonNorm_ne_top)

end Duality

end TauCeti.Carleson
