/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Extrapolation.RubioDeFrancia
public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Jones's factorization theorem and maximal-function extrapolation

This file instantiates the abstract Rubio de Francia algorithm and extrapolation theory of
`TauCeti.MeasureTheory.Integral.Extrapolation.RubioDeFrancia` for the uncentred Hardy–Littlewood
maximal function `TauCeti.uncenteredMaximalFunction`, and proves **Jones's factorization
theorem** in both directions.

## Main declarations

* `TauCeti.uncenteredMaximalFunction_const_mul`: positive homogeneity of `M_u` for finite
  scalars.
* `TauCeti.uncenteredMaximalFunction_tsum_le`: countable subadditivity of `M_u`.
* `TauCeti.uncenteredMaximalFunction_rpow_tsum_le`: `Lᵃ`-Minkowski countable subadditivity of
  `u ↦ (M_u (u ^ a)) ^ (1 / a)` for `1 ≤ a`.
* `TauCeti.setLAverage_mul_setLAverage_rpow_le_of_uncenteredMaximalFunction_le` and
  `TauCeti.setLAverage_mul_setLAverage_dual_rpow_le_of_uncenteredMaximalFunction_le`: the
  reverse direction of Jones's factorization — if `M_u w₀ ≤ C₀ * w₀` and `M_u w₁ ≤ C₁ * w₁`,
  then `w = w₀ * w₁ ^ (1 - p)` satisfies the quantitative `A_p` ball-average bound with
  constant `C₀ * C₁ ^ (p - 1)`.
* `TauCeti.exists_jones_factorization_of_eLpNorm_uncenteredMaximalFunction_le`: **Jones's
  factorization theorem** (forward direction via the Rubio de Francia algorithm) — if `M_u` is
  bounded on `Lᵖ(w dμ)` and `L^{p'}(w^{1 - p'} dμ)` on a σ-finite space, then
  `w = w₀ * w₁ ^ (1 - p)` a.e. for `M_u`-`A₁` weights `w₀, w₁`.
* `TauCeti.lintegral_rpow_mul_le_of_uncenteredMaximalFunction_extrapolation`: Rubio de Francia
  extrapolation for `TauCeti.uncenteredMaximalFunction` stated directly with the classical
  `A_{p₀}` ball-average hypothesis.

## References

* P. W. Jones, *Factorization of `A_p` weights*, Ann. of Math. (2) **111** (1980), 511–530.
* R. R. Coifman, P. W. Jones, and J. L. Rubio de Francia, *Constructive decomposition of `BMO`
  functions and factorization of `A_p` weights*, Proc. Amer. Math. Soc. **87** (1983), 675–676.
* J. L. Rubio de Francia, *Factorization theory and `A_p` weights*, Amer. J. Math. **106**
  (1984), 533–547.
* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Springer GTM 250, 2014, §§7.5–7.6.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal

section Sublinearity

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}

/-- Positive homogeneity of `TauCeti.uncenteredMaximalFunction` for finite `ℝ≥0∞` scalars. -/
theorem uncenteredMaximalFunction_const_mul (μ : Measure X) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (f : X → ℝ≥0∞) (x : X) :
    uncenteredMaximalFunction μ (fun y ↦ c * f y) x = c * uncenteredMaximalFunction μ f x := by
  simp_rw [uncenteredMaximalFunction_def, eNorm_eq_self]
  rw [ENNReal.mul_iSup]
  congr 1; ext y
  rw [ENNReal.mul_iSup]
  congr 1; ext r
  rw [ENNReal.mul_iSup]
  congr 1; ext _
  rw [setLAverage_eq, setLAverage_eq, lintegral_const_mul' c f hc, mul_div_assoc]

/-- Countable subadditivity of `TauCeti.uncenteredMaximalFunction` for sequences of a.e.
measurable `ℝ≥0∞`-valued functions. -/
theorem uncenteredMaximalFunction_tsum_le {ι : Type*} [Countable ι] (μ : Measure X)
    {f : ι → X → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) μ) (x : X) :
    uncenteredMaximalFunction μ (fun y ↦ ∑' i, f i y) x ≤
      ∑' i, uncenteredMaximalFunction μ (f i) x := by
  refine uncenteredMaximalFunction_le fun y r hx ↦ ?_
  simp only [eNorm_eq_self]
  rw [setLAverage_eq, lintegral_tsum fun i ↦ (hf i).restrict, ENNReal.div_eq_inv_mul,
    ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun i ↦ by
    simpa only [setLAverage_eq, ENNReal.div_eq_inv_mul, eNorm_eq_self] using
      setLAverage_le_uncenteredMaximalFunction μ (f i) hx

/-- `Lᵃ`-Minkowski countable subadditivity of `u ↦ (M_u (u ^ a)) ^ (1 / a)` for `1 ≤ a`. -/
theorem uncenteredMaximalFunction_rpow_tsum_le {ι : Type*} [Countable ι] (μ : Measure X)
    {a : ℝ} (ha : 1 ≤ a) {f : ι → X → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) μ) (x : X) :
    (uncenteredMaximalFunction μ (fun y ↦ (∑' i, f i y) ^ a) x) ^ (1 / a) ≤
      ∑' i, (uncenteredMaximalFunction μ (fun y ↦ f i y ^ a) x) ^ (1 / a) := by
  -- Step 1: Reduce to bounding each ball average by the `Lᵃ`-Minkowski inequality.
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have ha_ne0 : ENNReal.ofReal a ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr ha0
  have ha1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal ha
  rw [uncenteredMaximalFunction_def, ENNReal.iSup_rpow_of_pos (by positivity)]
  refine iSup_le fun y ↦ ?_
  rw [ENNReal.iSup_rpow_of_pos (by positivity)]
  refine iSup_le fun r ↦ ?_
  rw [ENNReal.iSup_rpow_of_pos (by positivity)]
  refine iSup_le fun hx ↦ ?_
  simp only [eNorm_eq_self]
  rcases eq_or_ne (μ (ball y r)) 0 with hμ0 | _hμ0
  · rw [setLAverage_eq, setLIntegral_measure_zero _ _ hμ0, ENNReal.zero_div,
      ENNReal.zero_rpow_of_pos (by positivity)]
    exact zero_le
  rcases eq_or_ne (μ (ball y r)) ∞ with hμtop | _hμtop
  · rw [setLAverage_eq, hμtop, ENNReal.div_top, ENNReal.zero_rpow_of_pos (by positivity)]
    exact zero_le
  set ν : Measure X := (μ (ball y r))⁻¹ • μ.restrict (ball y r)
  have hν_eq : ∀ u : X → ℝ≥0∞, AEMeasurable u μ →
      (⨍⁻ z in ball y r, u z ^ a ∂μ) ^ (1 / a) = eLpNorm u (ENNReal.ofReal a) ν := by
    intro u hu
    have huν : AEMeasurable u ν :=
      hu.restrict.mono_ac (Measure.AbsolutelyContinuous.rfl.smul_left _)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal ha_ne0 ENNReal.ofReal_ne_top
        huν.aestronglyMeasurable,
      ENNReal.toReal_ofReal ha0.le]
    simp only [eNorm_eq_self, ν, lintegral_smul_measure, smul_eq_mul, setLAverage_eq,
      ENNReal.div_eq_inv_mul]
  have htsum_meas : AEMeasurable (fun z ↦ ∑' i, f i z) μ := by
    have := Encodable.ofCountable ι
    set s : ℕ → Finset ι := fun n ↦
      (Finset.range n).preimage Encodable.encode Encodable.encode_injective.injOn
    have hs : ∀ t : Finset ι, ∃ n, t ⊆ s n := fun t ↦
      ⟨t.sup Encodable.encode + 1, fun i hi ↦ by
        simpa [s, Nat.lt_succ_iff] using Finset.le_sup (f := Encodable.encode) hi⟩
    have hrew : (fun z ↦ ∑' i, f i z) = fun z ↦ ⨆ n, ∑ i ∈ s n, f i z := by
      ext z; exact tsum_eq_iSup_sum' s hs
    exact hrew ▸ AEMeasurable.iSup fun n ↦ Finset.aemeasurable_fun_sum _ fun i _ ↦ hf i
  calc (⨍⁻ z in ball y r, (∑' i, f i z) ^ a ∂μ) ^ (1 / a)
      = eLpNorm (fun z ↦ ∑' i, f i z) (ENNReal.ofReal a) ν := hν_eq _ htsum_meas
    _ ≤ ∑' i, eLpNorm (f i) (ENNReal.ofReal a) ν :=
        eLpNorm_tsum_le (fun i ↦ (hf i).restrict.mono_ac
          (Measure.AbsolutelyContinuous.rfl.smul_left _)) ha1
    _ = ∑' i, (⨍⁻ z in ball y r, f i z ^ a ∂μ) ^ (1 / a) :=
        tsum_congr fun i ↦ (hν_eq (f i) (hf i)).symm
    _ ≤ ∑' i, (uncenteredMaximalFunction μ (fun z ↦ f i z ^ a) x) ^ (1 / a) :=
        tsum_le_tsum fun i ↦ ENNReal.rpow_le_rpow
          (by simpa only [eNorm_eq_self] using
            setLAverage_le_uncenteredMaximalFunction μ (fun z ↦ f i z ^ a) hx)
          (by positivity)

/-- If every open ball has finite measure and `u` has nonzero integral, then
`uncenteredMaximalFunction μ u` is strictly positive everywhere. -/
theorem uncenteredMaximalFunction_pos_of_lintegral_ne_zero
    (hball : ∀ y (r : ℝ), μ (ball y r) ≠ ∞) {u : X → ℝ≥0∞}
    (hu : ∫⁻ z, u z ∂μ ≠ 0) (x : X) :
    0 < uncenteredMaximalFunction μ u x := by
  have hcover : (⋃ n : ℕ, ball x ((n : ℝ) + 1)) = univ := by
    ext z
    simp only [mem_iUnion, mem_ball, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt (dist z x)
    exact ⟨n, by linarith⟩
  have hex : ∃ n : ℕ, ∫⁻ z in ball x ((n : ℝ) + 1), u z ∂μ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hu
    have hle : ∫⁻ z, u z ∂μ ≤ ∑' n : ℕ, ∫⁻ z in ball x ((n : ℝ) + 1), u z ∂μ := by
      rw [← setLIntegral_univ, ← hcover]
      exact lintegral_iUnion_le _ _
    simp only [hall, tsum_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
  obtain ⟨n, hn⟩ := hex
  have hmem : x ∈ ball x ((n : ℝ) + 1) := mem_ball_self (by positivity)
  have havg : 0 < ⨍⁻ z in ball x ((n : ℝ) + 1), u z ∂μ := by
    rw [setLAverage_eq]
    exact ENNReal.div_pos hn (hball x ((n : ℝ) + 1))
  exact havg.trans_le (by simpa only [eNorm_eq_self] using
    setLAverage_le_uncenteredMaximalFunction μ u hmem)

/-- **Trichotomy for `M_u`-`A₁` weights.** If every open ball has finite measure and
`M_u u ≤ C * u` everywhere with `C ≠ ∞`, then either `u = 0` a.e., or `u = ∞` everywhere,
or `0 < u x < ∞` almost everywhere. -/
theorem ae_eq_zero_or_eq_top_or_ae_pos_and_ne_top_of_uncenteredMaximalFunction_le
    [OpensMeasurableSpace X]
    (hball : ∀ y (r : ℝ), μ (ball y r) ≠ ∞) {C : ℝ≥0∞} (hC : C ≠ ∞)
    {u : X → ℝ≥0∞} (hu : AEMeasurable u μ)
    (hA1 : ∀ x, uncenteredMaximalFunction μ u x ≤ C * u x) :
    (u =ᵐ[μ] 0) ∨ (∀ x, u x = ∞) ∨ (∀ᵐ x ∂μ, 0 < u x ∧ u x ≠ ∞) := by
  by_cases h0 : ∫⁻ z, u z ∂μ = 0
  · exact Or.inl ((lintegral_eq_zero_iff' hu).mp h0)
  have hpos : ∀ x, 0 < u x := fun x ↦ by
    have hM := uncenteredMaximalFunction_pos_of_lintegral_ne_zero hball h0 x
    have hCu : 0 < C * u x := hM.trans_le (hA1 x)
    exact pos_iff_ne_zero.mpr (right_ne_zero_of_mul hCu.ne')
  by_cases hμtop : μ {z | u z = ∞} = 0
  · refine Or.inr (Or.inr ?_)
    have hne : ∀ᵐ x ∂μ, u x ≠ ∞ := by
      rwa [ae_iff, show {a | ¬u a ≠ ∞} = {z | u z = ∞} by ext; simp]
    exact hne.mono fun x hx ↦ ⟨hpos x, hx⟩
  · refine Or.inr (Or.inl fun x ↦ ?_)
    have hcover : (⋃ n : ℕ, {z | u z = ∞} ∩ ball x ((n : ℝ) + 1)) = {z | u z = ∞} := by
      ext z; simp only [mem_iUnion, mem_inter_iff, mem_ball, mem_ofPred_eq]
      constructor
      · rintro ⟨_, hz, _⟩; exact hz
      · intro hz
        obtain ⟨n, hn⟩ := exists_nat_gt (dist z x)
        exact ⟨n, hz, by linarith⟩
    have hex : ∃ n : ℕ, μ ({z | u z = ∞} ∩ ball x ((n : ℝ) + 1)) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hμtop
      rw [← hcover]
      exact measure_iUnion_null hall
    obtain ⟨n, hn⟩ := hex
    have hinf : ∫⁻ z in ball x ((n : ℝ) + 1), u z ∂μ = ∞ := by
      have hle := mul_meas_ge_le_lintegral₀
        (μ := μ.restrict (ball x ((n : ℝ) + 1))) hu.restrict (∞ : ℝ≥0∞)
      rw [Measure.restrict_apply' measurableSet_ball] at hle
      have hset : {z | (∞ : ℝ≥0∞) ≤ u z} = {z | u z = ∞} := by
        ext z; simp [top_le_iff]
      rw [hset, ENNReal.top_mul hn] at hle
      exact top_le_iff.mp hle
    have hMtop : uncenteredMaximalFunction μ u x = ∞ := by
      have hmem : x ∈ ball x ((n : ℝ) + 1) := mem_ball_self (by positivity)
      have havg : ⨍⁻ z in ball x ((n : ℝ) + 1), u z ∂μ = ∞ := by
        rw [setLAverage_eq, hinf, ENNReal.top_div_of_ne_top (hball x ((n : ℝ) + 1))]
      exact top_le_iff.mp (havg ▸ (by simpa only [eNorm_eq_self] using
        setLAverage_le_uncenteredMaximalFunction μ u hmem))
    have hCu := hA1 x
    rw [hMtop, top_le_iff] at hCu
    by_contra hux
    exact ENNReal.mul_ne_top hC hux hCu

end Sublinearity

section ReverseJones

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X}

private theorem setLAverage_eq_zero_of_ae_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} {f : X → ℝ≥0∞} (hf : ∀ᵐ z ∂(μ.restrict s), f z = 0) :
    ⨍⁻ z in s, f z ∂μ = 0 := by
  rw [setLAverage_eq, (lintegral_congr_ae hf).trans lintegral_zero, ENNReal.zero_div]

private theorem ennreal_rpow_le_rpow_of_nonpos_aux {a b : ℝ≥0∞} {r : ℝ} (h : a ≤ b) (hr : r ≤ 0) :
    b ^ r ≤ a ^ r := by
  rw [show b ^ r = (b ^ (-r))⁻¹ by rw [← ENNReal.rpow_neg, neg_neg],
    show a ^ r = (a ^ (-r))⁻¹ by rw [← ENNReal.rpow_neg, neg_neg]]
  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow h (neg_nonneg.mpr hr))

/-- **Reverse direction of Jones's factorization** (quantitative `A_p` ball-average bound).
If `M_u w₀ ≤ C₀ * w₀` and `M_u w₁ ≤ C₁ * w₁` a.e. with `C₀, C₁ ≠ ∞`, then for every
`1 < p < ∞` with Hölder conjugate `q` and every open ball `B = ball y r`,

`(⨍⁻ z in B, w₀ z * w₁ z ^ (1 - p) ∂μ) * (⨍⁻ z in B, w₀ z ^ (1 - q) * w₁ z ∂μ) ^ (p - 1)`
`≤ C₀ * C₁ ^ (p - 1)`. -/
theorem setLAverage_mul_setLAverage_rpow_le_of_uncenteredMaximalFunction_le
    {p q : ℝ} (hpq : p.HolderConjugate q) {C₀ C₁ : ℝ≥0∞} (hC₀ : C₀ ≠ ∞) (hC₁ : C₁ ≠ ∞)
    {w₀ w₁ : X → ℝ≥0∞} (hw₀ : AEMeasurable w₀ μ) (hw₁ : AEMeasurable w₁ μ)
    (hA₀ : ∀ᵐ x ∂μ, uncenteredMaximalFunction μ w₀ x ≤ C₀ * w₀ x)
    (hA₁ : ∀ᵐ x ∂μ, uncenteredMaximalFunction μ w₁ x ≤ C₁ * w₁ x)
    (y : X) (r : ℝ) :
    (⨍⁻ z in ball y r, w₀ z * w₁ z ^ (1 - p) ∂μ) *
      (⨍⁻ z in ball y r, w₀ z ^ (1 - q) * w₁ z ∂μ) ^ (p - 1) ≤
      C₀ * C₁ ^ (p - 1) := by
  have hp1 : 1 < p := hpq.lt
  have hq1 : 1 < q := hpq.symm.lt
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  set B := ball y r
  rcases eq_or_ne (μ B) 0 with hμ0 | _hμ0
  · simp [setLAverage_eq, setLIntegral_measure_zero _ _ hμ0]
  rcases eq_or_ne (μ B) ∞ with hμtop | hμtop
  · simp [setLAverage_eq, hμtop]
  -- Step 1: On `B`, the averages `a₀ = ⨍⁻_B w₀` and `a₁ = ⨍⁻_B w₁` satisfy
  -- `a₀ ≤ C₀ * w₀ z` and `a₁ ≤ C₁ * w₁ z` for a.e. `z ∈ B`.
  have hB_ae0 : ∀ᵐ z ∂(μ.restrict B), ⨍⁻ u in B, w₀ u ∂μ ≤ C₀ * w₀ z := by
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [hA₀] with z hz hzB
    have h := setLAverage_le_uncenteredMaximalFunction μ w₀ hzB
    simp only [eNorm_eq_self] at h
    exact h.trans hz
  have hB_ae1 : ∀ᵐ z ∂(μ.restrict B), ⨍⁻ u in B, w₁ u ∂μ ≤ C₁ * w₁ z := by
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [hA₁] with z hz hzB
    have h := setLAverage_le_uncenteredMaximalFunction μ w₁ hzB
    simp only [eNorm_eq_self] at h
    exact h.trans hz
  -- Step 2: Dispose of the degenerate cases where `a₀` or `a₁` is `0` or `∞`.
  set a₀ := ⨍⁻ u in B, w₀ u ∂μ
  set a₁ := ⨍⁻ u in B, w₁ u ∂μ
  rcases eq_or_ne a₀ 0 with ha₀0 | ha₀0
  · have hw₀0 : ∀ᵐ z ∂(μ.restrict B), w₀ z = 0 := by
      have hint0 : ∫⁻ u in B, w₀ u ∂μ = 0 := by
        dsimp only [a₀] at ha₀0; rw [setLAverage_eq, ENNReal.div_eq_zero_iff] at ha₀0
        exact ha₀0.resolve_right hμtop
      exact (lintegral_eq_zero_iff' hw₀.restrict).mp hint0
    have havg0 : ⨍⁻ z in B, w₀ z * w₁ z ^ (1 - p) ∂μ = 0 :=
      setLAverage_eq_zero_of_ae_zero (hw₀0.mono fun z hz ↦ by simp [hz])
    simp [havg0]
  rcases eq_or_ne a₁ 0 with ha₁0 | ha₁0
  · have hw₁0 : ∀ᵐ z ∂(μ.restrict B), w₁ z = 0 := by
      have hint0 : ∫⁻ u in B, w₁ u ∂μ = 0 := by
        dsimp only [a₁] at ha₁0; rw [setLAverage_eq, ENNReal.div_eq_zero_iff] at ha₁0
        exact ha₁0.resolve_right hμtop
      exact (lintegral_eq_zero_iff' hw₁.restrict).mp hint0
    have havg1 : ⨍⁻ z in B, w₀ z ^ (1 - q) * w₁ z ∂μ = 0 :=
      setLAverage_eq_zero_of_ae_zero (hw₁0.mono fun z hz ↦ by simp [hz])
    rw [havg1, ENNReal.zero_rpow_of_pos hp_sub, mul_zero]
    exact zero_le
  rcases eq_or_ne a₀ ∞ with ha₀top | ha₀top
  · have hw₀top : ∀ᵐ z ∂(μ.restrict B), w₀ z = ∞ := by
      filter_upwards [hB_ae0] with z hz
      rw [ha₀top, top_le_iff] at hz
      by_contra hzt; exact ENNReal.mul_ne_top hC₀ hzt hz
    have havg1 : ⨍⁻ z in B, w₀ z ^ (1 - q) * w₁ z ∂μ = 0 :=
      setLAverage_eq_zero_of_ae_zero
        (hw₀top.mono fun z hz ↦ by rw [hz, ENNReal.top_rpow_of_neg (by linarith), zero_mul])
    rw [havg1, ENNReal.zero_rpow_of_pos hp_sub, mul_zero]
    exact zero_le
  rcases eq_or_ne a₁ ∞ with ha₁top | ha₁top
  · have hw₁top : ∀ᵐ z ∂(μ.restrict B), w₁ z = ∞ := by
      filter_upwards [hB_ae1] with z hz
      rw [ha₁top, top_le_iff] at hz
      by_contra hzt; exact ENNReal.mul_ne_top hC₁ hzt hz
    have havg0 : ⨍⁻ z in B, w₀ z * w₁ z ^ (1 - p) ∂μ = 0 :=
      setLAverage_eq_zero_of_ae_zero
        (hw₁top.mono fun z hz ↦ by rw [hz, ENNReal.top_rpow_of_neg (by linarith), mul_zero])
    simp [havg0]
  -- Step 3: Main case `0 < a₀, a₁ < ∞`; bound each average using `a₀ / C₀ ≤ w₀` and `a₁ / C₁ ≤ w₁`.
  have hd0 : (a₀ / C₀) ^ (1 - q) = a₀ ^ (1 - q) * C₀ ^ (q - 1) := by
    rw [ENNReal.div_eq_inv_mul,
      ENNReal.mul_rpow_of_ne_zero (ENNReal.inv_ne_zero.mpr hC₀) ha₀0,
      ENNReal.inv_rpow, ← ENNReal.rpow_neg, neg_sub, mul_comm]
  have hd1 : (a₁ / C₁) ^ (1 - p) = a₁ ^ (1 - p) * C₁ ^ (p - 1) := by
    rw [ENNReal.div_eq_inv_mul,
      ENNReal.mul_rpow_of_ne_zero (ENNReal.inv_ne_zero.mpr hC₁) ha₁0,
      ENNReal.inv_rpow, ← ENNReal.rpow_neg, neg_sub, mul_comm]
  have hd0_top : (a₀ / C₀) ^ (1 - q) ≠ ∞ := by
    rw [hd0]
    refine ENNReal.mul_ne_top ?_ (ENNReal.rpow_ne_top_of_nonneg (by linarith) hC₀)
    rw [← neg_neg (1 - q), ENNReal.rpow_neg]
    exact ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos (pos_iff_ne_zero.mpr ha₀0) ha₀top).ne'
  have hd1_top : (a₁ / C₁) ^ (1 - p) ≠ ∞ := by
    rw [hd1]
    refine ENNReal.mul_ne_top ?_ (ENNReal.rpow_ne_top_of_nonneg (by linarith) hC₁)
    rw [← neg_neg (1 - p), ENNReal.rpow_neg]
    exact ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos (pos_iff_ne_zero.mpr ha₁0) ha₁top).ne'
  have hbound0 : ⨍⁻ z in B, w₀ z * w₁ z ^ (1 - p) ∂μ ≤ a₀ * (a₁ / C₁) ^ (1 - p) := by
    have hle : ∀ᵐ z ∂(μ.restrict B), w₀ z * w₁ z ^ (1 - p) ≤ w₀ z * (a₁ / C₁) ^ (1 - p) := by
      filter_upwards [hB_ae1] with z hz
      have hdiv : a₁ / C₁ ≤ w₁ z := ENNReal.div_le_of_le_mul' hz
      refine mul_le_mul_right ?_ (w₀ z)
      exact ennreal_rpow_le_rpow_of_nonpos_aux hdiv (by linarith)
    calc ⨍⁻ z in B, w₀ z * w₁ z ^ (1 - p) ∂μ
        ≤ ⨍⁻ z in B, w₀ z * (a₁ / C₁) ^ (1 - p) ∂μ := by
          rw [setLAverage_eq, setLAverage_eq]
          exact ENNReal.div_le_div_right (lintegral_mono_ae hle) _
      _ = a₀ * (a₁ / C₁) ^ (1 - p) := by
          dsimp only [a₀]
          rw [setLAverage_eq, setLAverage_eq, lintegral_mul_const' _ _ hd1_top,
            ENNReal.div_eq_inv_mul, ← mul_assoc, ← ENNReal.div_eq_inv_mul]
  have hbound1 : ⨍⁻ z in B, w₀ z ^ (1 - q) * w₁ z ∂μ ≤ (a₀ / C₀) ^ (1 - q) * a₁ := by
    have hle : ∀ᵐ z ∂(μ.restrict B), w₀ z ^ (1 - q) * w₁ z ≤ (a₀ / C₀) ^ (1 - q) * w₁ z := by
      filter_upwards [hB_ae0] with z hz
      have hdiv : a₀ / C₀ ≤ w₀ z := ENNReal.div_le_of_le_mul' hz
      refine mul_le_mul_left ?_ (w₁ z)
      exact ennreal_rpow_le_rpow_of_nonpos_aux hdiv (by linarith)
    calc ⨍⁻ z in B, w₀ z ^ (1 - q) * w₁ z ∂μ
        ≤ ⨍⁻ z in B, (a₀ / C₀) ^ (1 - q) * w₁ z ∂μ := by
          rw [setLAverage_eq, setLAverage_eq]
          exact ENNReal.div_le_div_right (lintegral_mono_ae hle) _
      _ = (a₀ / C₀) ^ (1 - q) * a₁ := by
          dsimp only [a₁]
          rw [setLAverage_eq, setLAverage_eq, lintegral_const_mul' _ _ hd0_top, mul_div_assoc]
  have h1q : (1 - q) * (p - 1) = -1 := by
    have hsum := hpq.inv_add_inv_eq_one
    have hp0 : 0 < p := hpq.pos
    have hq0 : 0 < q := hpq.symm.pos
    field_simp [hp0.ne', hq0.ne'] at hsum ⊢
    nlinarith
  calc (⨍⁻ z in B, w₀ z * w₁ z ^ (1 - p) ∂μ) *
        (⨍⁻ z in B, w₀ z ^ (1 - q) * w₁ z ∂μ) ^ (p - 1)
      ≤ (a₀ * (a₁ / C₁) ^ (1 - p)) * ((a₀ / C₀) ^ (1 - q) * a₁) ^ (p - 1) := by gcongr
    _ = C₀ * C₁ ^ (p - 1) := by
        rw [hd0, hd1, ENNReal.mul_rpow_of_nonneg _ _ hp_sub.le,
          ENNReal.mul_rpow_of_nonneg _ _ hp_sub.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          h1q, show (q - 1) * (p - 1) = 1 by linarith, ENNReal.rpow_one, ENNReal.rpow_neg_one]
        have ha1c : a₁ ^ (1 - p) * a₁ ^ (p - 1) = 1 := by
          rw [← ENNReal.rpow_add _ _ ha₁0 ha₁top, show (1 - p) + (p - 1) = 0 by ring,
            ENNReal.rpow_zero]
        calc a₀ * (a₁ ^ (1 - p) * C₁ ^ (p - 1)) * (a₀⁻¹ * C₀ * a₁ ^ (p - 1))
            = (a₀ * a₀⁻¹) * (a₁ ^ (1 - p) * a₁ ^ (p - 1)) * (C₀ * C₁ ^ (p - 1)) := by ring
          _ = C₀ * C₁ ^ (p - 1) := by
              rw [ENNReal.mul_inv_cancel ha₀0 ha₀top, ha1c, one_mul, one_mul]

/-- The dual-weight form of `setLAverage_mul_setLAverage_rpow_le_of_uncenteredMaximalFunction_le`
for `w = w₀ * w₁ ^ (1 - p)` when `0 < w₀` and `0 < w₁ < ∞` a.e. -/
theorem setLAverage_mul_setLAverage_dual_rpow_le_of_uncenteredMaximalFunction_le
    {p q : ℝ} (hpq : p.HolderConjugate q) {C₀ C₁ : ℝ≥0∞} (hC₀ : C₀ ≠ ∞) (hC₁ : C₁ ≠ ∞)
    {w₀ w₁ : X → ℝ≥0∞} (hw₀ : AEMeasurable w₀ μ) (hw₁ : AEMeasurable w₁ μ)
    (hw₀_pos : ∀ᵐ x ∂μ, 0 < w₀ x)
    (hw₁_pos : ∀ᵐ x ∂μ, 0 < w₁ x) (hw₁_top : ∀ᵐ x ∂μ, w₁ x ≠ ∞)
    (hA₀ : ∀ᵐ x ∂μ, uncenteredMaximalFunction μ w₀ x ≤ C₀ * w₀ x)
    (hA₁ : ∀ᵐ x ∂μ, uncenteredMaximalFunction μ w₁ x ≤ C₁ * w₁ x)
    (y : X) (r : ℝ) :
    (⨍⁻ z in ball y r, w₀ z * w₁ z ^ (1 - p) ∂μ) *
      (⨍⁻ z in ball y r, (w₀ z * w₁ z ^ (1 - p)) ^ (1 - q) ∂μ) ^ (p - 1) ≤
      C₀ * C₁ ^ (p - 1) := by
  have h1p1q : (1 - p) * (1 - q) = 1 := by
    have hsum := hpq.inv_add_inv_eq_one
    have hp0 : 0 < p := hpq.pos
    have hq0 : 0 < q := hpq.symm.pos
    field_simp [hp0.ne', hq0.ne'] at hsum ⊢
    nlinarith
  have hcongr : (fun z ↦ (w₀ z * w₁ z ^ (1 - p)) ^ (1 - q)) =ᵐ[μ.restrict (ball y r)]
      fun z ↦ w₀ z ^ (1 - q) * w₁ z := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hw₀_pos, hw₁_pos, hw₁_top] with z h0p h1p h1t
    have h1p' : w₁ z ^ (1 - p) ≠ 0 := (ENNReal.rpow_pos h1p h1t).ne'
    rw [ENNReal.mul_rpow_of_ne_zero h0p.ne' h1p', ← ENNReal.rpow_mul, h1p1q, ENNReal.rpow_one]
  have havg : ⨍⁻ z in ball y r, (w₀ z * w₁ z ^ (1 - p)) ^ (1 - q) ∂μ =
      ⨍⁻ z in ball y r, w₀ z ^ (1 - q) * w₁ z ∂μ := by
    rw [setLAverage_eq, setLAverage_eq, lintegral_congr_ae hcongr]
  rw [havg]
  exact setLAverage_mul_setLAverage_rpow_le_of_uncenteredMaximalFunction_le hpq hC₀ hC₁
    hw₀ hw₁ hA₀ hA₁ y r

end ReverseJones

section ForwardJones

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X}

/-- Helper: `Lˢ(μ)` boundedness of the first Jones factorization operator `T₁`. -/
private theorem jones_op_one_eLpNorm_le {p q s : ℝ} (hpq : p.HolderConjugate q) (hs0 : 0 < s)
    {w : X → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_top : ∀ᵐ x ∂μ, w x ≠ ∞) {K₂ : ℝ≥0∞}
    (hM_dual : ∀ u : X → ℝ≥0∞, AEMeasurable u (μ.withDensity fun x ↦ w x ^ (1 - q)) →
      eLpNorm (uncenteredMaximalFunction μ u) (ENNReal.ofReal q)
          (μ.withDensity fun x ↦ w x ^ (1 - q)) ≤
        K₂ * eLpNorm u (ENNReal.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q)))
    {u : X → ℝ≥0∞} (hu : AEMeasurable u μ) :
    eLpNorm (fun x ↦ w x ^ (-(1 / p) * (q / s)) *
        (uncenteredMaximalFunction μ (fun y ↦ (u y * w y ^ (1 / p * (q / s))) ^ (s / q)) x) ^
          (q / s)) (ENNReal.ofReal s) μ ≤
      K₂ ^ (q / s) * eLpNorm u (ENNReal.ofReal s) μ := by
  -- Step 1: Identify `eLpNorm (T₁ u) s μ` and `eLpNorm u s μ` with weighted `L^q(σ)` integrals.
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hs_ne0 : ENNReal.ofReal s ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hs0
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq0
  set σ : X → ℝ≥0∞ := fun x ↦ w x ^ (1 - q)
  have hσ_meas : AEMeasurable σ μ := hw.pow_const _
  set v : X → ℝ≥0∞ := fun y ↦ (u y * w y ^ (1 / p * (q / s))) ^ (s / q)
  have hv_meas : AEMeasurable v μ := (hu.mul (hw.pow_const _)).pow_const _
  have hT₁_meas : AEMeasurable (fun x ↦ w x ^ (-(1 / p) * (q / s)) *
      (uncenteredMaximalFunction μ v x) ^ (q / s)) μ :=
    (hw.pow_const _).mul ((measurable_uncenteredMaximalFunction μ v).aemeasurable.pow_const _)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hs_ne0 ENNReal.ofReal_ne_top
      hT₁_meas.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hs_ne0 ENNReal.ofReal_ne_top hu.aestronglyMeasurable,
    ENNReal.toReal_ofReal hs0.le]
  simp only [eNorm_eq_self]
  have hL : ∫⁻ x, (w x ^ (-(1 / p) * (q / s)) * uncenteredMaximalFunction μ v x ^ (q / s)) ^ s ∂μ =
      ∫⁻ x, uncenteredMaximalFunction μ v x ^ q * σ x ∂μ := by
    apply lintegral_congr; intro x; dsimp only [σ]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      div_mul_cancel₀ _ hs0.ne', mul_comm]
    congr 2
    have hsum := hpq.inv_add_inv_eq_one
    field_simp [hp0.ne', hq0.ne', hs0.ne'] at hsum ⊢; linarith
  have hR : ∫⁻ x, v x ^ q * σ x ∂μ = ∫⁻ x, u x ^ s ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hw_pos, hw_top] with x hx0 hxtop
    dsimp only [v, σ]
    rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hq0.ne', ENNReal.mul_rpow_of_nonneg _ _ hs0.le,
      ← ENNReal.rpow_mul, mul_assoc, ← ENNReal.rpow_add _ _ hx0.ne' hxtop]
    have hexp : 1 / p * (q / s) * s + (1 - q) = 0 := by
      have hsum := hpq.inv_add_inv_eq_one
      field_simp [hp0.ne', hq0.ne', hs0.ne'] at hsum ⊢; linarith
    rw [hexp, ENNReal.rpow_zero, mul_one]
  have hMq := hM_dual v (hv_meas.mono_ac (withDensity_absolutelyContinuous μ σ))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 ENNReal.ofReal_ne_top
      ((measurable_uncenteredMaximalFunction μ v).aemeasurable.mono_ac
        (withDensity_absolutelyContinuous μ σ)).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 ENNReal.ofReal_ne_top
      (hv_meas.mono_ac (withDensity_absolutelyContinuous μ σ)).aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le] at hMq
  simp only [eNorm_eq_self] at hMq
  rw [lintegral_withDensity_eq_lintegral_mul₀ hσ_meas
      ((measurable_uncenteredMaximalFunction μ v).aemeasurable.pow_const q),
    lintegral_withDensity_eq_lintegral_mul₀ hσ_meas (hv_meas.pow_const q)] at hMq
  have hMq' : (∫⁻ x, uncenteredMaximalFunction μ v x ^ q * σ x ∂μ) ^ (1 / q) ≤
      K₂ * (∫⁻ x, v x ^ q * σ x ∂μ) ^ (1 / q) := by
    have hcomm1 : (∫⁻ x, σ x * uncenteredMaximalFunction μ v x ^ q ∂μ) =
        ∫⁻ x, uncenteredMaximalFunction μ v x ^ q * σ x ∂μ :=
      lintegral_congr fun x ↦ mul_comm _ _
    have hcomm2 : (∫⁻ x, σ x * v x ^ q ∂μ) = ∫⁻ x, v x ^ q * σ x ∂μ :=
      lintegral_congr fun x ↦ mul_comm _ _
    simp only [Pi.mul_apply] at hMq; rwa [hcomm1, hcomm2] at hMq
  rw [hL]
  have hr := ENNReal.rpow_le_rpow hMq' (show 0 ≤ q / s by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show 1 / q * (q / s) = 1 / s by field_simp [hq0.ne', hs0.ne'], hR] at hr
  exact hr

/-- Helper: `Lˢ(μ)` boundedness of the second Jones factorization operator `T₂`. -/
private theorem jones_op_two_eLpNorm_le {p s : ℝ} (hp0 : 0 < p) (hs0 : 0 < s)
    {w : X → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_top : ∀ᵐ x ∂μ, w x ≠ ∞) {K₁ : ℝ≥0∞}
    (hM_primal : ∀ u : X → ℝ≥0∞, AEMeasurable u (μ.withDensity w) →
      eLpNorm (uncenteredMaximalFunction μ u) (ENNReal.ofReal p) (μ.withDensity w) ≤
        K₁ * eLpNorm u (ENNReal.ofReal p) (μ.withDensity w))
    {u : X → ℝ≥0∞} (hu : AEMeasurable u μ) :
    eLpNorm (fun x ↦ w x ^ (1 / p * (p / s)) *
        (uncenteredMaximalFunction μ (fun y ↦ (u y * w y ^ (-(1 / p) * (p / s))) ^ (s / p)) x) ^
          (p / s)) (ENNReal.ofReal s) μ ≤
      K₁ ^ (p / s) * eLpNorm u (ENNReal.ofReal s) μ := by
  -- Step 1: Identify `eLpNorm (T₂ u) s μ` and `eLpNorm u s μ` with weighted `L^p(w)` integrals.
  have hs_ne0 : ENNReal.ofReal s ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hs0
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  set v : X → ℝ≥0∞ := fun y ↦ (u y * w y ^ (-(1 / p) * (p / s))) ^ (s / p)
  have hv_meas : AEMeasurable v μ := (hu.mul (hw.pow_const _)).pow_const _
  have hT₂_meas : AEMeasurable (fun x ↦ w x ^ (1 / p * (p / s)) *
      (uncenteredMaximalFunction μ v x) ^ (p / s)) μ :=
    (hw.pow_const _).mul ((measurable_uncenteredMaximalFunction μ v).aemeasurable.pow_const _)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hs_ne0 ENNReal.ofReal_ne_top
      hT₂_meas.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hs_ne0 ENNReal.ofReal_ne_top hu.aestronglyMeasurable,
    ENNReal.toReal_ofReal hs0.le]
  simp only [eNorm_eq_self]
  have hL : ∫⁻ x, (w x ^ (1 / p * (p / s)) * uncenteredMaximalFunction μ v x ^ (p / s)) ^ s ∂μ =
      ∫⁻ x, uncenteredMaximalFunction μ v x ^ p * w x ∂μ := by
    apply lintegral_congr; intro x
    rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      div_mul_cancel₀ _ hs0.ne', mul_comm]
    congr 1
    have hexp : 1 / p * (p / s) * s = 1 := by field_simp [hp0.ne', hs0.ne']
    rw [hexp, ENNReal.rpow_one]
  have hR : ∫⁻ x, v x ^ p * w x ∂μ = ∫⁻ x, u x ^ s ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hw_pos, hw_top] with x hx0 hxtop
    dsimp only [v]
    rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hp0.ne', ENNReal.mul_rpow_of_nonneg _ _ hs0.le,
      ← ENNReal.rpow_mul, mul_assoc]
    have hexp : -(1 / p) * (p / s) * s = -1 := by field_simp [hp0.ne', hs0.ne']
    rw [hexp, ENNReal.rpow_neg_one, ENNReal.inv_mul_cancel hx0.ne' hxtop, mul_one]
  have hMp := hM_primal v (hv_meas.mono_ac (withDensity_absolutelyContinuous μ w))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
      ((measurable_uncenteredMaximalFunction μ v).aemeasurable.mono_ac
        (withDensity_absolutelyContinuous μ w)).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
      (hv_meas.mono_ac (withDensity_absolutelyContinuous μ w)).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le] at hMp
  simp only [eNorm_eq_self] at hMp
  rw [lintegral_withDensity_eq_lintegral_mul₀ hw
      ((measurable_uncenteredMaximalFunction μ v).aemeasurable.pow_const p),
    lintegral_withDensity_eq_lintegral_mul₀ hw (hv_meas.pow_const p)] at hMp
  have hMp' : (∫⁻ x, uncenteredMaximalFunction μ v x ^ p * w x ∂μ) ^ (1 / p) ≤
      K₁ * (∫⁻ x, v x ^ p * w x ∂μ) ^ (1 / p) := by
    have hcomm1 : (∫⁻ x, w x * uncenteredMaximalFunction μ v x ^ p ∂μ) =
        ∫⁻ x, uncenteredMaximalFunction μ v x ^ p * w x ∂μ :=
      lintegral_congr fun x ↦ mul_comm _ _
    have hcomm2 : (∫⁻ x, w x * v x ^ p ∂μ) = ∫⁻ x, v x ^ p * w x ∂μ :=
      lintegral_congr fun x ↦ mul_comm _ _
    simp only [Pi.mul_apply] at hMp; rwa [hcomm1, hcomm2] at hMp
  rw [hL]
  have hr := ENNReal.rpow_le_rpow hMp' (show 0 ≤ p / s by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show 1 / p * (p / s) = 1 / s by field_simp [hp0.ne', hs0.ne'], hR] at hr
  exact hr

/-- **Jones's factorization theorem** (forward direction via the Rubio de Francia algorithm;
Jones 1980, Coifman–Jones–Rubio de Francia 1983).

Let `μ` be a σ-finite measure on a pseudometric space with measurable open sets, `1 < p < ∞`
with Hölder conjugate `q`, and `w : X → ℝ≥0∞` an a.e. measurable weight with `0 < w < ∞`
a.e. Suppose `TauCeti.uncenteredMaximalFunction μ` is bounded on `Lᵖ(μ.withDensity w)` with
constant `K₁ ∈ (0, ∞)` and on `L^q(μ.withDensity (w ^ (1 - q)))` with constant
`K₂ ∈ (0, ∞)`. Setting `s = max p q` and `K = K₂ ^ (q / s) + K₁ ^ (p / s)`, there exist
a.e. measurable weights `w₀, w₁` with `0 < w₀, w₁ < ∞` a.e. such that:

1. `M_u w₀ ≤ (2 * K) ^ (s / q) * w₀` a.e.;
2. `M_u w₁ ≤ (2 * K) ^ (s / p) * w₁` a.e.;
3. `w = w₀ * w₁ ^ (1 - p)` a.e. -/
theorem exists_jones_factorization_of_eLpNorm_uncenteredMaximalFunction_le [SigmaFinite μ]
    {p q : ℝ} (hpq : p.HolderConjugate q)
    {w : X → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_top : ∀ᵐ x ∂μ, w x ≠ ∞)
    {K₁ K₂ : ℝ≥0∞} (hK₁0 : K₁ ≠ 0) (hK₁top : K₁ ≠ ∞) (hK₂top : K₂ ≠ ∞)
    (hM_primal : ∀ u : X → ℝ≥0∞, AEMeasurable u (μ.withDensity w) →
      eLpNorm (uncenteredMaximalFunction μ u) (ENNReal.ofReal p) (μ.withDensity w) ≤
        K₁ * eLpNorm u (ENNReal.ofReal p) (μ.withDensity w))
    (hM_dual : ∀ u : X → ℝ≥0∞, AEMeasurable u (μ.withDensity fun x ↦ w x ^ (1 - q)) →
      eLpNorm (uncenteredMaximalFunction μ u) (ENNReal.ofReal q)
          (μ.withDensity fun x ↦ w x ^ (1 - q)) ≤
        K₂ * eLpNorm u (ENNReal.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q))) :
    let s := max p q
    let K := K₂ ^ (q / s) + K₁ ^ (p / s)
    ∃ w₀ w₁ : X → ℝ≥0∞,
      AEMeasurable w₀ μ ∧ AEMeasurable w₁ μ ∧
      (∀ᵐ x ∂μ, 0 < w₀ x ∧ w₀ x ≠ ∞) ∧
      (∀ᵐ x ∂μ, 0 < w₁ x ∧ w₁ x ≠ ∞) ∧
      (∀ᵐ x ∂μ, uncenteredMaximalFunction μ w₀ x ≤ (2 * K) ^ (s / q) * w₀ x) ∧
      (∀ᵐ x ∂μ, uncenteredMaximalFunction μ w₁ x ≤ (2 * K) ^ (s / p) * w₁ x) ∧
      (∀ᵐ x ∂μ, w x = w₀ x * w₁ x ^ (1 - p)) := by
  intro s K
  have hp1 : 1 < p := hpq.lt
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hs1 : 1 < s := hp1.trans_le (le_max_left p q)
  have hs0 : 0 < s := by linarith
  have ha₁ : 1 ≤ s / q := (one_le_div hq0).mpr (le_max_right p q)
  have ha₂ : 1 ≤ s / p := (one_le_div hp0).mpr (le_max_left p q)
  have ha₁0 : 0 < s / q := by positivity
  have ha₂0 : 0 < s / p := by positivity
  have hs1' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hs1.le
  -- Step 1: Define the `Lˢ(μ)`-bounded sublinear operator `T = T₁ + T₂`.
  set T₁ : (X → ℝ≥0∞) → (X → ℝ≥0∞) := fun u x ↦
    w x ^ (-(1 / p) * (q / s)) *
      (uncenteredMaximalFunction μ (fun y ↦ (u y * w y ^ (1 / p * (q / s))) ^ (s / q)) x) ^ (q / s)
  set T₂ : (X → ℝ≥0∞) → (X → ℝ≥0∞) := fun u x ↦
    w x ^ (1 / p * (p / s)) *
      (uncenteredMaximalFunction μ
        (fun y ↦ (u y * w y ^ (-(1 / p) * (p / s))) ^ (s / p)) x) ^ (p / s)
  set T : (X → ℝ≥0∞) → (X → ℝ≥0∞) := fun u x ↦ T₁ u x + T₂ u x
  have hT_meas : ∀ u, AEMeasurable u μ → AEMeasurable (T u) μ := fun u _ ↦
    ((hw.pow_const _).mul ((measurable_uncenteredMaximalFunction μ _).aemeasurable.pow_const _)).add
    ((hw.pow_const _).mul ((measurable_uncenteredMaximalFunction μ _).aemeasurable.pow_const _))
  have hT_sub : ∀ (u : ℕ → X → ℝ≥0∞), (∀ k, AEMeasurable (u k) μ) →
      ∀ x, T (fun y ↦ ∑' k, u k y) x ≤ ∑' k, T (u k) x := by
    intro u hu x
    rw [tsum_add]
    refine add_le_add ?_ ?_
    · dsimp only [T₁]
      have h1 : (fun y ↦ ((∑' k, u k y) * w y ^ (1 / p * (q / s))) ^ (s / q)) =
          fun y ↦ (∑' k, u k y * w y ^ (1 / p * (q / s))) ^ (s / q) := by
        ext y; rw [ENNReal.tsum_mul_right]
      rw [h1, show q / s = 1 / (s / q) by rw [one_div_div]]
      calc w x ^ (-(1 / p) * (1 / (s / q))) *
            (uncenteredMaximalFunction μ (fun y ↦ (∑' k, u k y * w y ^ (1 / p * (1 / (s / q)))) ^
              (s / q)) x) ^ (1 / (s / q))
          ≤ w x ^ (-(1 / p) * (1 / (s / q))) *
              ∑' k, (uncenteredMaximalFunction μ
                (fun y ↦ (u k y * w y ^ (1 / p * (1 / (s / q)))) ^ (s / q)) x) ^ (1 / (s / q)) := by
            gcongr; exact uncenteredMaximalFunction_rpow_tsum_le μ ha₁
              (fun k ↦ (hu k).mul (hw.pow_const _)) x
        _ = _ := ENNReal.tsum_mul_left.symm
    · dsimp only [T₂]
      have h2 : (fun y ↦ ((∑' k, u k y) * w y ^ (-(1 / p) * (p / s))) ^ (s / p)) =
          fun y ↦ (∑' k, u k y * w y ^ (-(1 / p) * (p / s))) ^ (s / p) := by
        ext y; rw [ENNReal.tsum_mul_right]
      rw [h2, show p / s = 1 / (s / p) by rw [one_div_div]]
      calc w x ^ (1 / p * (1 / (s / p))) *
            (uncenteredMaximalFunction μ (fun y ↦ (∑' k, u k y * w y ^ (-(1 / p) * (1 / (s / p)))) ^
              (s / p)) x) ^ (1 / (s / p))
          ≤ w x ^ (1 / p * (1 / (s / p))) *
              ∑' k, (uncenteredMaximalFunction μ
                (fun y ↦ (u k y * w y ^ (-(1 / p) * (1 / (s / p)))) ^ (s / p)) x) ^
                  (1 / (s / p)) := by
            gcongr; exact uncenteredMaximalFunction_rpow_tsum_le μ ha₂
              (fun k ↦ (hu k).mul (hw.pow_const _)) x
        _ = _ := ENNReal.tsum_mul_left.symm
  have hT_hom : ∀ (c : ℝ≥0∞) (u : X → ℝ≥0∞) (x : X), c ≠ ∞ →
      T (fun y ↦ c * u y) x ≤ c * T u x := by
    intro c u x hc
    dsimp only [T, T₁, T₂]; rw [mul_add]
    refine add_le_add ?_ ?_
    · have h1 : (fun y ↦ (c * u y * w y ^ (1 / p * (q / s))) ^ (s / q)) =
          fun y ↦ c ^ (s / q) * (u y * w y ^ (1 / p * (q / s))) ^ (s / q) := by
        ext y; rw [mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ ha₁0.le]
      rw [h1, uncenteredMaximalFunction_const_mul μ (ENNReal.rpow_ne_top_of_nonneg ha₁0.le hc),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        show s / q * (q / s) = 1 by field_simp [hq0.ne', hs0.ne'], ENNReal.rpow_one]
      exact le_of_eq (by ring)
    · have h2 : (fun y ↦ (c * u y * w y ^ (-(1 / p) * (p / s))) ^ (s / p)) =
          fun y ↦ c ^ (s / p) * (u y * w y ^ (-(1 / p) * (p / s))) ^ (s / p) := by
        ext y; rw [mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ ha₂0.le]
      rw [h2, uncenteredMaximalFunction_const_mul μ (ENNReal.rpow_ne_top_of_nonneg ha₂0.le hc),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        show s / p * (p / s) = 1 by field_simp [hp0.ne', hs0.ne'], ENNReal.rpow_one]
      exact le_of_eq (by ring)
  have hT_bound : ∀ u, AEMeasurable u μ →
      eLpNorm (T u) (ENNReal.ofReal s) μ ≤ K * eLpNorm u (ENNReal.ofReal s) μ := fun u hu ↦ by
    calc eLpNorm (T u) (ENNReal.ofReal s) μ
        ≤ eLpNorm (T₁ u) (ENNReal.ofReal s) μ + eLpNorm (T₂ u) (ENNReal.ofReal s) μ :=
          eLpNorm_add_le hs1'
      _ ≤ K₂ ^ (q / s) * eLpNorm u (ENNReal.ofReal s) μ +
            K₁ ^ (p / s) * eLpNorm u (ENNReal.ofReal s) μ :=
          add_le_add (jones_op_one_eLpNorm_le hpq hs0 hw hw_pos hw_top hM_dual hu)
            (jones_op_two_eLpNorm_le hp0 hs0 hw hw_pos hw_top hM_primal hu)
      _ = K * eLpNorm u (ENNReal.ofReal s) μ := (add_mul _ _ _).symm
  -- Step 2: Pick a strictly positive `g ∈ Lˢ(μ)` via σ-finiteness and apply Rubio de Francia.
  have hK0 : K ≠ 0 := fun h0 ↦
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hK₁0) hK₁top).ne' (add_eq_zero.mp h0).2
  have hKtop : K ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.rpow_ne_top_of_nonneg (by positivity) hK₂top,
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hK₁top⟩
  obtain ⟨ρ, hρ_pos, hρ_meas, hρ_int⟩ :=
    exists_pos_lintegral_lt_of_sigmaFinite μ (show (1 : ℝ≥0∞) ≠ 0 by norm_num)
  set g : X → ℝ≥0∞ := fun x ↦ (ρ x : ℝ≥0∞) ^ (1 / s)
  have hg_meas : AEMeasurable g μ := (hρ_meas.coe_nnreal_ennreal.pow_const _).aemeasurable
  have hg_pos : ∀ x, 0 < g x := fun x ↦
    ENNReal.rpow_pos (ENNReal.coe_pos.mpr (hρ_pos x)) ENNReal.coe_ne_top
  have hg_fin : ∫⁻ x, g x ^ s ∂μ ≠ ∞ := by
    have heq : ∫⁻ x, g x ^ s ∂μ = ∫⁻ x, (ρ x : ℝ≥0∞) ∂μ := lintegral_congr fun x ↦ by
      dsimp only [g]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hs0.ne', ENNReal.rpow_one]
    rw [heq]; exact (hρ_int.trans (by norm_num : (1 : ℝ≥0∞) < ∞)).ne
  set h : X → ℝ≥0∞ := rubioDeFrancia T K g
  have hh_meas : AEMeasurable h μ := aemeasurable_rubioDeFrancia hT_meas K hg_meas
  have hh_pos : ∀ x, 0 < h x := fun x ↦ (hg_pos x).trans_le (le_rubioDeFrancia T K g x)
  have hh_fin : ∫⁻ x, h x ^ s ∂μ ≠ ∞ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hs0.le (by norm_num)) hg_fin)
    (lintegral_rubioDeFrancia_rpow_le hT_meas hs1.le hK0 hKtop hT_bound hg_meas)
  have hh_top : ∀ᵐ x ∂μ, h x ≠ ∞ := by
    filter_upwards [ae_lt_top' (hh_meas.pow_const s) hh_fin] with x hx htop
    rw [htop, ENNReal.top_rpow_of_pos hs0] at hx; exact lt_irrefl ∞ hx
  have hTh : ∀ x, T h x ≤ (2 * K) * h x :=
    apply_rubioDeFrancia_le_of_aemeasurable hT_meas hT_sub hT_hom hK0 hKtop hg_meas
  -- Step 3: Extract `w₀` and `w₁` and verify positivity, `A₁` bounds, and `w = w₀ * w₁^(1 - p)`.
  set w₀ : X → ℝ≥0∞ := fun x ↦ (h x * w x ^ (1 / p * (q / s))) ^ (s / q)
  set w₁ : X → ℝ≥0∞ := fun x ↦ (h x * w x ^ (-(1 / p) * (p / s))) ^ (s / p)
  refine ⟨w₀, w₁, (hh_meas.mul (hw.pow_const _)).pow_const _,
    (hh_meas.mul (hw.pow_const _)).pow_const _, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hh_top, hw_pos, hw_top] with x hht hwp hwt
    have hprod : h x * w x ^ (1 / p * (q / s)) ≠ ∞ :=
      ENNReal.mul_ne_top hht (ENNReal.rpow_ne_top_of_nonneg (by positivity) hwt)
    exact ⟨ENNReal.rpow_pos (ENNReal.mul_pos (hh_pos x).ne' (ENNReal.rpow_pos hwp hwt).ne') hprod,
      ENNReal.rpow_ne_top_of_nonneg ha₁0.le hprod⟩
  · filter_upwards [hh_top, hw_pos, hw_top] with x hht hwp hwt
    have hwneg_top : w x ^ (-(1 / p) * (p / s)) ≠ ∞ := by
      rw [← neg_neg (-(1 / p) * (p / s)), ENNReal.rpow_neg]
      exact ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos hwp hwt).ne'
    exact ⟨ENNReal.rpow_pos (ENNReal.mul_pos (hh_pos x).ne' (ENNReal.rpow_pos hwp hwt).ne')
      (ENNReal.mul_ne_top hht hwneg_top),
      ENNReal.rpow_ne_top_of_nonneg ha₂0.le (ENNReal.mul_ne_top hht hwneg_top)⟩
  · filter_upwards [hw_pos, hw_top] with x hwp hwt
    have hT₁h : T₁ h x ≤ (2 * K) * h x := le_self_add.trans (hTh x)
    have hmul := mul_le_mul_right hT₁h (w x ^ (1 / p * (q / s)))
    dsimp only [T₁] at hmul
    rw [← mul_assoc, ← ENNReal.rpow_add _ _ hwp.ne' hwt,
      show 1 / p * (q / s) + -(1 / p) * (q / s) = 0 by ring, ENNReal.rpow_zero, one_mul] at hmul
    have hr := ENNReal.rpow_le_rpow hmul ha₁0.le
    rw [← ENNReal.rpow_mul, show q / s * (s / q) = 1 by field_simp [hq0.ne', hs0.ne'],
      ENNReal.rpow_one] at hr
    refine hr.trans_eq ?_
    rw [show w x ^ (1 / p * (q / s)) * (2 * K * h x) = (2 * K) * (h x * w x ^ (1 / p * (q / s)))
      by ring, ENNReal.mul_rpow_of_nonneg _ _ ha₁0.le]
  · filter_upwards [hw_pos, hw_top] with x hwp hwt
    have hT₂h : T₂ h x ≤ (2 * K) * h x := le_add_self.trans (hTh x)
    have hmul := mul_le_mul_right hT₂h (w x ^ (-(1 / p) * (p / s)))
    dsimp only [T₂] at hmul
    rw [← mul_assoc, ← ENNReal.rpow_add _ _ hwp.ne' hwt,
      show -(1 / p) * (p / s) + 1 / p * (p / s) = 0 by ring, ENNReal.rpow_zero, one_mul] at hmul
    have hr := ENNReal.rpow_le_rpow hmul ha₂0.le
    rw [← ENNReal.rpow_mul, show p / s * (s / p) = 1 by field_simp [hp0.ne', hs0.ne'],
      ENNReal.rpow_one] at hr
    refine hr.trans_eq ?_
    rw [show w x ^ (-(1 / p) * (p / s)) * (2 * K * h x) =
      (2 * K) * (h x * w x ^ (-(1 / p) * (p / s))) by ring,
      ENNReal.mul_rpow_of_nonneg _ _ ha₂0.le]
  · filter_upwards [hh_top, hw_pos, hw_top] with x hht hwp hwt
    dsimp only [w₀, w₁]
    rw [ENNReal.mul_rpow_of_nonneg _ _ ha₁0.le, ENNReal.mul_rpow_of_nonneg _ _ ha₂0.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    have h1p : (h x ^ (s / p) * w x ^ (-(1 / p) * (p / s) * (s / p))) ^ (1 - p) =
        h x ^ (s / p * (1 - p)) * w x ^ (-(1 / p) * (p / s) * (s / p) * (1 - p)) := by
      rw [ENNReal.mul_rpow_of_ne_zero (ENNReal.rpow_pos (hh_pos x) hht).ne'
        (ENNReal.rpow_pos hwp hwt).ne', ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    rw [h1p, mul_mul_mul_comm, ← ENNReal.rpow_add _ _ (hh_pos x).ne' hht,
      ← ENNReal.rpow_add _ _ hwp.ne' hwt]
    have hexp_h : s / q + s / p * (1 - p) = 0 := by
      have hsum := hpq.inv_add_inv_eq_one
      field_simp [hp0.ne', hq0.ne'] at hsum ⊢; nlinarith
    have hexp_w : 1 / p * (q / s) * (s / q) + -(1 / p) * (p / s) * (s / p) * (1 - p) = 1 := by
      field_simp [hp0.ne', hq0.ne', hs0.ne']; ring
    rw [hexp_h, hexp_w, ENNReal.rpow_zero, ENNReal.rpow_one, one_mul]

end ForwardJones

section MaximalExtrapolation

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X}

/-- **Rubio de Francia extrapolation for `TauCeti.uncenteredMaximalFunction`** stated directly
with the classical `A_{p₀}` ball-average hypothesis.

Fix `1 < p₀ < ∞` with Hölder conjugate `q₀`, `1 < p < ∞` with Hölder conjugate `q`, and a
measure `μ` whose open balls all have finite measure. Suppose `w` is an a.e. measurable weight
with `0 < w < ∞` a.e. such that `M_u` is bounded on `Lᵖ(μ.withDensity w)` with constant
`K₁ ∈ (0, ∞)` and on `L^q(μ.withDensity (w ^ (1 - q)))` with finite constant `K₂ < ∞`. If a pair
`(f, g)` of a.e. measurable nonnegative functions satisfies
`∫⁻ f ^ p₀ * v ∂μ ≤ N * ∫⁻ g ^ p₀ * v ∂μ`
for every a.e. measurable weight `v` with `0 < v < ∞` a.e., finite left-hand side, and
`A_{p₀}` ball-average bound

`∀ y r, (⨍⁻ z in ball y r, v z ∂μ) * (⨍⁻ z in ball y r, v z ^ (1 - q₀) ∂μ) ^ (p₀ - 1)`
`≤ (2 * K₂) * (2 * K₁) ^ (p₀ - 1)`,

then `∫⁻ f ^ p * w ∂μ ≤ (2 ^ (3 - 2 / p₀) * N ^ (1 / p₀)) ^ p * ∫⁻ g ^ p * w ∂μ` whenever
`∫⁻ f ^ p * w ∂μ ≠ ∞`. -/
theorem lintegral_rpow_mul_le_of_uncenteredMaximalFunction_extrapolation
    (hball : ∀ y (r : ℝ), μ (ball y r) ≠ ∞)
    {p₀ q₀ p q : ℝ} (hp₀q₀ : p₀.HolderConjugate q₀) (hpq : p.HolderConjugate q)
    {w : X → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_top : ∀ᵐ x ∂μ, w x ≠ ∞)
    {K₁ K₂ N : ℝ≥0∞} (hK₁0 : K₁ ≠ 0) (hK₁top : K₁ ≠ ∞) (hK₂0 : K₂ ≠ 0) (hK₂top : K₂ ≠ ∞)
    (hM_primal : ∀ u : X → ℝ≥0∞, AEMeasurable u (μ.withDensity w) →
      eLpNorm (uncenteredMaximalFunction μ u) (ENNReal.ofReal p) (μ.withDensity w) ≤
        K₁ * eLpNorm u (ENNReal.ofReal p) (μ.withDensity w))
    (hM_dual : ∀ u : X → ℝ≥0∞, AEMeasurable u (μ.withDensity fun x ↦ w x ^ (1 - q)) →
      eLpNorm (uncenteredMaximalFunction μ u) (ENNReal.ofReal q)
          (μ.withDensity fun x ↦ w x ^ (1 - q)) ≤
        K₂ * eLpNorm u (ENNReal.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q)))
    {f g : X → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hextrap : ∀ v : X → ℝ≥0∞, AEMeasurable v μ →
      (∀ᵐ x ∂μ, 0 < v x) → (∀ᵐ x ∂μ, v x ≠ ∞) →
      (∀ y r, (⨍⁻ z in ball y r, v z ∂μ) *
          (⨍⁻ z in ball y r, v z ^ (1 - q₀) ∂μ) ^ (p₀ - 1) ≤
        (2 * K₂) * (2 * K₁) ^ (p₀ - 1)) →
      ∫⁻ x, f x ^ p₀ * v x ∂μ ≠ ∞ →
      ∫⁻ x, f x ^ p₀ * v x ∂μ ≤ N * ∫⁻ x, g x ^ p₀ * v x ∂μ)
    (hfin : ∫⁻ x, f x ^ p * w x ∂μ ≠ ∞) :
    ∫⁻ x, f x ^ p * w x ∂μ ≤
      (2 ^ (3 - 2 / p₀) * N ^ (1 / p₀)) ^ p * ∫⁻ x, g x ^ p * w x ∂μ := by
  have hp₀1 : 1 < p₀ := hp₀q₀.lt
  have h2K₁_top : 2 * K₁ ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hK₁top
  have h2K₂_top : 2 * K₂ ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hK₂top
  refine lintegral_rpow_mul_le_of_extrapolation
    (fun u hu x ↦ uncenteredMaximalFunction_tsum_le μ hu x)
    (fun c u x hc ↦ le_of_eq (uncenteredMaximalFunction_const_mul μ hc u x))
    (fun u _ ↦ (measurable_uncenteredMaximalFunction μ u).aemeasurable)
    hp₀1.le hpq hw hw_pos hw_top hK₁0 hK₁top hK₂0 hK₂top hM_primal hM_dual hf hg ?_ hfin
  intro v₀ v₁ hv₀ hv₁ hv₀_A1 hv₁_A1 hfv_fin
  have htriv_of_ae_zero : (fun x ↦ v₀ x * v₁ x ^ (1 - p₀)) =ᵐ[μ] 0 →
      ∫⁻ x, f x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ ≤
        N * ∫⁻ x, g x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ := by
    intro h0
    have hlhs : ∫⁻ x, f x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ = 0 := by
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [h0] with x hx; simp [hx]
    rw [hlhs]; exact zero_le
  have htriv_of_ae_top : (∀ᵐ x ∂μ, v₀ x * v₁ x ^ (1 - p₀) = ∞) →
      ∫⁻ x, f x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ ≤
        N * ∫⁻ x, g x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ := by
    intro htop
    have hf0 : ∀ᵐ x ∂μ, f x ^ p₀ = 0 := by
      filter_upwards [ae_lt_top' ((hf.pow_const p₀).mul (hv₀.mul (hv₁.pow_const _))) hfv_fin,
        htop] with x hx htx
      dsimp only [Pi.mul_apply] at hx
      by_contra hfx
      rw [htx, ENNReal.mul_top hfx] at hx
      exact lt_irrefl ∞ hx
    have hlhs : ∫⁻ x, f x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ = 0 := by
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [hf0] with x hx; simp [hx]
    rw [hlhs]; exact zero_le
  rcases ae_eq_zero_or_eq_top_or_ae_pos_and_ne_top_of_uncenteredMaximalFunction_le
      hball h2K₂_top hv₀ hv₀_A1 with h0 | htop | hgood₀
  · exact htriv_of_ae_zero (h0.mono fun x hx ↦ by simp [hx])
  · rcases ae_eq_zero_or_eq_top_or_ae_pos_and_ne_top_of_uncenteredMaximalFunction_le
        hball h2K₁_top hv₁ hv₁_A1 with h10 | h1top | hgood₁
    · exact htriv_of_ae_top (h10.mono fun x hx ↦ by
        dsimp only [Pi.zero_apply] at hx
        rw [htop x, hx, ENNReal.zero_rpow_of_neg (by linarith), ENNReal.top_mul_top])
    · exact htriv_of_ae_zero (ae_of_all _ fun x ↦ by
        dsimp only [Pi.zero_apply]
        rw [h1top x, ENNReal.top_rpow_of_neg (by linarith), mul_zero])
    · exact htriv_of_ae_top (hgood₁.mono fun x hx ↦ by
        rw [htop x, ENNReal.top_mul (ENNReal.rpow_pos hx.1 hx.2).ne'])
  · rcases ae_eq_zero_or_eq_top_or_ae_pos_and_ne_top_of_uncenteredMaximalFunction_le
        hball h2K₁_top hv₁ hv₁_A1 with h10 | h1top | hgood₁
    · exact htriv_of_ae_top (by
        filter_upwards [h10, hgood₀] with x hx h0x
        dsimp only [Pi.zero_apply] at hx
        rw [hx, ENNReal.zero_rpow_of_neg (by linarith), ENNReal.mul_top h0x.1.ne'])
    · exact htriv_of_ae_zero (ae_of_all _ fun x ↦ by
        dsimp only [Pi.zero_apply]
        rw [h1top x, ENNReal.top_rpow_of_neg (by linarith), mul_zero])
    · have hv_pos : ∀ᵐ x ∂μ, 0 < v₀ x * v₁ x ^ (1 - p₀) := by
        filter_upwards [hgood₀, hgood₁] with x h0x h1x
        exact ENNReal.mul_pos h0x.1.ne' (ENNReal.rpow_pos h1x.1 h1x.2).ne'
      have hv_top : ∀ᵐ x ∂μ, v₀ x * v₁ x ^ (1 - p₀) ≠ ∞ := by
        filter_upwards [hgood₀, hgood₁] with x h0x h1x
        refine ENNReal.mul_ne_top h0x.2 ?_
        rw [← neg_neg (1 - p₀), ENNReal.rpow_neg]
        exact ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos h1x.1 h1x.2).ne'
      exact hextrap (fun x ↦ v₀ x * v₁ x ^ (1 - p₀)) (hv₀.mul (hv₁.pow_const _)) hv_pos hv_top
        (setLAverage_mul_setLAverage_dual_rpow_le_of_uncenteredMaximalFunction_le
          hp₀q₀ h2K₂_top h2K₁_top hv₀ hv₁ (hgood₀.mono fun _ h ↦ h.1)
          (hgood₁.mono fun _ h ↦ h.1) (hgood₁.mono fun _ h ↦ h.2)
          (ae_of_all _ hv₀_A1) (ae_of_all _ hv₁_A1))
        hfv_fin

end MaximalExtrapolation

end TauCeti
