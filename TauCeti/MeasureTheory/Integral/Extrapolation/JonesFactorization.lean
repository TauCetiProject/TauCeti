/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Sublinearity of `M_u` and the reverse direction of Jones's factorization

This file proves sublinearity properties of the uncentred Hardy–Littlewood maximal function
`TauCeti.uncenteredMaximalFunction`, a trichotomy for its `A₁` weights, and the **reverse
direction of Jones's factorization**: products `w₀ * w₁ ^ (1 - p)` of `M_u`-`A₁` weights satisfy
the quantitative `A_p` ball-average bound.

## Main declarations

* `TauCeti.uncenteredMaximalFunction_const_mul`: positive homogeneity of `M_u` for finite
  scalars.
* `TauCeti.uncenteredMaximalFunction_tsum_le`: countable subadditivity of `M_u`.
* `TauCeti.uncenteredMaximalFunction_rpow_tsum_le`: `Lᵃ`-Minkowski countable subadditivity of
  `u ↦ (M_u (u ^ a)) ^ (1 / a)` for `1 ≤ a`.
* `TauCeti.uncenteredMaximalFunction_pos_of_lintegral_ne_zero` and
  `TauCeti.ae_eq_zero_or_eq_top_or_ae_pos_and_ne_top_of_uncenteredMaximalFunction_le`: strict
  positivity and trichotomy for `M_u`-`A₁` weights.
* `TauCeti.setLAverage_mul_setLAverage_rpow_le_of_uncenteredMaximalFunction_le` and
  `TauCeti.setLAverage_mul_setLAverage_dual_rpow_le_of_uncenteredMaximalFunction_le`: the
  reverse direction of Jones's factorization — if `M_u w₀ ≤ C₀ * w₀` and `M_u w₁ ≤ C₁ * w₁`,
  then `w = w₀ * w₁ ^ (1 - p)` satisfies the quantitative `A_p` ball-average bound with
  constant `C₀ * C₁ ^ (p - 1)`.

## References

* P. W. Jones, *Factorization of `A_p` weights*, Ann. of Math. (2) **111** (1980), 511–530.
* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Springer GTM 250, 2014, §7.5.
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

omit [PseudoMetricSpace X] in
/-- Helper: a.e. measurability of a countable `tsum` of `ℝ≥0∞`-valued a.e. measurable functions. -/
private theorem aemeasurable_tsum_of_countable {ι : Type*} [Countable ι]
    {f : ι → X → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) μ) :
    AEMeasurable (fun z ↦ ∑' i, f i z) μ := by
  have := Encodable.ofCountable ι
  set s : ℕ → Finset ι := fun n ↦
    (Finset.range n).preimage Encodable.encode Encodable.encode_injective.injOn
  have hs : ∀ t : Finset ι, ∃ n, t ⊆ s n := fun t ↦
    ⟨t.sup Encodable.encode + 1, fun i hi ↦ by
      simpa [s, Nat.lt_succ_iff] using Finset.le_sup (f := Encodable.encode) hi⟩
  have hrew : (fun z ↦ ∑' i, f i z) = fun z ↦ ⨆ n, ∑ i ∈ s n, f i z := by
    ext z; exact tsum_eq_iSup_sum' s hs
  exact hrew ▸ AEMeasurable.iSup fun n ↦ Finset.aemeasurable_fun_sum _ fun i _ ↦ hf i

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
  -- Step 2: Express the `Lᵃ` ball average as an `eLpNorm` on the normalized ball measure `ν`.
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
  calc (⨍⁻ z in ball y r, (∑' i, f i z) ^ a ∂μ) ^ (1 / a)
      = eLpNorm (fun z ↦ ∑' i, f i z) (ENNReal.ofReal a) ν :=
        hν_eq _ (aemeasurable_tsum_of_countable hf)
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
  -- Step 1: If `∫⁻ u = 0`, then `u = 0` a.e.; otherwise `u > 0` everywhere.
  by_cases h0 : ∫⁻ z, u z ∂μ = 0
  · exact Or.inl ((lintegral_eq_zero_iff' hu).mp h0)
  have hpos : ∀ x, 0 < u x := fun x ↦ by
    have hM := uncenteredMaximalFunction_pos_of_lintegral_ne_zero hball h0 x
    have hCu : 0 < C * u x := hM.trans_le (hA1 x)
    exact pos_iff_ne_zero.mpr (right_ne_zero_of_mul hCu.ne')
  -- Step 2: If `{u = ∞}` is null, then `0 < u < ∞` a.e.
  by_cases hμtop : μ {z | u z = ∞} = 0
  · refine Or.inr (Or.inr ?_)
    have hne : ∀ᵐ x ∂μ, u x ≠ ∞ := by
      -- Identify the complement of `u ≠ ∞` with `{z | u z = ∞}`.
      rwa [ae_iff, show {a | ¬u a ≠ ∞} = {z | u z = ∞} by ext; simp]
    exact hne.mono fun x hx ↦ ⟨hpos x, hx⟩
  -- Step 3: Otherwise `{u = ∞}` meets some ball around `x` in positive measure, forcing `u x = ∞`.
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

omit [PseudoMetricSpace X] [OpensMeasurableSpace X] in
private theorem setLAverage_eq_zero_of_ae_zero {s : Set X} {f : X → ℝ≥0∞}
    (hf : ∀ᵐ z ∂(μ.restrict s), f z = 0) :
    ⨍⁻ z in s, f z ∂μ = 0 := by
  rw [setLAverage_eq, (lintegral_congr_ae hf).trans lintegral_zero, ENNReal.zero_div]

private theorem rpow_le_rpow_of_nonpos_aux {a b : ℝ≥0∞} {r : ℝ} (h : a ≤ b) (hr : r ≤ 0) :
    b ^ r ≤ a ^ r := by
  conv_lhs => rw [← neg_neg r, ENNReal.rpow_neg]
  conv_rhs => rw [← neg_neg r, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow h (neg_nonneg.mpr hr))

omit [PseudoMetricSpace X] [OpensMeasurableSpace X] in
/-- Helper: bound `⨍⁻ z in B, u z * v z ^ (1 - r) ∂μ` when `(⨍⁻_B v) ≤ C * v` a.e. on `B`
with `0 < ⨍⁻_B v < ∞` and `1 < r`. -/
private theorem setLAverage_mul_rpow_one_sub_le {B : Set X} {r : ℝ} (hr : 1 < r)
    {C : ℝ≥0∞} (hC : C ≠ ∞) {u v : X → ℝ≥0∞}
    (hv0 : ⨍⁻ z in B, v z ∂μ ≠ 0) (hvtop : ⨍⁻ z in B, v z ∂μ ≠ ∞)
    (hB_ae : ∀ᵐ z ∂(μ.restrict B), ⨍⁻ z in B, v z ∂μ ≤ C * v z) :
    ⨍⁻ z in B, u z * v z ^ (1 - r) ∂μ ≤
      (⨍⁻ z in B, u z ∂μ) * ((⨍⁻ z in B, v z ∂μ) ^ (1 - r) * C ^ (r - 1)) := by
  set a := ⨍⁻ z in B, v z ∂μ
  have hd : (a / C) ^ (1 - r) = a ^ (1 - r) * C ^ (r - 1) := by
    rw [ENNReal.div_eq_inv_mul,
      ENNReal.mul_rpow_of_ne_zero (ENNReal.inv_ne_zero.mpr hC) hv0,
      ENNReal.inv_rpow, ← ENNReal.rpow_neg, neg_sub, mul_comm]
  have hd_top : (a / C) ^ (1 - r) ≠ ∞ := by
    rw [hd]
    refine ENNReal.mul_ne_top ?_ (ENNReal.rpow_ne_top_of_nonneg (by linarith) hC)
    rw [← neg_neg (1 - r), ENNReal.rpow_neg]
    exact ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hv0) hvtop).ne'
  have hle : ∀ᵐ z ∂(μ.restrict B), u z * v z ^ (1 - r) ≤ u z * (a / C) ^ (1 - r) := by
    filter_upwards [hB_ae] with z hz
    refine mul_le_mul_right ?_ (u z)
    exact rpow_le_rpow_of_nonpos_aux (ENNReal.div_le_of_le_mul' hz) (by linarith)
  rw [← hd]
  calc ⨍⁻ z in B, u z * v z ^ (1 - r) ∂μ
      ≤ ⨍⁻ z in B, u z * (a / C) ^ (1 - r) ∂μ := by
        rw [setLAverage_eq, setLAverage_eq]
        exact ENNReal.div_le_div_right (lintegral_mono_ae hle) _
    _ = (⨍⁻ z in B, u z ∂μ) * (a / C) ^ (1 - r) := by
        rw [setLAverage_eq, setLAverage_eq, lintegral_mul_const' _ _ hd_top,
          ENNReal.div_eq_inv_mul, ← mul_assoc, ← ENNReal.div_eq_inv_mul]

omit [PseudoMetricSpace X] [OpensMeasurableSpace X] in
/-- Helper: if `⨍⁻_B v = 0` on a ball of finite measure, then `v = 0` a.e. on `B`. -/
private theorem ae_eq_zero_of_setLAverage_eq_zero {B : Set X} {v : X → ℝ≥0∞}
    (hv : AEMeasurable v μ) (hμtop : μ B ≠ ∞) (h0 : ⨍⁻ z in B, v z ∂μ = 0) :
    ∀ᵐ z ∂(μ.restrict B), v z = 0 := by
  have hint0 : ∫⁻ u in B, v u ∂μ = 0 := by
    rw [setLAverage_eq, ENNReal.div_eq_zero_iff] at h0
    exact h0.resolve_right hμtop
  exact (lintegral_eq_zero_iff' hv.restrict).mp hint0

omit [PseudoMetricSpace X] [OpensMeasurableSpace X] in
/-- Helper: if `⨍⁻_B v = ∞` and `⨍⁻_B v ≤ C * v` a.e. on `B` with `C ≠ ∞`, then `v = ∞` a.e.
on `B`. -/
private theorem ae_eq_top_of_setLAverage_eq_top {B : Set X} {C : ℝ≥0∞} (hC : C ≠ ∞)
    {v : X → ℝ≥0∞} (htop : ⨍⁻ z in B, v z ∂μ = ∞)
    (hB_ae : ∀ᵐ z ∂(μ.restrict B), ⨍⁻ z in B, v z ∂μ ≤ C * v z) :
    ∀ᵐ z ∂(μ.restrict B), v z = ∞ := by
  filter_upwards [hB_ae] with z hz
  rw [htop, top_le_iff] at hz
  by_contra hzt; exact ENNReal.mul_ne_top hC hzt hz

/-- Helper: algebraic cancellation of finite nonzero averages `a₀, a₁` in reverse Jones. -/
private theorem reverse_jones_cancel_algebra {p q : ℝ} (hpq : p.HolderConjugate q)
    {a₀ a₁ C₀ C₁ : ℝ≥0∞} (ha₀0 : a₀ ≠ 0) (ha₀top : a₀ ≠ ∞) (ha₁0 : a₁ ≠ 0) (ha₁top : a₁ ≠ ∞) :
    (a₀ * (a₁ ^ (1 - p) * C₁ ^ (p - 1))) * (a₁ * (a₀ ^ (1 - q) * C₀ ^ (q - 1))) ^ (p - 1) =
      C₀ * C₁ ^ (p - 1) := by
  have hp_sub : 0 < p - 1 := sub_pos.mpr hpq.lt
  have h1q : (1 - q) * (p - 1) = -1 := by
    have hsum := hpq.inv_add_inv_eq_one
    field_simp [hpq.pos.ne', hpq.symm.pos.ne'] at hsum ⊢
    nlinarith
  -- Cancel `a₀` and `a₁` using `(1 - q) * (p - 1) = -1` and `(q - 1) * (p - 1) = 1`.
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp_sub.le, ENNReal.mul_rpow_of_nonneg _ _ hp_sub.le,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, h1q,
    show (q - 1) * (p - 1) = 1 by linarith, ENNReal.rpow_one, ENNReal.rpow_neg_one]
  have ha1c : a₁ ^ (1 - p) * a₁ ^ (p - 1) = 1 := by
    rw [← ENNReal.rpow_add _ _ ha₁0 ha₁top, show (1 - p) + (p - 1) = 0 by ring, ENNReal.rpow_zero]
  calc a₀ * (a₁ ^ (1 - p) * C₁ ^ (p - 1)) * (a₁ ^ (p - 1) * (a₀⁻¹ * C₀))
      = (a₀ * a₀⁻¹) * (a₁ ^ (1 - p) * a₁ ^ (p - 1)) * (C₀ * C₁ ^ (p - 1)) := by ring
    _ = C₀ * C₁ ^ (p - 1) := by rw [ENNReal.mul_inv_cancel ha₀0 ha₀top, ha1c, one_mul, one_mul]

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
  have hB_ae : ∀ {C : ℝ≥0∞} {w : X → ℝ≥0∞},
      (∀ᵐ x ∂μ, uncenteredMaximalFunction μ w x ≤ C * w x) →
      ∀ᵐ z ∂(μ.restrict B), ⨍⁻ u in B, w u ∂μ ≤ C * w z := fun {C w} hA ↦ by
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [hA] with z hz hzB
    have h := setLAverage_le_uncenteredMaximalFunction μ w hzB
    simp only [eNorm_eq_self] at h
    exact h.trans hz
  have hB_ae0 := hB_ae hA₀
  have hB_ae1 := hB_ae hA₁
  -- Step 2: Dispose of the degenerate cases where `a₀` or `a₁` is `0` or `∞`.
  set a₀ := ⨍⁻ u in B, w₀ u ∂μ
  set a₁ := ⨍⁻ u in B, w₁ u ∂μ
  rcases eq_or_ne a₀ 0 with ha₀0 | ha₀0
  · rw [setLAverage_eq_zero_of_ae_zero
      ((ae_eq_zero_of_setLAverage_eq_zero hw₀ hμtop ha₀0).mono fun z hz ↦ by simp [hz]), zero_mul]
    exact zero_le
  rcases eq_or_ne a₁ 0 with ha₁0 | ha₁0
  · rw [setLAverage_eq_zero_of_ae_zero (f := fun z ↦ w₀ z ^ (1 - q) * w₁ z)
      ((ae_eq_zero_of_setLAverage_eq_zero hw₁ hμtop ha₁0).mono fun z hz ↦ by simp [hz]),
      ENNReal.zero_rpow_of_pos hp_sub, mul_zero]; exact zero_le
  rcases eq_or_ne a₀ ∞ with ha₀top | ha₀top
  · rw [setLAverage_eq_zero_of_ae_zero (f := fun z ↦ w₀ z ^ (1 - q) * w₁ z)
      ((ae_eq_top_of_setLAverage_eq_top hC₀ ha₀top hB_ae0).mono
        fun z hz ↦ by rw [hz, ENNReal.top_rpow_of_neg (by linarith), zero_mul]),
      ENNReal.zero_rpow_of_pos hp_sub, mul_zero]; exact zero_le
  rcases eq_or_ne a₁ ∞ with ha₁top | ha₁top
  · rw [setLAverage_eq_zero_of_ae_zero ((ae_eq_top_of_setLAverage_eq_top hC₁ ha₁top hB_ae1).mono
      fun z hz ↦ by rw [hz, ENNReal.top_rpow_of_neg (by linarith), mul_zero]), zero_mul]
    exact zero_le
  -- Step 3: Main case `0 < a₀, a₁ < ∞`; bound each average and cancel `a₀, a₁`.
  have hbound0 := setLAverage_mul_rpow_one_sub_le hp1 hC₁ ha₁0 ha₁top hB_ae1 (u := w₀)
  have hbound1 : ⨍⁻ z in B, w₀ z ^ (1 - q) * w₁ z ∂μ ≤ a₁ * (a₀ ^ (1 - q) * C₀ ^ (q - 1)) := by
    have hcomm : (fun z ↦ w₀ z ^ (1 - q) * w₁ z) = fun z ↦ w₁ z * w₀ z ^ (1 - q) := by
      ext z; exact mul_comm _ _
    rw [hcomm]
    exact setLAverage_mul_rpow_one_sub_le hq1 hC₀ ha₀0 ha₀top hB_ae0 (u := w₁)
  calc (⨍⁻ z in B, w₀ z * w₁ z ^ (1 - p) ∂μ) *
        (⨍⁻ z in B, w₀ z ^ (1 - q) * w₁ z ∂μ) ^ (p - 1)
      ≤ (a₀ * (a₁ ^ (1 - p) * C₁ ^ (p - 1))) *
          (a₁ * (a₀ ^ (1 - q) * C₀ ^ (q - 1))) ^ (p - 1) := by gcongr
    _ = C₀ * C₁ ^ (p - 1) := reverse_jones_cancel_algebra hpq ha₀0 ha₀top ha₁0 ha₁top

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

end TauCeti
