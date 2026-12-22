/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Doubling
public import TauCeti.MeasureTheory.Measure.Muckenhoupt.Basic
import TauCeti.MeasureTheory.Covering.Vitali
import TauCeti.MeasureTheory.Integral.Average

/-!
# Weak-type maximal inequalities for Muckenhoupt weights

This file proves the ball-average bounds and weighted weak-type `(p, p)` and `(1, 1)` maximal
inequalities for Muckenhoupt `A_p` and `A₁` weights with respect to the uncentred
Hardy–Littlewood maximal operator `M_u`.

## Main results

* `MeasureTheory.Measure.IsMuckenhouptAp.measure_mul_rpow_setLAverage_le`: the `A_p` ball-average
  bound `w(B) (⨍⁻_B g dμ)^p ≤ [w]_{A_p} ∫_B g^p w dμ`.
* `MeasureTheory.Measure.IsMuckenhouptA1.measure_mul_setLAverage_le`: the `A₁` ball-average
  bound `w(B) (⨍⁻_B g dμ) ≤ [w]_{A₁} ∫_B g w dμ`.
* `MeasureTheory.Measure.IsMuckenhouptAp.rpow_mul_meas_lt_uncenteredMaximalFunction_le`: for a
  doubling measure `μ` with constant `D` and `w ∈ A_p`, the weighted weak-type `(p, p)` bound for
  `M_u` with constant `D^(2p) [w]_{A_p}`.
* `MeasureTheory.Measure.IsMuckenhouptA1.mul_meas_lt_uncenteredMaximalFunction_le`: for a
  doubling measure `μ` with constant `D` and `w ∈ A₁`, the weighted weak-type `(1, 1)` bound for
  `M_u` with constant `D^2 [w]_{A₁}`.

## References

* B. Muckenhoupt, *Weighted norm inequalities for the Hardy maximal function*, Trans. Amer.
  Math. Soc. **165** (1972), 207–226.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249, 2014, §7.1.
-/

public section

namespace MeasureTheory.Measure

open MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [ENorm F] {μ : Measure X} {D : ℝ≥0} {p : ℝ} {w : X → ℝ≥0∞}

/-- Helper: reduce a weighted weak-type bound for `M_u` to a per-ball bound on `4B`, supplying
the doubling average transfer `t ≤ D² ⨍⁻_{4B} 1_B g` via Vitali's covering estimate. -/
private lemma weakType_of_ball_bound (hD : IsDoubling μ D) (hwm : AEMeasurable w μ)
    (hw0 : ∀ᵐ z ∂μ, 0 < w z) (f : X → F) {t c : ℝ≥0∞} (hc : c ≠ ∞) {Φ : ℝ≥0∞ → ℝ≥0∞}
    (hball : ∀ y r, 0 < r → t < ⨍⁻ z in ball y r, ‖f z‖ₑ ∂μ →
      (∀ g : X → ℝ≥0∞, t < ⨍⁻ z in ball y r, g z ∂μ →
        t ≤ (D : ℝ≥0∞) ^ 2 * ⨍⁻ z in ball y (4 * r), (ball y r).indicator g z ∂μ) →
      Φ t * (μ.withDensity w) (ball y (4 * r)) ≤ c * ∫⁻ z in ball y r, Φ ‖f z‖ₑ * w z ∂μ) :
    Φ t * (μ.withDensity w) {x | t < uncenteredMaximalFunction μ f x} ≤
      c * ∫⁻ x, Φ ‖f x‖ₑ * w x ∂μ := by
  let I : Set (X × ℝ) := {q | t < ⨍⁻ z in ball q.1 q.2, ‖f z‖ₑ ∂μ}
  have hU : {x | t < uncenteredMaximalFunction μ f x} = ⋃ q ∈ I, ball q.1 q.2 := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop, Prod.exists,
      lt_uncenteredMaximalFunction_iff, I]
    exact ⟨fun ⟨y, r, hx, ht⟩ ↦ ⟨y, r, ht, hx⟩, fun ⟨y, r, ht, hx⟩ ↦ ⟨y, r, hx, ht⟩⟩
  rw [hU, ← lintegral_const_mul' c _ hc]
  refine mul_measure_biUnion_ball_le_lintegral (I := I) (c := Prod.fst) (r := Prod.snd)
    (τ := 4) (by norm_num) (fun q hq ↦ ?_) (fun q hq ↦ ?_)
  · rw [lintegral_const_mul' c _ hc]
    have hr : 0 < q.2 :=
      nonempty_ball.1 (nonempty_of_measure_ne_zero (measure_pos_of_lt_setLAverage hq).ne')
    refine hball q.1 q.2 hr hq fun g hg ↦ ?_
    have hsub : ball q.1 q.2 ⊆ ball q.1 (4 * q.2) := ball_subset_ball (by linarith)
    have hdoub : μ (ball q.1 (4 * q.2)) ≤ (D : ℝ≥0∞) ^ 2 * μ (ball q.1 q.2) := by
      -- `4 * r = 2^2 * r`
      rw [show (4 : ℝ) * q.2 = 2 ^ 2 * q.2 by ring]
      exact_mod_cast hD.measure_ball_two_pow_mul_le q.1 q.2 2
    have hfin4 := ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (by simp) fun h ↦ by simp [setLAverage_eq, h] at hg) hdoub
    have hind : ⨍⁻ z in ball q.1 q.2, g z ∂μ =
        ⨍⁻ z in ball q.1 q.2, (ball q.1 q.2).indicator g z ∂μ := by
      rw [setLAverage_eq, setLAverage_eq, setLIntegral_indicator measurableSet_ball, inter_self]
    exact hg.le.trans (hind ▸ (setLAverage_le_div_mul_setLAverage_of_subset hsub hfin4).trans
      (mul_le_mul' (ENNReal.div_le_of_le_mul hdoub) le_rfl))
  · have hpos := measure_pos_of_lt_setLAverage hq
    have hr : 0 < q.2 := nonempty_ball.1 (nonempty_of_measure_ne_zero hpos.ne')
    rw [withDensity_apply w measurableSet_ball, pos_iff_ne_zero]
    intro h0
    obtain ⟨_, _, hz0, hzpos⟩ := exists_mem_of_measure_ne_zero_of_ae
      ((hpos.trans_le (measure_mono (ball_subset_ball (by linarith)))).ne')
      (((lintegral_eq_zero_iff' hwm.restrict).1 h0).and (ae_restrict_of_ae hw0))
    exact hzpos.ne' hz0

/-- **`A_p` ball-average bound:** for `w ∈ A_p` and a.e. measurable `g : X → ℝ≥0∞`,
`w(B) (⨍⁻_B g dμ)^p ≤ [w]_{A_p} ∫_B g^p w dμ`. -/
theorem IsMuckenhouptAp.measure_mul_rpow_setLAverage_le (hw : μ.IsMuckenhouptAp p w)
    {g : X → ℝ≥0∞} (hg : AEMeasurable g μ) (x : X) (r : ℝ) :
    (μ.withDensity w) (ball x r) * (⨍⁻ z in ball x r, g z ∂μ) ^ p ≤
      μ.muckenhouptApConst p w * ∫⁻ z in ball x r, g z ^ p * w z ∂μ := by
  have hp0 : 0 < p := one_pos.trans hw.one_lt
  have hp1 : 0 < p - 1 := sub_pos.2 hw.one_lt
  rcases eq_or_ne (μ (ball x r)) 0 with hμ0 | hμ0
  · simp [withDensity_apply w measurableSet_ball, Measure.restrict_eq_zero.2 hμ0]
  -- Apply Hölder's inequality to `g = (g * w^{1/p}) * w^{-1/p}` on `B(x, r)`.
  have hconj : p.HolderConjugate (p / (p - 1)) :=
    Real.holderConjugate_iff.2 ⟨hw.one_lt, by field_simp [hp1.ne']; ring⟩
  have hae : ∀ᵐ z ∂μ.restrict (ball x r),
      g z = ((g * fun z ↦ w z ^ p⁻¹) * (fun z ↦ w z ^ (-p⁻¹))) z := by
    filter_upwards [ae_restrict_of_ae hw.ae_pos, ae_restrict_of_ae hw.ae_lt_top] with z hz0 hztop
    simp only [Pi.mul_apply]
    rw [Semigroup.mul_assoc, ENNReal.rpow_neg, ENNReal.mul_inv_cancel
      (ENNReal.rpow_pos hz0 hztop.ne).ne' (ENNReal.rpow_ne_top_of_nonneg (by positivity) hztop.ne),
      mul_one]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (ball x r)) hconj
    (hg.restrict.mul (hw.aemeasurable.restrict.pow_const p⁻¹))
    (hw.aemeasurable.restrict.pow_const (-p⁻¹))
  have h1 : ∫⁻ z in ball x r, (g * fun z ↦ w z ^ p⁻¹) z ^ p ∂μ =
      ∫⁻ z in ball x r, g z ^ p * w z ∂μ := lintegral_congr fun z ↦ by
    simp only [Pi.mul_apply]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp0.ne',
      ENNReal.rpow_one]
  have h2 : ∫⁻ z in ball x r, (w z ^ (-p⁻¹)) ^ (p / (p - 1)) ∂μ =
      ∫⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ := lintegral_congr fun z ↦ by
    rw [← ENNReal.rpow_mul]
    exact congrArg (w z ^ ·) (by field_simp [hp0.ne', hp1.ne'])
  rw [← lintegral_congr_ae hae, one_div, one_div, h1, h2] at hH
  -- Raise Hölder's bound to power `p` and factor out the `A_p` constant.
  have hrpow := ENNReal.rpow_le_rpow hH hp0.le
  have hexp : (p / (p - 1))⁻¹ * p = p - 1 := by field_simp [hp0.ne', hp1.ne']
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp0.ne',
    ENNReal.rpow_one, ← ENNReal.rpow_mul, hexp] at hrpow
  have hAp := setLAverage_mul_setLAverage_rpow_le_muckenhouptApConst μ p w x r
  have hμp : μ (ball x r) ^ p = μ (ball x r) * μ (ball x r) ^ (p - 1) := by
    -- \`p = 1 + (p - 1)\` with \`0 ≤ 1\` and \`0 ≤ p - 1\`
    conv_lhs => rw [show p = 1 + (p - 1) by ring]
    rw [ENNReal.rpow_add_of_nonneg 1 (p - 1) zero_le_one hp1.le, ENNReal.rpow_one]
  rw [withDensity_apply w measurableSet_ball, setLAverage_eq,
    ENNReal.div_rpow_of_nonneg _ _ hp0.le]
  calc (∫⁻ z in ball x r, w z ∂μ) * ((∫⁻ z in ball x r, g z ∂μ) ^ p / μ (ball x r) ^ p)
      ≤ (∫⁻ z in ball x r, w z ∂μ) * (((∫⁻ z in ball x r, g z ^ p * w z ∂μ) *
          (∫⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1)) / μ (ball x r) ^ p) := by gcongr
    _ = ((⨍⁻ z in ball x r, w z ∂μ) * (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1)) *
          ∫⁻ z in ball x r, g z ^ p * w z ∂μ := by
        rw [setLAverage_eq, setLAverage_eq, ENNReal.div_rpow_of_nonneg _ _ hp1.le, hμp,
          ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
          ENNReal.mul_inv (.inl hμ0) (.inl (hw.measure_ball_lt_top x r).ne)]
        ring
    _ ≤ μ.muckenhouptApConst p w * ∫⁻ z in ball x r, g z ^ p * w z ∂μ := by gcongr

/-- **`A₁` ball-average bound:** for `w ∈ A₁` and `g : X → ℝ≥0∞`,
`w(B) (⨍⁻_B g dμ) ≤ [w]_{A₁} ∫_B g w dμ`. -/
theorem IsMuckenhouptA1.measure_mul_setLAverage_le (hw : μ.IsMuckenhouptA1 w)
    (g : X → ℝ≥0∞) (x : X) (r : ℝ) :
    (μ.withDensity w) (ball x r) * ⨍⁻ z in ball x r, g z ∂μ ≤
      μ.muckenhouptA1Const w * ∫⁻ z in ball x r, g z * w z ∂μ := by
  rw [withDensity_apply w measurableSet_ball,
    ← measure_mul_setLAverage _ (hw.measure_ball_lt_top x r).ne, setLAverage_eq (f := g)]
  calc (μ (ball x r) * ⨍⁻ z in ball x r, w z ∂μ) * ((∫⁻ z in ball x r, g z ∂μ) / μ (ball x r))
      = (⨍⁻ z in ball x r, w z ∂μ) *
          (μ (ball x r) * ((∫⁻ z in ball x r, g z ∂μ) / μ (ball x r))) := by ring
    _ ≤ (⨍⁻ z in ball x r, w z ∂μ) * ∫⁻ z in ball x r, g z ∂μ := by
        gcongr; exact ENNReal.mul_div_le
    _ ≤ ∫⁻ z in ball x r, (⨍⁻ y in ball x r, w y ∂μ) * g z ∂μ := lintegral_const_mul_le _ _
    _ ≤ ∫⁻ z in ball x r, μ.muckenhouptA1Const w * (g z * w z) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae hw.ae_uncenteredMaximalFunction_le,
          ae_restrict_mem measurableSet_ball] with z hz hzb
        calc (⨍⁻ y in ball x r, w y ∂μ) * g z
            ≤ uncenteredMaximalFunction μ w z * g z := by
              gcongr; exact setLAverage_le_uncenteredMaximalFunction μ w hzb
          _ ≤ (μ.muckenhouptA1Const w * w z) * g z := by gcongr
          _ = μ.muckenhouptA1Const w * (g z * w z) := by ring
    _ = μ.muckenhouptA1Const w * ∫⁻ z in ball x r, g z * w z ∂μ :=
        lintegral_const_mul' _ _ hw.const_lt_top.ne

/-- **Weighted weak-type `(p, p)` inequality for `M_u` with `A_p` weights:** if `μ` is doubling
with constant `D` and `w ∈ A_p` (`1 < p`), then for every `f` and every `t : ℝ≥0∞`,
`t ^ p * w({M_u f > t}) ≤ D ^ (2 * p) * [w]_{A_p} * ∫ ‖f‖ₑ ^ p * w dμ`. -/
theorem IsMuckenhouptAp.rpow_mul_meas_lt_uncenteredMaximalFunction_le (hD : IsDoubling μ D)
    (hw : μ.IsMuckenhouptAp p w) (f : X → F) (t : ℝ≥0∞) :
    t ^ p * (μ.withDensity w) {x | t < uncenteredMaximalFunction μ f x} ≤
      (D : ℝ≥0∞) ^ (2 * p) * μ.muckenhouptApConst p w * ∫⁻ x, ‖f x‖ₑ ^ p * w x ∂μ := by
  have hp0 : 0 < p := one_pos.trans hw.one_lt
  refine weakType_of_ball_bound hD hw.aemeasurable hw.ae_pos f
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp))
      hw.const_lt_top.ne) (Φ := (· ^ p)) fun y r hr ht htr ↦ ?_
  obtain ⟨g, hgm, hgf, hgeq⟩ := exists_measurable_le_lintegral_eq (μ.restrict (ball y r)) (‖f ·‖ₑ)
  have hle := htr g (by rwa [setLAverage_eq, ← hgeq, ← setLAverage_eq])
  have hAp4 := hw.measure_mul_rpow_setLAverage_le (g := (ball y r).indicator g)
    (hgm.indicator measurableSet_ball).aemeasurable y (4 * r)
  have hrhs4 : ∫⁻ z in ball y (4 * r), ((ball y r).indicator g z) ^ p * w z ∂μ ≤
      ∫⁻ z in ball y r, ‖f z‖ₑ ^ p * w z ∂μ := by
    have hind : (fun z ↦ ((ball y r).indicator g z) ^ p * w z) =
        (ball y r).indicator (fun z ↦ g z ^ p * w z) := by
      ext z; by_cases hz : z ∈ ball y r <;> simp [hz, ENNReal.zero_rpow_of_pos hp0]
    rw [hind, setLIntegral_indicator measurableSet_ball,
      inter_eq_left.2 (ball_subset_ball (by linarith))]
    exact lintegral_mono fun z ↦ by gcongr; exact hgf z
  have hpow := ENNReal.rpow_le_rpow hle hp0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    Nat.cast_ofNat] at hpow
  calc t ^ p * (μ.withDensity w) (ball y (4 * r))
      ≤ ((D : ℝ≥0∞) ^ (2 * p) * (⨍⁻ z in ball y (4 * r), (ball y r).indicator g z ∂μ) ^ p) *
          (μ.withDensity w) (ball y (4 * r)) := by gcongr
    _ = (D : ℝ≥0∞) ^ (2 * p) * ((μ.withDensity w) (ball y (4 * r)) *
          (⨍⁻ z in ball y (4 * r), (ball y r).indicator g z ∂μ) ^ p) := by ring
    _ ≤ (D : ℝ≥0∞) ^ (2 * p) * (μ.muckenhouptApConst p w *
          ∫⁻ z in ball y r, ‖f z‖ₑ ^ p * w z ∂μ) := by
        exact mul_le_mul' le_rfl (hAp4.trans (mul_le_mul' le_rfl hrhs4))
    _ = (D : ℝ≥0∞) ^ (2 * p) * μ.muckenhouptApConst p w *
          ∫⁻ z in ball y r, ‖f z‖ₑ ^ p * w z ∂μ := by ring

/-- **Weighted weak-type `(1, 1)` inequality for `M_u` with `A₁` weights:** if `μ` is doubling
with constant `D` and `w ∈ A₁`, then for every `f` and every `t : ℝ≥0∞`,
`t * w({M_u f > t}) ≤ D ^ 2 * [w]_{A₁} * ∫ ‖f‖ₑ * w dμ`. -/
theorem IsMuckenhouptA1.mul_meas_lt_uncenteredMaximalFunction_le (hD : IsDoubling μ D)
    (hw : μ.IsMuckenhouptA1 w) (f : X → F) (t : ℝ≥0∞) :
    t * (μ.withDensity w) {x | t < uncenteredMaximalFunction μ f x} ≤
      (D : ℝ≥0∞) ^ 2 * μ.muckenhouptA1Const w * ∫⁻ x, ‖f x‖ₑ * w x ∂μ := by
  refine weakType_of_ball_bound hD hw.aemeasurable hw.ae_pos f
    (ENNReal.mul_ne_top (by simp) hw.const_lt_top.ne) (Φ := id) fun y r hr ht htr ↦ ?_
  have hle := htr (fun z ↦ ‖f z‖ₑ) ht
  have hA1 := hw.measure_mul_setLAverage_le ((ball y r).indicator fun z ↦ ‖f z‖ₑ) y (4 * r)
  have hrhs4 : ∫⁻ z in ball y (4 * r), (ball y r).indicator (fun z ↦ ‖f z‖ₑ) z * w z ∂μ =
      ∫⁻ z in ball y r, ‖f z‖ₑ * w z ∂μ := by
    have hind : (fun z ↦ (ball y r).indicator (fun z ↦ ‖f z‖ₑ) z * w z) =
        (ball y r).indicator (fun z ↦ ‖f z‖ₑ * w z) := by
      ext z; by_cases hz : z ∈ ball y r <;> simp [hz]
    rw [hind, setLIntegral_indicator measurableSet_ball,
      inter_eq_left.2 (ball_subset_ball (by linarith))]
  calc t * (μ.withDensity w) (ball y (4 * r))
      ≤ ((D : ℝ≥0∞) ^ 2 * ⨍⁻ z in ball y (4 * r),
          (ball y r).indicator (fun z ↦ ‖f z‖ₑ) z ∂μ) *
          (μ.withDensity w) (ball y (4 * r)) := mul_le_mul' hle le_rfl
    _ = (D : ℝ≥0∞) ^ 2 * ((μ.withDensity w) (ball y (4 * r)) *
          ⨍⁻ z in ball y (4 * r), (ball y r).indicator (fun z ↦ ‖f z‖ₑ) z ∂μ) := by ring
    _ ≤ (D : ℝ≥0∞) ^ 2 * (μ.muckenhouptA1Const w * ∫⁻ z in ball y r, ‖f z‖ₑ * w z ∂μ) := by
        rw [hrhs4] at hA1; gcongr
    _ = (D : ℝ≥0∞) ^ 2 * μ.muckenhouptA1Const w * ∫⁻ z in ball y r, ‖f z‖ₑ * w z ∂μ := by ring

end MeasureTheory.Measure
