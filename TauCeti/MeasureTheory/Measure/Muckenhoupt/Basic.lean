/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction
-- `TauCeti.MeasureTheory.Integral.MeanInequalities` is imported privately: it supplies the
-- weighted Hölder inequality `TauCeti.rpow_lintegral_le_weighted`, used only in a proof.
import TauCeti.MeasureTheory.Integral.MeanInequalities

/-!
# Muckenhoupt weights `A_p` and `A₁`

Let `μ` be a measure on a pseudometric space `X` and `w : X → ℝ≥0∞` a weight. For `1 < p < ∞`,
the **Muckenhoupt `A_p` constant** (`MeasureTheory.Measure.muckenhouptApConst`) is
`[w]_{A_p} = sup_{B = B(x, r), r > 0} (⨍_B w dμ) (⨍_B w^{-(p - 1)⁻¹} dμ)^{p - 1}`, and
`w ∈ A_p` (`MeasureTheory.Measure.IsMuckenhouptAp`) when `1 < p`, `w` is a.e. measurable with
`0 < w < ∞` a.e., `μ` is finite on every open ball, and `[w]_{A_p} < ∞`. The **`A₁` constant**
(`MeasureTheory.Measure.muckenhouptA1Const`) is `[w]_{A₁} = essSup (M_u w / w)`, and `w ∈ A₁`
(`MeasureTheory.Measure.IsMuckenhouptA1`) when `w` is a.e. measurable with `0 < w < ∞` a.e.,
`μ` is finite on every open ball, and `[w]_{A₁} < ∞`. Both classes imply that `w` has finite
integral on every open ball (`MeasureTheory.Measure.IsMuckenhouptAp.setLIntegral_ball_lt_top`,
`MeasureTheory.Measure.IsMuckenhouptA1.setLIntegral_ball_lt_top`), are invariant under a.e.
equality, and contain every positive finite constant weight (with `1 < p`
for `A_p`) when `μ` is finite on open balls.

When open sets are measurable, both classes control the average of an arbitrary `g : X → ℝ≥0∞`
over a ball `B` by a weighted integral:
`w(B) (⨍⁻_B g dμ)^p ≤ [w]_{A_p} ∫_B g^p w dμ`
(`MeasureTheory.Measure.IsMuckenhouptAp.measure_mul_rpow_setLAverage_le`) and
`w(B) (⨍⁻_B g dμ) ≤ [w]_{A₁} ∫_B g w dμ`
(`MeasureTheory.Measure.IsMuckenhouptA1.measure_mul_setLAverage_le`).

## References

* B. Muckenhoupt, *Weighted norm inequalities for the Hardy maximal function*, Trans. Amer.
  Math. Soc. **165** (1972), 207–226.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249, 2014, §7.1.
-/

public section

namespace MeasureTheory.Measure

open MeasureTheory Metric TauCeti
open scoped ENNReal

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The **Muckenhoupt `A_p` constant** of a weight `w : X → ℝ≥0∞` with respect to `μ`: the
supremum over all open balls `B(x, r)` (`r > 0`) of
`(⨍_B w dμ) (⨍_B w^{-(p - 1)⁻¹} dμ)^{p - 1}`. Intended for `1 < p < ∞` (junk value for
`p ≤ 1`). -/
noncomputable def muckenhouptApConst (μ : Measure X) (p : ℝ) (w : X → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (x : X) (r : ℝ) (_ : 0 < r),
    (⨍⁻ z in ball x r, w z ∂μ) * (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1)

/-- The defining formula of `MeasureTheory.Measure.muckenhouptApConst`. -/
theorem muckenhouptApConst_def (μ : Measure X) (p : ℝ) (w : X → ℝ≥0∞) :
    μ.muckenhouptApConst p w =
      ⨆ (x : X) (r : ℝ) (_ : 0 < r),
        (⨍⁻ z in ball x r, w z ∂μ) * (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) :=
  (rfl)

/-- A weight `w : X → ℝ≥0∞` belongs to the **Muckenhoupt class `A_p`** (`1 < p < ∞`) with
respect to `μ` if `μ` is finite on every open ball, `w` is a.e. measurable with `0 < w < ∞`
almost everywhere, and `[w]_{A_p} < ∞`. -/
structure IsMuckenhouptAp (μ : Measure X) (p : ℝ) (w : X → ℝ≥0∞) : Prop where
  /-- The exponent `p` satisfies `1 < p`. -/
  one_lt : 1 < p
  /-- The weight `w` is almost everywhere measurable with respect to `μ`. -/
  aemeasurable : AEMeasurable w μ
  /-- The weight `w` is strictly positive almost everywhere with respect to `μ`. -/
  ae_pos : ∀ᵐ x ∂μ, 0 < w x
  /-- The weight `w` is finite almost everywhere with respect to `μ`. -/
  ae_lt_top : ∀ᵐ x ∂μ, w x < ∞
  /-- The measure `μ` is finite on every open ball. -/
  measure_ball_lt_top : ∀ (x : X) (r : ℝ), μ (ball x r) < ∞
  /-- The Muckenhoupt `A_p` constant `μ.muckenhouptApConst p w` is finite. -/
  const_lt_top : μ.muckenhouptApConst p w < ∞

/-- The **Muckenhoupt `A₁` constant** of a weight `w : X → ℝ≥0∞` with respect to `μ`: the
essential supremum of `M_u w / w`. -/
noncomputable def muckenhouptA1Const (μ : Measure X) (w : X → ℝ≥0∞) : ℝ≥0∞ :=
  essSup (fun x ↦ uncenteredMaximalFunction μ w x / w x) μ

/-- The defining formula of `MeasureTheory.Measure.muckenhouptA1Const`. -/
theorem muckenhouptA1Const_def (μ : Measure X) (w : X → ℝ≥0∞) :
    μ.muckenhouptA1Const w = essSup (fun x ↦ uncenteredMaximalFunction μ w x / w x) μ :=
  (rfl)

/-- A weight `w : X → ℝ≥0∞` belongs to the **Muckenhoupt class `A₁`** with respect to `μ` if
`μ` is finite on every open ball, `w` is a.e. measurable with `0 < w < ∞` almost everywhere,
and `[w]_{A₁} < ∞`. -/
structure IsMuckenhouptA1 (μ : Measure X) (w : X → ℝ≥0∞) : Prop where
  /-- The weight `w` is almost everywhere measurable with respect to `μ`. -/
  aemeasurable : AEMeasurable w μ
  /-- The weight `w` is strictly positive almost everywhere with respect to `μ`. -/
  ae_pos : ∀ᵐ x ∂μ, 0 < w x
  /-- The weight `w` is finite almost everywhere with respect to `μ`. -/
  ae_lt_top : ∀ᵐ x ∂μ, w x < ∞
  /-- The measure `μ` is finite on every open ball. -/
  measure_ball_lt_top : ∀ (x : X) (r : ℝ), μ (ball x r) < ∞
  /-- The Muckenhoupt `A₁` constant `μ.muckenhouptA1Const w` is finite. -/
  const_lt_top : μ.muckenhouptA1Const w < ∞

variable {μ : Measure X} {p : ℝ} {w v : X → ℝ≥0∞}

/-- The Muckenhoupt `A_p` constant is invariant under a.e. equality of weights. -/
theorem muckenhouptApConst_congr_ae (h : w =ᵐ[μ] v) :
    μ.muckenhouptApConst p w = μ.muckenhouptApConst p v := by
  simp only [muckenhouptApConst_def]
  refine iSup_congr fun x ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  rw [laverage_congr (ae_restrict_of_ae h),
    laverage_congr (ae_restrict_of_ae (h.mono fun _ hz ↦ congrArg (· ^ (-(p - 1)⁻¹)) hz))]

/-- Membership in `A_p` is preserved under a.e. equality of weights. -/
theorem IsMuckenhouptAp.congr_ae (hw : μ.IsMuckenhouptAp p w) (h : w =ᵐ[μ] v) :
    μ.IsMuckenhouptAp p v :=
  ⟨hw.one_lt, hw.aemeasurable.congr h, hw.ae_pos.congr (h.mono fun _ hz ↦ by rw [hz]),
    hw.ae_lt_top.congr (h.mono fun _ hz ↦ by rw [hz]), hw.measure_ball_lt_top,
    muckenhouptApConst_congr_ae h ▸ hw.const_lt_top⟩

/-- Membership in `A_p` is invariant under a.e. equality of weights. -/
theorem isMuckenhouptAp_congr_ae (h : w =ᵐ[μ] v) :
    μ.IsMuckenhouptAp p w ↔ μ.IsMuckenhouptAp p v :=
  ⟨fun hw ↦ hw.congr_ae h, fun hv ↦ hv.congr_ae h.symm⟩

/-- Characterization of `μ.muckenhouptApConst p w ≤ C`: every open ball of positive radius has
`A_p` product at most `C`. -/
theorem muckenhouptApConst_le_iff {C : ℝ≥0∞} :
    μ.muckenhouptApConst p w ≤ C ↔
      ∀ (x : X) (r : ℝ), 0 < r →
        (⨍⁻ z in ball x r, w z ∂μ) * (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) ≤ C := by
  simp only [muckenhouptApConst_def, iSup_le_iff]

/-- Each open ball's `A_p` product is bounded by `MeasureTheory.Measure.muckenhouptApConst`. -/
theorem setLAverage_mul_setLAverage_rpow_le_muckenhouptApConst (μ : Measure X) (p : ℝ)
    (w : X → ℝ≥0∞) (x : X) (r : ℝ) :
    (⨍⁻ z in ball x r, w z ∂μ) * (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) ≤
      μ.muckenhouptApConst p w := by
  rcases lt_or_ge 0 r with hr | hr
  · exact muckenhouptApConst_le_iff.1 le_rfl x r hr
  · simp [ball_eq_empty.2 hr]

/-- Every `A_p` weight has finite integral on every open ball. -/
theorem IsMuckenhouptAp.setLIntegral_ball_lt_top (hw : μ.IsMuckenhouptAp p w) (x : X) (r : ℝ) :
    ∫⁻ z in ball x r, w z ∂μ < ∞ := by
  rcases eq_or_ne (μ (ball x r)) 0 with h0 | h0
  · simp [restrict_eq_zero.2 h0]
  have hfin := hw.measure_ball_lt_top x r
  have hp' : 0 < p - 1 := sub_pos.2 hw.one_lt
  have hσ : 0 < (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) := by
    refine ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 ?_) hp'.le
    rw [setLAverage_eq, ENNReal.div_ne_zero]
    refine ⟨fun hI ↦ ?_, hfin.ne⟩
    have hae := (lintegral_eq_zero_iff' (hw.aemeasurable.pow_const _).restrict).1 hI
    obtain ⟨z, -, hz, hz0, hztop⟩ := exists_mem_of_measure_ne_zero_of_ae h0
      (hae.and (ae_restrict_of_ae (hw.ae_pos.and hw.ae_lt_top)))
    exact (ENNReal.rpow_pos hz0 hztop.ne).ne' hz
  have hle := setLAverage_mul_setLAverage_rpow_le_muckenhouptApConst μ p w x r
  have havg : ⨍⁻ z in ball x r, w z ∂μ < ∞ :=
    ENNReal.lt_top_of_mul_ne_top_left (hle.trans_lt hw.const_lt_top).ne hσ.ne'
  rw [← measure_mul_setLAverage w hfin.ne]
  exact ENNReal.mul_lt_top hfin havg

/-- **`A_p` ball-average bound:** for `w ∈ A_p` and every `g : X → ℝ≥0∞`,
`w(B) (⨍⁻_B g dμ)^p ≤ [w]_{A_p} ∫_B g^p w dμ`. No measurability of `g` is assumed. -/
theorem IsMuckenhouptAp.measure_mul_rpow_setLAverage_le
    (hw : μ.IsMuckenhouptAp p w) (g : X → ℝ≥0∞) (x : X) (r : ℝ) :
    (μ.withDensity w) (ball x r) * (⨍⁻ z in ball x r, g z ∂μ) ^ p ≤
      μ.muckenhouptApConst p w * ∫⁻ z in ball x r, g z ^ p * w z ∂μ := by
  have : SigmaFinite μ := ⟨⟨⟨fun n ↦ ball x n, fun _ ↦ trivial,
    fun n ↦ hw.measure_ball_lt_top x n, Metric.iUnion_ball_nat x⟩⟩⟩
  have hfin := (hw.measure_ball_lt_top x r).ne
  -- The weighted Hölder inequality for the normalised measure of the ball.
  have hH : (⨍⁻ z in ball x r, g z ∂μ) ^ p ≤ (⨍⁻ z in ball x r, g z ^ p * w z ∂μ) *
      (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) := by
    simp only [laverage_eq']
    exact (hw.aemeasurable.restrict.smul_measure _).rpow_lintegral_le_weighted
      (ae_smul_measure (ae_restrict_of_ae <| (hw.ae_pos.and hw.ae_lt_top).mono
        fun z hz _ ↦ ⟨hz.1.ne', hz.2.ne⟩) _) hw.one_lt
  -- Rewrite `w(B)` and `∫_B g^p w` through averages and factor out the `A_p` constant.
  calc (μ.withDensity w) (ball x r) * (⨍⁻ z in ball x r, g z ∂μ) ^ p
      ≤ (μ (ball x r) * ⨍⁻ z in ball x r, w z ∂μ) * ((⨍⁻ z in ball x r, g z ^ p * w z ∂μ) *
          (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1)) := by
        rw [withDensity_apply' w (ball x r), measure_mul_setLAverage _ hfin]
        gcongr
    _ = ((⨍⁻ z in ball x r, w z ∂μ) * (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1)) *
          (μ (ball x r) * ⨍⁻ z in ball x r, g z ^ p * w z ∂μ) := by ring
    _ ≤ μ.muckenhouptApConst p w * ∫⁻ z in ball x r, g z ^ p * w z ∂μ := by
        rw [measure_mul_setLAverage _ hfin]
        gcongr
        exact setLAverage_mul_setLAverage_rpow_le_muckenhouptApConst μ p w x r

/-- The Muckenhoupt `A₁` constant is invariant under a.e. equality of weights. -/
theorem muckenhouptA1Const_congr_ae (h : w =ᵐ[μ] v) :
    μ.muckenhouptA1Const w = μ.muckenhouptA1Const v := by
  have hM : uncenteredMaximalFunction μ w = uncenteredMaximalFunction μ v :=
    funext fun _ ↦ uncenteredMaximalFunction_congr_ae (h.mono fun _ hz ↦ by rw [hz])
  simp only [muckenhouptA1Const_def, hM]
  exact essSup_congr_ae (h.mono fun _ hz ↦ congrArg (_ / ·) hz)

/-- Membership in `A₁` is preserved under a.e. equality of weights. -/
theorem IsMuckenhouptA1.congr_ae (hw : μ.IsMuckenhouptA1 w) (h : w =ᵐ[μ] v) :
    μ.IsMuckenhouptA1 v :=
  ⟨hw.aemeasurable.congr h, hw.ae_pos.congr (h.mono fun _ hz ↦ by rw [hz]),
    hw.ae_lt_top.congr (h.mono fun _ hz ↦ by rw [hz]), hw.measure_ball_lt_top,
    muckenhouptA1Const_congr_ae h ▸ hw.const_lt_top⟩

/-- Membership in `A₁` is invariant under a.e. equality of weights. -/
theorem isMuckenhouptA1_congr_ae (h : w =ᵐ[μ] v) :
    μ.IsMuckenhouptA1 w ↔ μ.IsMuckenhouptA1 v :=
  ⟨fun hw ↦ hw.congr_ae h, fun hv ↦ hv.congr_ae h.symm⟩

/-- To bound `MeasureTheory.Measure.muckenhouptA1Const` by `C`, it suffices that
`M_u w ≤ C * w` a.e. -/
theorem muckenhouptA1Const_le_of_ae_le {C : ℝ≥0∞}
    (h : ∀ᵐ x ∂μ, uncenteredMaximalFunction μ w x ≤ C * w x) : μ.muckenhouptA1Const w ≤ C := by
  rw [muckenhouptA1Const_def]
  exact essSup_le_of_ae_le C (h.mono fun _ hx ↦ ENNReal.div_le_of_le_mul hx)

/-- Characterization of `[w]_{A₁} ≤ C` for a weight satisfying `0 < w < ∞` almost everywhere. -/
theorem muckenhouptA1Const_le_iff (hw0 : ∀ᵐ x ∂μ, 0 < w x) (hwtop : ∀ᵐ x ∂μ, w x < ∞) {C : ℝ≥0∞} :
    μ.muckenhouptA1Const w ≤ C ↔ ∀ᵐ x ∂μ, uncenteredMaximalFunction μ w x ≤ C * w x := by
  constructor
  · intro hC; rw [muckenhouptA1Const_def] at hC
    filter_upwards [ae_le_essSup (μ := μ) (f := fun x ↦ uncenteredMaximalFunction μ w x / w x),
      hw0, hwtop] with x hx hx0 hxtop
    exact (ENNReal.div_le_iff_le_mul (.inl hx0.ne') (.inl hxtop.ne)).1 (hx.trans hC)
  · exact muckenhouptA1Const_le_of_ae_le

/-- The defining pointwise a.e. inequality of an `A₁` weight: `M_u w x ≤ [w]_{A₁} * w x` a.e. -/
theorem IsMuckenhouptA1.ae_uncenteredMaximalFunction_le (hw : μ.IsMuckenhouptA1 w) :
    ∀ᵐ x ∂μ, uncenteredMaximalFunction μ w x ≤ μ.muckenhouptA1Const w * w x :=
  (muckenhouptA1Const_le_iff hw.ae_pos hw.ae_lt_top).1 le_rfl

/-- Every `A₁` weight has finite integral on every open ball. -/
theorem IsMuckenhouptA1.setLIntegral_ball_lt_top (hw : μ.IsMuckenhouptA1 w) (x : X) (r : ℝ) :
    ∫⁻ z in ball x r, w z ∂μ < ∞ := by
  rcases eq_or_ne (μ (ball x r)) 0 with h0 | h0
  · simp [restrict_eq_zero.2 h0]
  have hgood : ∀ᵐ z ∂μ, uncenteredMaximalFunction μ w z ≤ μ.muckenhouptA1Const w * w z ∧ w z < ∞ :=
    hw.ae_uncenteredMaximalFunction_le.and hw.ae_lt_top
  obtain ⟨z, hz, hMz, hztop⟩ := exists_mem_of_measure_ne_zero_of_ae h0 (ae_restrict_of_ae hgood)
  have hfin := hw.measure_ball_lt_top x r
  calc ∫⁻ y in ball x r, w y ∂μ
      ≤ μ (ball x r) * uncenteredMaximalFunction μ w z := by
        simpa using setLIntegral_ball_le_measure_mul_uncenteredMaximalFunction (f := w) hfin.ne hz
    _ < ∞ := ENNReal.mul_lt_top hfin (hMz.trans_lt (ENNReal.mul_lt_top hw.const_lt_top hztop))

/-- **`A₁` ball-average bound:** for `w ∈ A₁` and `g : X → ℝ≥0∞`,
`w(B) (⨍⁻_B g dμ) ≤ [w]_{A₁} ∫_B g w dμ`. -/
theorem IsMuckenhouptA1.measure_mul_setLAverage_le
    (hw : μ.IsMuckenhouptA1 w) (g : X → ℝ≥0∞) (x : X) (r : ℝ) :
    (μ.withDensity w) (ball x r) * ⨍⁻ z in ball x r, g z ∂μ ≤
      μ.muckenhouptA1Const w * ∫⁻ z in ball x r, g z * w z ∂μ := by
  have : SigmaFinite μ := ⟨⟨⟨fun n ↦ ball x n, fun _ ↦ trivial,
    fun n ↦ hw.measure_ball_lt_top x n, Metric.iUnion_ball_nat x⟩⟩⟩
  have hfin := (hw.measure_ball_lt_top x r).ne
  have hae : ∀ᵐ z ∂μ.restrict (ball x r),
      ⨍⁻ y in ball x r, w y ∂μ ≤ μ.muckenhouptA1Const w * w z :=
    (ae_restrict_iff₀ (nullMeasurableSet_le aemeasurable_const
      (hw.aemeasurable.restrict.const_mul _))).2 <|
      hw.ae_uncenteredMaximalFunction_le.mono fun z hz hzb ↦
        (setLAverage_le_uncenteredMaximalFunction μ w hzb).trans hz
  calc (μ.withDensity w) (ball x r) * ⨍⁻ z in ball x r, g z ∂μ
      = (⨍⁻ z in ball x r, w z ∂μ) * ∫⁻ z in ball x r, g z ∂μ := by
        rw [withDensity_apply' w (ball x r), ← measure_mul_setLAverage w hfin,
          mul_assoc, mul_left_comm, measure_mul_setLAverage g hfin]
    _ ≤ ∫⁻ z in ball x r, (⨍⁻ y in ball x r, w y ∂μ) * g z ∂μ := lintegral_const_mul_le _ _
    _ ≤ ∫⁻ z in ball x r, μ.muckenhouptA1Const w * (g z * w z) ∂μ := by
        refine lintegral_mono_ae (hae.mono fun z hz ↦ ?_)
        calc (⨍⁻ y in ball x r, w y ∂μ) * g z
            ≤ (μ.muckenhouptA1Const w * w z) * g z := by gcongr
          _ = μ.muckenhouptA1Const w * (g z * w z) := by ring
    _ = μ.muckenhouptA1Const w * ∫⁻ z in ball x r, g z * w z ∂μ :=
        lintegral_const_mul' _ _ hw.const_lt_top.ne

/-- A positive finite constant is an `A_p` weight for any measure finite on open balls. -/
theorem isMuckenhouptAp_const {c : ℝ≥0∞} (hp : 1 < p) (hc0 : 0 < c) (hctop : c < ∞)
    (hμ : ∀ (x : X) (r : ℝ), μ (ball x r) < ∞) : μ.IsMuckenhouptAp p (fun _ ↦ c) := by
  refine ⟨hp, aemeasurable_const, .of_forall fun _ ↦ hc0, .of_forall fun _ ↦ hctop, hμ,
    lt_of_le_of_lt (muckenhouptApConst_le_iff.2 fun x r _ ↦ ?_) ENNReal.one_lt_top⟩
  rcases eq_or_ne (μ (ball x r)) 0 with h0 | h0
  · simp [restrict_eq_zero.2 h0]
  have hp' : 0 < p - 1 := sub_pos.2 hp
  rw [setLAverage_const h0 (hμ x r).ne, setLAverage_const h0 (hμ x r).ne, ← ENNReal.rpow_mul,
    neg_mul, inv_mul_cancel₀ hp'.ne', ENNReal.rpow_neg_one, ENNReal.mul_inv_cancel hc0.ne' hctop.ne]

/-- A positive finite constant is an `A₁` weight for any measure finite on open balls. -/
theorem isMuckenhouptA1_const {c : ℝ≥0∞} (hc0 : 0 < c) (hctop : c < ∞)
    (hμ : ∀ (x : X) (r : ℝ), μ (ball x r) < ∞) : μ.IsMuckenhouptA1 (fun _ ↦ c) :=
  ⟨aemeasurable_const, .of_forall fun _ ↦ hc0, .of_forall fun _ ↦ hctop, hμ,
    lt_of_le_of_lt
      (muckenhouptA1Const_le_of_ae_le (.of_forall fun x ↦ by
        simpa using uncenteredMaximalFunction_const_le μ c x))
      ENNReal.one_lt_top⟩

end MeasureTheory.Measure
