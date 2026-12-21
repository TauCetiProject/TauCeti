/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction

/-!
# Muckenhoupt weights `A_p` and `A₁`

Let `μ` be a measure on a pseudometric space `X` and `w : X → ℝ≥0∞` a weight. For `1 < p < ∞`,
the **Muckenhoupt `A_p` constant** (`TauCeti.muckenhouptApConst`) is
`[w]_{A_p} = sup_{B = B(x, r), r > 0} (⨍_B w dμ) (⨍_B w^{-(p - 1)⁻¹} dμ)^{p - 1}`, and
`w ∈ A_p` (`TauCeti.IsMuckenhouptAp`) when `1 < p`, `w` is a.e. measurable with `0 < w < ∞`
a.e., `μ` is finite on every open ball, and `[w]_{A_p} < ∞`. The **`A₁` constant**
(`TauCeti.muckenhouptA1Const`) is `[w]_{A₁} = essSup (M_u w / w)`, and `w ∈ A₁`
(`TauCeti.IsMuckenhouptA1`) when `w` is a.e. measurable with `0 < w < ∞` a.e., `μ` is finite
on every open ball, and `[w]_{A₁} < ∞`. Both classes imply that `w` has finite integral on every
open ball (`TauCeti.IsMuckenhouptAp.setLIntegral_ball_lt_top`,
`TauCeti.IsMuckenhouptA1.setLIntegral_ball_lt_top`).

## References

* B. Muckenhoupt, *Weighted norm inequalities for the Hardy maximal function*, Trans. Amer.
  Math. Soc. **165** (1972), 207–226.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249, 2014, §7.1.
-/

public section

namespace TauCeti

open MeasureTheory Metric
open scoped ENNReal

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The **Muckenhoupt `A_p` constant** of a weight `w : X → ℝ≥0∞` with respect to `μ`: the
supremum over all open balls `B(x, r)` (`r > 0`) of
`(⨍_B w dμ) (⨍_B w^{-(p - 1)⁻¹} dμ)^{p - 1}`. Intended for `1 < p < ∞` (junk value for
`p ≤ 1`). -/
noncomputable def muckenhouptApConst (μ : Measure X) (p : ℝ) (w : X → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (x : X) (r : ℝ) (_ : 0 < r),
    (⨍⁻ z in ball x r, w z ∂μ) * (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1)

/-- The defining formula of `TauCeti.muckenhouptApConst`. -/
theorem muckenhouptApConst_def (μ : Measure X) (p : ℝ) (w : X → ℝ≥0∞) :
    muckenhouptApConst μ p w =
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
  /-- The Muckenhoupt `A_p` constant `muckenhouptApConst μ p w` is finite. -/
  const_lt_top : muckenhouptApConst μ p w < ∞

/-- The **Muckenhoupt `A₁` constant** of a weight `w : X → ℝ≥0∞` with respect to `μ`: the
essential supremum of `M_u w / w`. -/
noncomputable def muckenhouptA1Const (μ : Measure X) (w : X → ℝ≥0∞) : ℝ≥0∞ :=
  essSup (fun x ↦ uncenteredMaximalFunction μ w x / w x) μ

/-- The defining formula of `TauCeti.muckenhouptA1Const`. -/
theorem muckenhouptA1Const_def (μ : Measure X) (w : X → ℝ≥0∞) :
    muckenhouptA1Const μ w = essSup (fun x ↦ uncenteredMaximalFunction μ w x / w x) μ :=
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
  /-- The Muckenhoupt `A₁` constant `muckenhouptA1Const μ w` is finite. -/
  const_lt_top : muckenhouptA1Const μ w < ∞

variable {μ : Measure X} {p : ℝ} {w : X → ℝ≥0∞}

/-- Characterization of `TauCeti.muckenhouptApConst μ p w ≤ C`: every open ball of positive
radius has `A_p` product at most `C`. -/
theorem muckenhouptApConst_le_iff {C : ℝ≥0∞} :
    muckenhouptApConst μ p w ≤ C ↔
      ∀ (x : X) (r : ℝ), 0 < r →
        (⨍⁻ z in ball x r, w z ∂μ) * (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) ≤ C := by
  simp only [muckenhouptApConst_def, iSup_le_iff]

/-- Each open ball's `A_p` product is bounded by `TauCeti.muckenhouptApConst`. -/
theorem setLAverage_mul_setLAverage_rpow_le_muckenhouptApConst (μ : Measure X) (p : ℝ)
    (w : X → ℝ≥0∞) (x : X) (r : ℝ) :
    (⨍⁻ z in ball x r, w z ∂μ) * (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) ≤
      muckenhouptApConst μ p w := by
  rcases lt_or_ge 0 r with hr | hr
  · exact muckenhouptApConst_le_iff.1 le_rfl x r hr
  · simp [ball_eq_empty.2 hr]

/-- Every `A_p` weight has finite integral on every open ball. -/
theorem IsMuckenhouptAp.setLIntegral_ball_lt_top (hw : IsMuckenhouptAp μ p w) (x : X) (r : ℝ) :
    ∫⁻ z in ball x r, w z ∂μ < ∞ := by
  rcases eq_or_ne (μ (ball x r)) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  have hfin := hw.measure_ball_lt_top x r
  have hp' : 0 < p - 1 := sub_pos.2 hw.one_lt
  have hσ : 0 < (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) := by
    refine ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 ?_) hp'.le
    rw [setLAverage_eq, ENNReal.div_ne_zero]
    refine ⟨fun hI ↦ h0 ?_, hfin.ne⟩
    have hae := (lintegral_eq_zero_iff' (hw.aemeasurable.pow_const _).restrict).1 hI
    have hfalse : ∀ᵐ _ ∂μ.restrict (ball x r), False := by
      filter_upwards [hae, ae_restrict_of_ae hw.ae_pos, ae_restrict_of_ae hw.ae_lt_top]
        with _ hz hz0 hztop
      exact (ENNReal.rpow_pos hz0 hztop.ne).ne' hz
    exact Measure.restrict_eq_zero.1 (by simpa [ae_iff] using hfalse)
  have havg : ⨍⁻ z in ball x r, w z ∂μ < ∞ := by
    by_contra htop
    have hle := setLAverage_mul_setLAverage_rpow_le_muckenhouptApConst μ p w x r
    rw [top_le_iff.1 (not_lt.1 htop), ENNReal.top_mul hσ.ne'] at hle
    exact hw.const_lt_top.not_ge hle
  rw [← measure_mul_setLAverage w hfin.ne]
  exact ENNReal.mul_lt_top hfin havg

/-- To bound `TauCeti.muckenhouptA1Const` by `C`, it suffices that `M_u w ≤ C * w` a.e. -/
theorem muckenhouptA1Const_le_of_ae_le {C : ℝ≥0∞}
    (h : ∀ᵐ x ∂μ, uncenteredMaximalFunction μ w x ≤ C * w x) : muckenhouptA1Const μ w ≤ C := by
  rw [muckenhouptA1Const_def]
  exact essSup_le_of_ae_le C (h.mono fun _ hx ↦ ENNReal.div_le_of_le_mul hx)

/-- Characterization of `[w]_{A₁} ≤ C` for a weight satisfying `0 < w < ∞` almost everywhere. -/
theorem muckenhouptA1Const_le_iff (hw0 : ∀ᵐ x ∂μ, 0 < w x) (hwtop : ∀ᵐ x ∂μ, w x < ∞) {C : ℝ≥0∞} :
    muckenhouptA1Const μ w ≤ C ↔ ∀ᵐ x ∂μ, uncenteredMaximalFunction μ w x ≤ C * w x := by
  constructor
  · intro hC; rw [muckenhouptA1Const_def] at hC
    filter_upwards [ae_le_essSup (μ := μ) (f := fun x ↦ uncenteredMaximalFunction μ w x / w x),
      hw0, hwtop] with x hx hx0 hxtop
    exact (ENNReal.div_le_iff_le_mul (.inl hx0.ne') (.inl hxtop.ne)).1 (hx.trans hC)
  · exact muckenhouptA1Const_le_of_ae_le

/-- The defining pointwise a.e. inequality of an `A₁` weight: `M_u w x ≤ [w]_{A₁} * w x` a.e. -/
theorem IsMuckenhouptA1.ae_uncenteredMaximalFunction_le (hw : IsMuckenhouptA1 μ w) :
    ∀ᵐ x ∂μ, uncenteredMaximalFunction μ w x ≤ muckenhouptA1Const μ w * w x :=
  (muckenhouptA1Const_le_iff hw.ae_pos hw.ae_lt_top).1 le_rfl

/-- Every `A₁` weight has finite integral on every open ball. -/
theorem IsMuckenhouptA1.setLIntegral_ball_lt_top (hw : IsMuckenhouptA1 μ w) (x : X) (r : ℝ) :
    ∫⁻ z in ball x r, w z ∂μ < ∞ := by
  rcases eq_or_ne (μ (ball x r)) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  have hgood : ∀ᵐ z ∂μ, uncenteredMaximalFunction μ w z ≤ muckenhouptA1Const μ w * w z ∧ w z < ∞ :=
    hw.ae_uncenteredMaximalFunction_le.and hw.ae_lt_top
  obtain ⟨z, hz, hMz, hztop⟩ :
      ∃ z ∈ ball x r, uncenteredMaximalFunction μ w z ≤ muckenhouptA1Const μ w * w z ∧ w z < ∞ := by
    by_contra h
    refine h0 (measure_mono_null ?_ (ae_iff.1 hgood))
    exact fun y hy hgy ↦ h ⟨y, hy, hgy⟩
  have hfin := hw.measure_ball_lt_top x r
  calc ∫⁻ y in ball x r, w y ∂μ
      ≤ μ (ball x r) * uncenteredMaximalFunction μ w z := by
        simpa using setLIntegral_ball_le_measure_mul_uncenteredMaximalFunction (f := w) hfin.ne hz
    _ < ∞ := ENNReal.mul_lt_top hfin (hMz.trans_lt (ENNReal.mul_lt_top hw.const_lt_top hztop))

/-- A positive finite constant is an `A_p` weight for any measure finite on open balls. -/
theorem isMuckenhouptAp_const {c : ℝ≥0∞} (hp : 1 < p) (hc0 : 0 < c) (hctop : c < ∞)
    (hμ : ∀ (x : X) (r : ℝ), μ (ball x r) < ∞) : IsMuckenhouptAp μ p (fun _ ↦ c) := by
  refine ⟨hp, aemeasurable_const, .of_forall fun _ ↦ hc0, .of_forall fun _ ↦ hctop, hμ,
    lt_of_le_of_lt (muckenhouptApConst_le_iff.2 fun x r _ ↦ ?_) ENNReal.one_lt_top⟩
  rcases eq_or_ne (μ (ball x r)) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  have hp' : 0 < p - 1 := sub_pos.2 hp
  rw [setLAverage_const h0 (hμ x r).ne, setLAverage_const h0 (hμ x r).ne, ← ENNReal.rpow_mul,
    neg_mul, inv_mul_cancel₀ hp'.ne', ENNReal.rpow_neg_one, ENNReal.mul_inv_cancel hc0.ne' hctop.ne]

end TauCeti
