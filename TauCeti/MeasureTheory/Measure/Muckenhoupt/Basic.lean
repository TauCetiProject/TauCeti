/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction
-- `TauCeti.MeasureTheory.Integral.MeanInequalities.Weighted` and
-- `TauCeti.MeasureTheory.Measure.WithDensity.Restrict` are imported privately: they supply
-- `AEMeasurable.rpow_lintegral_le_weighted` and `MeasureTheory.withDensity_apply_of_ne_top`,
-- used only in proofs.
import TauCeti.MeasureTheory.Integral.MeanInequalities.Weighted
import TauCeti.MeasureTheory.Measure.WithDensity.Restrict
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.PowerMean

/-!
# Muckenhoupt weights `A_p` and `A₁`

Let `μ` be a measure on a pseudometric space `X` and `w : X → ℝ≥0∞` a weight. For `1 < p < ∞`,
the **Muckenhoupt `A_p` constant** (`MeasureTheory.Measure.muckenhouptApConst`) is
`[w]_{A_p} = sup_{B = B(x, r), r > 0} (⨍_B w dμ) (⨍_B w^{-(p - 1)⁻¹} dμ)^{p - 1}`, and
`w ∈ A_p` (`MeasureTheory.Measure.IsMuckenhouptAp`) when `1 < p`, `w` is a.e. measurable with
`0 < w < ∞` a.e., `μ` is finite on every open ball, and `[w]_{A_p} < ∞`. The **`A₁` constant**
(`MeasureTheory.Measure.muckenhouptA1Const`) is `[w]_{A₁} = essSup (M_u w / w)`, and `w ∈ A₁`
(`MeasureTheory.Measure.IsMuckenhouptA1`) when `w` is a.e. measurable with `0 < w < ∞` a.e.,
`μ` is finite on every open ball, and `[w]_{A₁} < ∞`.
If `μ` is finite on every open ball and `w` is a.e. measurable with `M_u w ≤ C * w` a.e. for some
`C < ∞`, then `w` vanishes a.e., is infinite a.e., or is an `A₁` weight
(`MeasureTheory.Measure.ae_eq_zero_or_ae_eq_top_or_isMuckenhouptA1`).
Both classes imply that `w` has finite
integral on every open ball (`MeasureTheory.Measure.IsMuckenhouptAp.setLIntegral_ball_lt_top`,
`MeasureTheory.Measure.IsMuckenhouptA1.setLIntegral_ball_lt_top`), are invariant under a.e.
equality, and contain every positive finite constant weight (with `1 < p`
for `A_p`) when `μ` is finite on open balls.

The classes are nested: if `1 < p ≤ q`, then `[w]_{A_q} ≤ [w]_{A_p}`
(`MeasureTheory.Measure.muckenhouptApConst_le_of_exponent_le`) and `A_p ⊆ A_q`
(`MeasureTheory.Measure.IsMuckenhouptAp.mono_exponent`). They are dual to each other: if `p` and
`q` are Hölder conjugate, then `[w ^ (1 - q)]_{A_q} = [w]_{A_p} ^ (q - 1)`
(`MeasureTheory.Measure.muckenhouptApConst_rpow_one_sub`), and `w ^ (1 - q) ∈ A_q` if and only if
`w ∈ A_p` (`MeasureTheory.Measure.isMuckenhouptAp_rpow_one_sub_iff`).

The reverse direction of Jones's factorization
shows that if `w₀, w₁ ∈ A₁` and `1 < p`, then `w₀ * w₁ ^ (1 - p) ∈ A_p` with
`[w₀ * w₁ ^ (1 - p)]_{A_p} ≤ [w₀]_{A₁} * [w₁]_{A₁} ^ (p - 1)`
(`MeasureTheory.Measure.muckenhouptApConst_mul_rpow_one_sub_le`,
`MeasureTheory.Measure.IsMuckenhouptA1.isMuckenhouptAp_mul_rpow_one_sub`), and specializing
to `w₁ = 1` yields `A₁ ⊆ A_p` with `[w]_{A_p} ≤ [w]_{A₁}`.

Both classes control the average of an arbitrary `g : X → ℝ≥0∞`
over a ball `B` by a weighted integral:
`w(B) (⨍⁻_B g dμ)^p ≤ [w]_{A_p} ∫_B g^p w dμ`
(`MeasureTheory.Measure.IsMuckenhouptAp.measure_mul_rpow_setLAverage_le`) and
`w(B) (⨍⁻_B g dμ) ≤ [w]_{A₁} ∫_B g w dμ`
(`MeasureTheory.Measure.IsMuckenhouptA1.measure_mul_setLAverage_le`).

For `w ∈ A_p`, the case `g = 1_E` of the first bound compares measure ratios in a ball `B`:
`(μ(E) / μ(B))^p ≤ [w]_{A_p} * (w(E) / w(B))` for every `E ⊆ B`
(`MeasureTheory.Measure.IsMuckenhouptAp.measure_div_rpow_le`). For `E = B` it gives
`1 ≤ [w]_{A_p}` if `μ ≠ 0` (`MeasureTheory.Measure.IsMuckenhouptAp.one_le_muckenhouptApConst`).
Applied to the complement of `E` in `B`, it gives an `A_∞` condition: if `E ⊆ B` and
`μ(E) ≤ α μ(B)`, then `w(E) ≤ (1 - (1 - α)^p / [w]_{A_p}) w(B)`
(`MeasureTheory.Measure.IsMuckenhouptAp.withDensity_le_of_measure_le`).

## References

* B. Muckenhoupt, *Weighted norm inequalities for the Hardy maximal function*, Trans. Amer.
  Math. Soc. **165** (1972), 207–226.
* P. W. Jones, *Factorization of `A_p` weights*, Ann. of Math. (2) **111** (1980), 511–530.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249, 2014, §7.1 and §7.5.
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

/-- **The `A_p` constants decrease in the exponent.** If `1 < p ≤ q`, then
`[w]_{A_q} ≤ [w]_{A_p}` for every `w : X → ℝ≥0∞`, measurable or not. -/
theorem muckenhouptApConst_le_of_exponent_le {q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (w : X → ℝ≥0∞) : μ.muckenhouptApConst q w ≤ μ.muckenhouptApConst p w := by
  refine muckenhouptApConst_le_iff.2 fun x r _ ↦ (mul_le_mul_right ?_ _).trans
    (setLAverage_mul_setLAverage_rpow_le_muckenhouptApConst μ p w x r)
  -- The second factors are power means of `w⁻¹` on the ball, of orders `(q - 1)⁻¹ ≤ (p - 1)⁻¹`.
  simpa only [ENNReal.inv_rpow, ← ENNReal.rpow_neg, inv_inv] using
    laverage_rpow_rpow_inv_le_of_exponent_le (μ := μ.restrict (ball x r)) (u := fun z ↦ (w z)⁻¹)
      (inv_pos.2 (sub_pos.2 (hp.trans_le hpq))) (inv_anti₀ (sub_pos.2 hp) (sub_le_sub_right hpq 1))

/-- **The `A_p` classes are nested.** If `w ∈ A_p` and `p ≤ q`, then `w ∈ A_q`. -/
theorem IsMuckenhouptAp.mono_exponent {q : ℝ} (hw : μ.IsMuckenhouptAp p w) (hpq : p ≤ q) :
    μ.IsMuckenhouptAp q w :=
  ⟨hw.one_lt.trans_le hpq, hw.aemeasurable, hw.ae_pos, hw.ae_lt_top, hw.measure_ball_lt_top,
    (muckenhouptApConst_le_of_exponent_le hw.one_lt hpq w).trans_lt hw.const_lt_top⟩

/-- **Duality of the `A_p` constant.** If `p` and `q` are Hölder conjugate, then
`[w ^ (1 - q)]_{A_q} = [w]_{A_p} ^ (q - 1)` for every `w : X → ℝ≥0∞`, measurable or not. Here
`1 - q = -(p - 1)⁻¹`, so `w ^ (1 - q)` is the dual weight in the definition of `[w]_{A_p}`. -/
theorem muckenhouptApConst_rpow_one_sub {q : ℝ} (hpq : p.HolderConjugate q) (w : X → ℝ≥0∞) :
    μ.muckenhouptApConst q (fun x ↦ w x ^ (1 - q)) = μ.muckenhouptApConst p w ^ (q - 1) := by
  have hq := hpq.symm.sub_one_pos
  have hmul : (p - 1) * (q - 1) = 1 := by linear_combination hpq.mul_eq_add
  have hdual (z : X) : (w z ^ (1 - q)) ^ (-(q - 1)⁻¹) = w z := by
    rw [← ENNReal.rpow_mul, ← neg_sub q 1, neg_mul_neg, mul_inv_cancel₀ hq.ne', ENNReal.rpow_one]
  simp only [muckenhouptApConst_def, ENNReal.iSup_rpow_of_pos hq, hdual]
  refine iSup_congr fun x ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, hmul, ENNReal.rpow_one,
    inv_eq_of_mul_eq_one_right hmul, neg_sub, mul_comm]

/-- **Duality of the `A_p` classes.** If `p` and `q` are Hölder conjugate, then the dual weight
`w ^ (1 - q)` belongs to `A_q` if and only if `w` belongs to `A_p`. -/
theorem isMuckenhouptAp_rpow_one_sub_iff {q : ℝ} (hpq : p.HolderConjugate q) :
    μ.IsMuckenhouptAp q (fun x ↦ w x ^ (1 - q)) ↔ μ.IsMuckenhouptAp p w := by
  suffices h : ∀ {a b : ℝ} {u : X → ℝ≥0∞}, a.HolderConjugate b → μ.IsMuckenhouptAp a u →
      μ.IsMuckenhouptAp b (fun x ↦ u x ^ (1 - b)) by
    have hmul : (1 - q) * (1 - p) = 1 := by linear_combination hpq.mul_eq_add
    refine ⟨fun hσ ↦ ?_, h hpq⟩
    simpa only [← ENNReal.rpow_mul, hmul, ENNReal.rpow_one] using h hpq.symm hσ
  intro a b u hab hu
  refine ⟨hab.symm.lt, hu.aemeasurable.pow_const _, ?_, ?_, hu.measure_ball_lt_top, ?_⟩
  · filter_upwards [hu.ae_pos, hu.ae_lt_top] with x h0 ht using ENNReal.rpow_pos h0 ht.ne
  · filter_upwards [hu.ae_pos, hu.ae_lt_top] with x h0 ht
    exact (ENNReal.rpow_ne_top_of_ne_zero h0.ne' ht.ne).lt_top
  · rw [muckenhouptApConst_rpow_one_sub hab]
    exact ENNReal.rpow_lt_top_of_nonneg hab.symm.sub_one_pos.le hu.const_lt_top.ne

/-- Every `A_p` weight has finite integral on every open ball. -/
theorem IsMuckenhouptAp.setLIntegral_ball_lt_top (hw : μ.IsMuckenhouptAp p w) (x : X) (r : ℝ) :
    ∫⁻ z in ball x r, w z ∂μ < ∞ := by
  rcases eq_or_ne (μ (ball x r)) 0 with h0 | h0
  · simp [restrict_eq_zero.2 h0]
  have hfin := hw.measure_ball_lt_top x r
  have hp' : 0 < p - 1 := sub_pos.2 hw.one_lt
  have hσ : 0 < (⨍⁻ z in ball x r, w z ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) :=
    ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 <| setLAverage_ne_zero_of_ae_pos h0 hfin.ne
      (hw.aemeasurable.pow_const _).restrict
      (ae_restrict_of_ae <| (hw.ae_pos.and hw.ae_lt_top).mono fun _ ⟨h1, h2⟩ ↦
        ENNReal.rpow_pos h1 h2.ne)) hp'.le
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
        rw [withDensity_apply_of_ne_top w hfin, measure_mul_setLAverage _ hfin]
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

/-- **Trichotomy for the `A₁` inequality.** Let `μ` be finite on every open ball, and let `w` be
a.e. measurable with `M_u w ≤ C * w` a.e. for a finite constant `C`. Then `w = 0` a.e., or `w = ∞`
a.e., or `w` is an `A₁` weight. -/
theorem ae_eq_zero_or_ae_eq_top_or_isMuckenhouptA1 {C : ℝ≥0∞}
    (hμ : ∀ (x : X) (r : ℝ), μ (ball x r) < ∞) (hC : C ≠ ∞) (hw : AEMeasurable w μ)
    (h : ∀ᵐ x ∂μ, uncenteredMaximalFunction μ w x ≤ C * w x) :
    (∀ᵐ x ∂μ, w x = 0) ∨ (∀ᵐ x ∂μ, w x = ∞) ∨ μ.IsMuckenhouptA1 w := by
  by_cases h0 : ∫⁻ x, w x ∂μ = 0
  · exact .inl ((lintegral_eq_zero_iff' hw).1 h0)
  by_cases htop : ∀ᵐ x ∂μ, w x < ∞
  · refine .inr (.inr ⟨hw, h.mono fun x hx ↦ pos_iff_ne_zero.2 fun hwx ↦ h0 ?_, htop, hμ,
      (muckenhouptA1Const_le_of_ae_le h).trans_lt hC.lt_top⟩)
    rw [hwx, mul_zero, nonpos_iff_eq_zero] at hx
    simpa only [eNorm_eq_self] using
      lintegral_enorm_eq_zero_of_uncenteredMaximalFunction_eq_zero (fun r ↦ (hμ x r).ne) hx
  · refine .inr (.inl (h.mono fun x hx ↦ by_contra fun hwx ↦ htop ?_))
    simpa only [eNorm_eq_self] using
      ae_enorm_lt_top_of_uncenteredMaximalFunction_ne_top (f := w)
        (by simpa only [eNorm_eq_self] using hw) (fun r ↦ (hμ x r).ne)
        (ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hwx) hx)

/-- The defining pointwise a.e. inequality of an `A₁` weight: `M_u w x ≤ [w]_{A₁} * w x` a.e. -/
theorem IsMuckenhouptA1.ae_uncenteredMaximalFunction_le (hw : μ.IsMuckenhouptA1 w) :
    ∀ᵐ x ∂μ, uncenteredMaximalFunction μ w x ≤ μ.muckenhouptA1Const w * w x :=
  (muckenhouptA1Const_le_iff hw.ae_pos hw.ae_lt_top).1 le_rfl

/-- The classical ball form of the `A₁` condition: if `w ∈ A₁`, then on every open ball `B` the
average of `w` satisfies `⨍⁻_B w dμ ≤ [w]_{A₁} * w z` for a.e. `z ∈ B`. -/
theorem IsMuckenhouptA1.ae_restrict_setLAverage_le (hw : μ.IsMuckenhouptA1 w) (x : X) (r : ℝ) :
    ∀ᵐ z ∂μ.restrict (ball x r), ⨍⁻ y in ball x r, w y ∂μ ≤ μ.muckenhouptA1Const w * w z :=
  (ae_restrict_iff₀ (nullMeasurableSet_le aemeasurable_const
    (hw.aemeasurable.restrict.const_mul _))).2 <|
      hw.ae_uncenteredMaximalFunction_le.mono fun _ hz hzb ↦
        (setLAverage_le_uncenteredMaximalFunction μ w hzb).trans hz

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
  have hfin := (hw.measure_ball_lt_top x r).ne
  calc (μ.withDensity w) (ball x r) * ⨍⁻ z in ball x r, g z ∂μ
      = (⨍⁻ z in ball x r, w z ∂μ) * ∫⁻ z in ball x r, g z ∂μ := by
        rw [withDensity_apply_of_ne_top w hfin, ← measure_mul_setLAverage w hfin,
          mul_assoc, mul_left_comm, measure_mul_setLAverage g hfin]
    _ ≤ ∫⁻ z in ball x r, (⨍⁻ y in ball x r, w y ∂μ) * g z ∂μ := lintegral_const_mul_le _ _
    _ ≤ ∫⁻ z in ball x r, μ.muckenhouptA1Const w * (g z * w z) ∂μ := by
        refine lintegral_mono_ae ((hw.ae_restrict_setLAverage_le x r).mono fun z hz ↦ ?_)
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

/-- Every `A_p` weight has nonzero average on every open ball of nonzero measure. -/
theorem IsMuckenhouptAp.setLAverage_ball_ne_zero (hw : μ.IsMuckenhouptAp p w)
    {x : X} {r : ℝ} (h0 : μ (ball x r) ≠ 0) : ⨍⁻ z in ball x r, w z ∂μ ≠ 0 :=
  setLAverage_ne_zero_of_ae_pos h0 (hw.measure_ball_lt_top x r).ne
    hw.aemeasurable.restrict (ae_restrict_of_ae hw.ae_pos)

/-- Every `A_p` weight has finite average on every open ball. -/
theorem IsMuckenhouptAp.setLAverage_ball_lt_top (hw : μ.IsMuckenhouptAp p w)
    (x : X) (r : ℝ) : ⨍⁻ z in ball x r, w z ∂μ < ∞ :=
  setLAverage_lt_top (hw.setLIntegral_ball_lt_top x r).ne

/-- Every `A₁` weight has nonzero average on every open ball of nonzero measure. -/
theorem IsMuckenhouptA1.setLAverage_ball_ne_zero (hw : μ.IsMuckenhouptA1 w)
    {x : X} {r : ℝ} (h0 : μ (ball x r) ≠ 0) : ⨍⁻ z in ball x r, w z ∂μ ≠ 0 :=
  setLAverage_ne_zero_of_ae_pos h0 (hw.measure_ball_lt_top x r).ne
    hw.aemeasurable.restrict (ae_restrict_of_ae hw.ae_pos)

/-- Every `A₁` weight has finite average on every open ball. -/
theorem IsMuckenhouptA1.setLAverage_ball_lt_top (hw : μ.IsMuckenhouptA1 w)
    (x : X) (r : ℝ) : ⨍⁻ z in ball x r, w z ∂μ < ∞ :=
  setLAverage_lt_top (hw.setLIntegral_ball_lt_top x r).ne

/-- **Measure ratio bound for `A_p`.** If `w ∈ A_p` and `E` is a subset of an open ball `B`, then
`(μ(E) / μ(B))^p ≤ [w]_{A_p} * (w(E) / w(B))`, where `w(E)` is the measure of `E` for
`μ.withDensity w`. No measurability of `E` is assumed. -/
theorem IsMuckenhouptAp.measure_div_rpow_le (hw : μ.IsMuckenhouptAp p w) {x : X} {r : ℝ}
    {E : Set X} (hE : E ⊆ ball x r) :
    (μ E / μ (ball x r)) ^ p ≤ μ.muckenhouptApConst p w *
      ((μ.withDensity w) E / (μ.withDensity w) (ball x r)) := by
  have hp : 0 < p := one_pos.trans hw.one_lt
  have hfin := (hw.measure_ball_lt_top x r).ne
  rcases eq_or_ne (μ (ball x r)) 0 with h0 | h0
  · simp [measure_mono_null hE h0, hp]
  have hwB := withDensity_apply_of_ne_top w hfin
  have hwB0 : (μ.withDensity w) (ball x r) ≠ 0 := by
    rw [hwB, ← measure_mul_setLAverage w hfin]
    exact mul_ne_zero h0 (hw.setLAverage_ball_ne_zero h0)
  have hwBtop : (μ.withDensity w) (ball x r) ≠ ∞ :=
    hwB.trans_ne (hw.setLIntegral_ball_lt_top x r).ne
  -- Test the ball-average bound on the indicator of a measurable `F ⊇ E` with `w(F) = w(E)`.
  obtain ⟨F, hEF, hF, hwF⟩ := exists_measurable_superset (μ.withDensity w) E
  have havg : μ E / μ (ball x r) ≤ ⨍⁻ z in ball x r, F.indicator 1 z ∂μ := by
    rw [setLAverage_eq, lintegral_indicator_one hF, restrict_apply hF]
    gcongr
    exact Set.subset_inter hEF hE
  have hint : ∫⁻ z in ball x r, F.indicator 1 z ^ p * w z ∂μ ≤ (μ.withDensity w) E := by
    calc ∫⁻ z in ball x r, F.indicator 1 z ^ p * w z ∂μ
        = ∫⁻ z in ball x r, F.indicator w z ∂μ := lintegral_congr fun z ↦ by
          by_cases hz : z ∈ F <;> simp [hz, hp]
      _ ≤ ∫⁻ z, F.indicator w z ∂μ := setLIntegral_le_lintegral _ _
      _ = (μ.withDensity w) E := by
          rw [lintegral_indicator hF, ← withDensity_apply w hF, hwF]
  rw [← mul_div_assoc, ENNReal.le_div_iff_mul_le (.inl hwB0) (.inl hwBtop), mul_comm]
  calc (μ.withDensity w) (ball x r) * (μ E / μ (ball x r)) ^ p
      ≤ (μ.withDensity w) (ball x r) * (⨍⁻ z in ball x r, F.indicator 1 z ∂μ) ^ p := by gcongr
    _ ≤ μ.muckenhouptApConst p w * ∫⁻ z in ball x r, F.indicator 1 z ^ p * w z ∂μ :=
        hw.measure_mul_rpow_setLAverage_le _ x r
    _ ≤ μ.muckenhouptApConst p w * (μ.withDensity w) E := by gcongr

/-- **An `A_p` weight satisfies an `A_∞` condition.** Let `w ∈ A_p` with `[w]_{A_p} ≤ K`, let `B` be
an open ball and let `E ⊆ B` have `μ(E) ≤ α μ(B)`. Then `w(E) ≤ (1 - (1 - α) ^ p / K) w(B)`, where
`w(E)` is the measure of `E` for `μ.withDensity w`. The set `E` need not be measurable. -/
theorem IsMuckenhouptAp.withDensity_le_of_measure_le (hw : μ.IsMuckenhouptAp p w) {K α : ℝ≥0∞}
    (hK : μ.muckenhouptApConst p w ≤ K) {x : X} {r : ℝ} {E : Set X} (hEB : E ⊆ ball x r)
    (hμE : μ E ≤ α * μ (ball x r)) :
    (μ.withDensity w) E ≤ (1 - (1 - α) ^ p / K) * (μ.withDensity w) (ball x r) := by
  have hp : 0 < p := one_pos.trans hw.one_lt
  have hμB := (hw.measure_ball_lt_top x r).ne
  rcases eq_or_ne (μ (ball x r)) 0 with h0 | h0
  · simp [withDensity_absolutelyContinuous μ w (measure_mono_null hEB h0)]
  have hνB : (μ.withDensity w) (ball x r) ≠ ∞ :=
    (withDensity_apply_of_ne_top w hμB).trans_ne (hw.setLIntegral_ball_lt_top x r).ne
  -- Outside a measurable hull `E'` of `E`, a proportion at least `1 - α` of the ball remains.
  set E' := toMeasurable μ E
  have hratio : 1 - α ≤ μ (ball x r \ E') / μ (ball x r) := by
    rw [ENNReal.le_div_iff_mul_le (.inl h0) (.inl hμB), ENNReal.sub_mul fun _ _ ↦ hμB, one_mul]
    exact (tsub_le_tsub_left ((measure_toMeasurable E).trans_le hμE) _).trans le_measure_sdiff
  have hq : (1 - α) ^ p / K * (μ.withDensity w) (ball x r) ≤
      (μ.withDensity w) (ball x r \ E') := by
    have hle : (1 - α) ^ p ≤ K *
        ((μ.withDensity w) (ball x r \ E') / (μ.withDensity w) (ball x r)) :=
      (ENNReal.rpow_le_rpow hratio hp.le).trans ((hw.measure_div_rpow_le Set.sdiff_subset).trans
        (by gcongr))
    rw [mul_comm]
    exact (mul_le_mul_right (ENNReal.div_le_of_le_mul' hle) _).trans ENNReal.mul_div_le
  rw [ENNReal.sub_mul fun _ _ ↦ hνB, one_mul]
  refine ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top hνB (hq.trans
    (measure_mono Set.sdiff_subset))) ((add_le_add (measure_mono (Set.subset_inter hEB
      (subset_toMeasurable μ E))) hq).trans_eq ?_)
  exact measure_inter_add_sdiff _ (measurableSet_toMeasurable μ E)

/-- **Lower bound for the `A_p` constant.** If `w ∈ A_p` with respect to a nonzero measure `μ`,
then `1 ≤ [w]_{A_p}`. -/
theorem IsMuckenhouptAp.one_le_muckenhouptApConst (hw : μ.IsMuckenhouptAp p w) (hμ : μ ≠ 0) :
    1 ≤ μ.muckenhouptApConst p w := by
  obtain ⟨x, -⟩ := nonempty_of_measure_ne_zero (measure_univ_ne_zero.2 hμ)
  obtain ⟨n, hn⟩ := exists_pos_ball x hμ
  have h := hw.measure_div_rpow_le (subset_refl (ball x n))
  rw [ENNReal.div_self hn.ne' (hw.measure_ball_lt_top x n).ne, ENNReal.one_rpow] at h
  exact h.trans (mul_le_of_le_one_right' ENNReal.div_self_le_one)

/-- Ball-average negative-power bound for an `A₁` weight `v` on an open ball:
for `s ≤ 0`, `⨍⁻_B (u * v ^ s) ≤ (⨍⁻_B u) * ((⨍⁻_B v) ^ s * [v]_{A₁} ^ (-s))`. -/
theorem IsMuckenhouptA1.setLAverage_mul_rpow_le_ball (hv : μ.IsMuckenhouptA1 v)
    {s : ℝ} (hs : s ≤ 0) (x : X) (r : ℝ) (u : X → ℝ≥0∞) :
    ⨍⁻ z in ball x r, u z * v z ^ s ∂μ ≤ (⨍⁻ z in ball x r, u z ∂μ) *
      ((⨍⁻ z in ball x r, v z ∂μ) ^ s * μ.muckenhouptA1Const v ^ (-s)) := by
  rcases eq_or_ne (μ (ball x r)) 0 with h0 | h0
  · simp [restrict_eq_zero.2 h0]
  set a := ⨍⁻ z in ball x r, v z ∂μ; set C := μ.muckenhouptA1Const v
  have hB : ∀ᵐ z ∂(μ.restrict (ball x r)), a ≤ C * v z := hv.ae_restrict_setLAverage_le x r
  have hC0 : C ≠ 0 := by
    have : (ae (μ.restrict (ball x r))).NeBot := ae_neBot.2 (by simp [h0])
    obtain ⟨z, hz⟩ := hB.exists; intro hCz; rw [hCz, zero_mul] at hz
    exact hv.setLAverage_ball_ne_zero h0 (nonpos_iff_eq_zero.1 hz)
  have hctop : a ^ s * C ^ (-s) ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_ne_zero (hv.setLAverage_ball_ne_zero h0)
        (hv.setLAverage_ball_lt_top x r).ne)
      (ENNReal.rpow_ne_top_of_nonneg (neg_nonneg.2 hs) hv.const_lt_top.ne)
  calc ⨍⁻ z in ball x r, u z * v z ^ s ∂μ
      ≤ ⨍⁻ z in ball x r, u z * (a ^ s * C ^ (-s)) ∂μ := by
        refine laverage_mono_ae (hB.mono fun z hz ↦ mul_le_mul_right ?_ (u z))
        simpa only [mul_comm (C ^ (-s))] using
          ENNReal.rpow_le_rpow_neg_mul_of_le_mul hC0 hv.const_lt_top.ne hz hs
    _ = (⨍⁻ z in ball x r, u z ∂μ) * (a ^ s * C ^ (-s)) := by
        simpa only [mul_comm (a ^ s * C ^ (-s))] using
          (TauCeti.laverage_const_mul (μ := μ.restrict (ball x r)) hctop u)

/-- **Reverse direction of Jones's factorization (quantitative constant bound).** If `1 < p` and
`w₀, w₁ ∈ A₁(μ)`, then `[w₀ * w₁ ^ (1 - p)]_{A_p} ≤ [w₀]_{A₁} * [w₁]_{A₁} ^ (p - 1)`. -/
theorem muckenhouptApConst_mul_rpow_one_sub_le (hp : 1 < p) {w₀ w₁ : X → ℝ≥0∞}
    (hw₀ : μ.IsMuckenhouptA1 w₀) (hw₁ : μ.IsMuckenhouptA1 w₁) :
    μ.muckenhouptApConst p (fun x ↦ w₀ x * w₁ x ^ (1 - p)) ≤
      μ.muckenhouptA1Const w₀ * μ.muckenhouptA1Const w₁ ^ (p - 1) := by
  refine muckenhouptApConst_le_iff.2 fun x r _ ↦ ?_
  rcases eq_or_ne (μ (ball x r)) 0 with h0 | h0
  · simp [restrict_eq_zero.2 h0]
  have hp' : 0 < p - 1 := sub_pos.2 hp
  have h1 := hw₁.setLAverage_mul_rpow_le_ball (sub_nonpos.2 hp.le) x r w₀; rw [neg_sub] at h1
  have h2 := hw₀.setLAverage_mul_rpow_le_ball (neg_nonpos.2 (inv_nonneg.2 hp'.le)) x r w₁
  rw [neg_neg] at h2
  have hexp : (1 - p) * -(p - 1)⁻¹ = 1 := by field_simp; ring
  have hdual : (fun z ↦ (w₀ z * w₁ z ^ (1 - p)) ^ (-(p - 1)⁻¹)) =ᵐ[μ.restrict (ball x r)]
      fun z ↦ w₁ z * w₀ z ^ (-(p - 1)⁻¹) := by
    filter_upwards [ae_restrict_of_ae hw₀.ae_pos,
      ae_restrict_of_ae (hw₁.ae_pos.and hw₁.ae_lt_top)] with z h0p ⟨h1p, h1t⟩
    rw [ENNReal.mul_rpow_of_ne_zero h0p.ne' (ENNReal.rpow_pos h1p h1t.ne).ne', ← ENNReal.rpow_mul,
      hexp, ENNReal.rpow_one]; exact mul_comm _ _
  rw [laverage_congr hdual]
  set a₀ := ⨍⁻ z in ball x r, w₀ z ∂μ; set a₁ := ⨍⁻ z in ball x r, w₁ z ∂μ
  have ha₁t := (hw₁.setLAverage_ball_lt_top x r).ne
  have ha₁ : a₁ ^ (1 - p) * a₁ ^ (p - 1) = 1 := by
    rw [← neg_sub p 1, ENNReal.rpow_neg, ENNReal.inv_mul_cancel
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 (hw₁.setLAverage_ball_ne_zero h0)) ha₁t).ne'
      (ENNReal.rpow_ne_top_of_nonneg hp'.le ha₁t)]
  refine (mul_le_mul' h1 (ENNReal.rpow_le_rpow h2 hp'.le)).trans_eq ?_
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hp'.le, ENNReal.rpow_neg, ENNReal.inv_rpow,
    ENNReal.rpow_inv_rpow hp'.ne']
  calc _ = (a₀ * a₀⁻¹) * (a₁ ^ (1 - p) * a₁ ^ (p - 1)) *
            (μ.muckenhouptA1Const w₀ * μ.muckenhouptA1Const w₁ ^ (p - 1)) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel (hw₀.setLAverage_ball_ne_zero h0)
        (hw₀.setLAverage_ball_lt_top x r).ne, ha₁, one_mul, one_mul]

/-- **Reverse direction of Jones's factorization.** If `1 < p` and `w₀, w₁ ∈ A₁(μ)`, then
`w₀ * w₁ ^ (1 - p) ∈ A_p(μ)`. -/
theorem IsMuckenhouptA1.isMuckenhouptAp_mul_rpow_one_sub (hp : 1 < p) {w₀ w₁ : X → ℝ≥0∞}
    (hw₀ : μ.IsMuckenhouptA1 w₀) (hw₁ : μ.IsMuckenhouptA1 w₁) :
    μ.IsMuckenhouptAp p (fun x ↦ w₀ x * w₁ x ^ (1 - p)) := by
  refine ⟨hp, hw₀.aemeasurable.mul (hw₁.aemeasurable.pow_const _), ?_, ?_,
    hw₀.measure_ball_lt_top, lt_of_le_of_lt (muckenhouptApConst_mul_rpow_one_sub_le hp hw₀ hw₁)
      (ENNReal.mul_lt_top hw₀.const_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (sub_pos.2 hp).le hw₁.const_lt_top.ne))⟩
  · filter_upwards [hw₀.ae_pos, hw₁.ae_pos, hw₁.ae_lt_top] with x h0 h1 h1t
    exact ENNReal.mul_pos h0.ne' (ENNReal.rpow_pos h1 h1t.ne).ne'
  · filter_upwards [hw₀.ae_lt_top, hw₁.ae_pos, hw₁.ae_lt_top] with x h0t h1 h1t
    exact ENNReal.mul_lt_top h0t
      (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_ne_zero h1.ne' h1t.ne))

/-- Every `A₁` weight satisfies `[w]_{A_p} ≤ [w]_{A₁}` for every `1 < p`. -/
theorem muckenhouptApConst_le_muckenhouptA1Const (hp : 1 < p) (hw : μ.IsMuckenhouptA1 w) :
    μ.muckenhouptApConst p w ≤ μ.muckenhouptA1Const w := by
  have h := muckenhouptApConst_mul_rpow_one_sub_le hp hw
    (isMuckenhouptA1_const zero_lt_one ENNReal.one_lt_top hw.measure_ball_lt_top)
  simp only [ENNReal.one_rpow, mul_one] at h
  have hC1 : μ.muckenhouptA1Const (fun _ ↦ 1) ≤ 1 := muckenhouptA1Const_le_of_ae_le
    (.of_forall fun x ↦ by simpa using uncenteredMaximalFunction_const_le μ (1 : ℝ≥0∞) x)
  exact h.trans (by simpa using mul_le_mul_right (ENNReal.rpow_le_rpow hC1 (sub_pos.2 hp).le) _)

/-- Every `A₁` weight belongs to `A_p` for every `1 < p`. -/
theorem IsMuckenhouptA1.isMuckenhouptAp (hp : 1 < p) (hw : μ.IsMuckenhouptA1 w) :
    μ.IsMuckenhouptAp p w :=
  ⟨hp, hw.aemeasurable, hw.ae_pos, hw.ae_lt_top, hw.measure_ball_lt_top,
    (muckenhouptApConst_le_muckenhouptA1Const hp hw).trans_lt hw.const_lt_top⟩

end MeasureTheory.Measure
