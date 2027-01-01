/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.MeasureTheory.Measure.Smul

/-!
# Log-likelihood ratios of measures with real densities and of comparable measures

Two measures `P = R.withDensity (ofReal ∘ p)` and `Q = R.withDensity (ofReal ∘ q)` with real
densities against a common reference measure `R` have log-likelihood ratio `log p - log q`,
`P`-almost everywhere, as soon as `P ≪ Q` and `Q` is σ-finite. Writing `P` as a density against
`Q` itself, the proof needs no σ-finiteness instance on `R`.

An upper bound `μ ≤ c • ν` bounds the log-likelihood ratio `llr μ ν` above by `log c`, and two
bounds `exp a • ν ≤ μ ≤ exp b • ν` put it in `[a, b]`.

The log-likelihood ratio is also compared with the extended logarithms `ENNReal.log` of the density
`dμ/dν` and of the reverse density `dν/dμ`.

## Main statements

* `TauCeti.ae_pos_withDensity_ofReal`: a real density is positive almost everywhere for the
  measure it defines.
* `TauCeti.llr_withDensity_ofReal_ae_eq`: `llr P Q =ᵐ[P] log p - log q`.
* `TauCeti.llr_ae_eq_neg_log_rnDeriv`: `llr μ ν =ᵐ[μ] -log (dν/dμ)` when `μ ≪ ν`.
* `TauCeti.llr_inv_smul_ae_eq`: for finite measures `μ ≪ ν`, the log-likelihood ratio of `μ`
  against the normalized measure `(ν univ)⁻¹ • ν` is `log ν(univ) - llr ν μ`, `μ`-almost
  everywhere.
* `TauCeti.ae_llr_le_log_of_le_smul`: if `μ ≤ c • ν`, then `llr μ ν ≤ log c`, `μ`-almost everywhere.
* `TauCeti.ae_llr_mem_Icc_of_smul_le_of_le_smul`: if `exp a • ν ≤ μ ≤ exp b • ν`, then `llr μ ν`
  takes values in `[a, b]`, `ν`-almost everywhere.
* `MeasureTheory.exists_eq_withDensity_exp_of_smul_le_of_le_smul`: a measure `μ` with
  `exp a • ν ≤ μ ≤ exp b • ν` has density `exp g` against `ν`, with `g` taking values in `[a, b]`.
* `MeasureTheory.log_rnDeriv_ae_eq_llr`, `MeasureTheory.neg_log_rnDeriv_ae_eq_llr`: for σ-finite
  measures `μ ≪ ν`, the extended logarithms `log (dμ/dν)` and `-log (dν/dμ)` are `llr μ ν`,
  `μ`-almost everywhere.
* `MeasureTheory.lintegral_toENNReal_log_rnDeriv_le`: the positive part of `log (dν/dμ)` has lower
  integral at most `ν univ` against `μ`.

## References

The statement of `TauCeti.llr_withDensity_ofReal_ae_eq` is adapted from `llr_ae_eq_log_sub_log` in
the lean-CKSD project (<https://github.com/bjbraams/lean-CKSD>, `CKSD/Bayes/Evidence/Bounds.lean`),
which assumes a σ-finite reference measure and positive densities.
-/

public section

open MeasureTheory Measure
open scoped ENNReal NNReal

namespace TauCeti

variable {α : Type*} [MeasurableSpace α]

/-- A real density `p` is positive almost everywhere for the measure
`R.withDensity (ofReal ∘ p)` it defines. -/
theorem ae_pos_withDensity_ofReal {R : Measure α} {p : α → ℝ} (hp : AEMeasurable p R) :
    ∀ᵐ x ∂R.withDensity fun x ↦ ENNReal.ofReal (p x), 0 < p x :=
  (ae_withDensity_iff' hp.ennreal_ofReal).2 <|
    .of_forall fun _ hx ↦ ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hx)

/-- The log-likelihood ratio of the measures `P = R.withDensity (ofReal ∘ p)` and
`Q = R.withDensity (ofReal ∘ q)` with almost everywhere measurable real densities `p`, `q`
against a common reference measure `R` is `log p - log q`, `P`-almost everywhere, when `P ≪ Q`
and `Q` is σ-finite. No separate σ-finiteness instance on `R` is assumed (`Q` is σ-finite for
instance when `q` is integrable), and `p`, `q` may vanish together on a set of positive
`R`-measure. -/
theorem llr_withDensity_ofReal_ae_eq {R : Measure α} {p q : α → ℝ}
    [SigmaFinite (R.withDensity fun x ↦ ENNReal.ofReal (q x))] (hp : AEMeasurable p R)
    (hq : AEMeasurable q R)
    (hPQ : (R.withDensity fun x ↦ ENNReal.ofReal (p x)) ≪
      R.withDensity fun x ↦ ENNReal.ofReal (q x)) :
    llr (R.withDensity fun x ↦ ENNReal.ofReal (p x))
        (R.withDensity fun x ↦ ENNReal.ofReal (q x)) =ᵐ[R.withDensity fun x ↦ ENNReal.ofReal (p x)]
      fun x ↦ Real.log (p x) - Real.log (q x) := by
  set P := R.withDensity fun x ↦ ENNReal.ofReal (p x)
  set Q := R.withDensity fun x ↦ ENNReal.ofReal (q x)
  -- Both densities are positive `P`-almost everywhere.
  have hpP : ∀ᵐ x ∂P, 0 < p x := ae_pos_withDensity_ofReal hp
  have hqP : ∀ᵐ x ∂P, 0 < q x := hPQ.ae_le (ae_pos_withDensity_ofReal hq)
  -- Hence `P` has density `ofReal (p / q)` against `Q`.
  have hr : AEMeasurable (fun x ↦ ENNReal.ofReal (p x / q x)) R := (hp.div hq).ennreal_ofReal
  have hP : P = Q.withDensity fun x ↦ ENNReal.ofReal (p x / q x) := by
    rw [← withDensity_mul₀ hq.ennreal_ofReal hr]
    refine withDensity_congr_ae ?_
    filter_upwards [(ae_withDensity_iff' hp.ennreal_ofReal).1 hqP] with x hx
    rw [Pi.mul_apply]
    rcases le_or_gt (q x) 0 with hqx | hqx
    · have hpx : p x ≤ 0 := not_lt.1 fun hpx ↦ (hx (by simpa using hpx)).not_ge hqx
      rw [ENNReal.ofReal_of_nonpos hpx, ENNReal.ofReal_of_nonpos hqx, zero_mul]
    · rw [← ENNReal.ofReal_mul hqx.le, mul_div_cancel₀ _ hqx.ne']
  have hd := rnDeriv_withDensity₀ Q (hr.mono_ac (withDensity_absolutelyContinuous _ _))
  rw [← hP] at hd
  filter_upwards [hPQ.ae_le hd, hpP, hqP] with x hx hpx hqx
  rw [llr, hx, ENNReal.toReal_ofReal (div_pos hpx hqx).le, Real.log_div hpx.ne' hqx.ne']

/-- When `μ ≪ ν`, the log-likelihood ratio `llr μ ν` is `μ`-almost everywhere the negative
logarithm of the reverse density `dν/dμ`. This is Mathlib's `neg_llr` with `llr ν μ` written
out as a logarithm. -/
theorem llr_ae_eq_neg_log_rnDeriv {μ ν : Measure α} [SigmaFinite μ] [SigmaFinite ν]
    (hμν : μ ≪ ν) : llr μ ν =ᵐ[μ] fun x ↦ -Real.log (ν.rnDeriv μ x).toReal := by
  filter_upwards [neg_llr hμν] with x hx
  simp only [llr_def ν μ, Pi.neg_apply] at hx
  rw [← hx, neg_neg]

/-- For finite measures `μ ≪ ν`, the log-likelihood ratio of `μ` against the scaled measure
`(ν univ)⁻¹ • ν` is `log ν(univ) - llr ν μ`, `μ`-almost everywhere. When `μ ≠ 0`, the mass
`ν univ` is positive and `(ν univ)⁻¹ • ν` is the probability measure proportional to `ν`. -/
theorem llr_inv_smul_ae_eq {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) :
    llr μ ((ν Set.univ)⁻¹ • ν) =ᵐ[μ] fun x ↦ Real.log (ν.real Set.univ) - llr ν μ x := by
  rcases eq_zero_or_neZero μ with rfl | _
  · simp [Filter.EventuallyEq]
  have hν : ν Set.univ ≠ 0 := (hμν.pos_mono (measure_univ_pos.2 (NeZero.ne μ))).ne'
  filter_upwards [llr_smul_right hμν _ (ENNReal.inv_ne_zero.2 (measure_ne_top ν _))
    (ENNReal.inv_ne_top.2 hν), neg_llr hμν] with x hx hneg
  calc llr μ ((ν Set.univ)⁻¹ • ν) x = llr μ ν x - Real.log ((ν Set.univ)⁻¹).toReal := hx
    _ = Real.log (ν.real Set.univ) - llr ν μ x := by
      rw [← hneg, Pi.neg_apply, ENNReal.toReal_inv, Real.log_inv, measureReal_def]
      ring

/-- If `μ ≤ c • ν`, then `dμ/dν ≤ c`, so the log-likelihood ratio `llr μ ν` is at most `log c`
almost everywhere for `μ`. For `c = 0` the measure `μ` is zero and the claim is vacuous. -/
theorem ae_llr_le_log_of_le_smul {μ ν : Measure α} [SigmaFinite ν] {c : ℝ≥0}
    (h : μ ≤ c • ν) : ∀ᵐ x ∂μ, llr μ ν x ≤ Real.log c := by
  have : SigmaFinite μ := Measure.sigmaFinite_of_le (c • ν) h
  have hac : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul (c := c) h
  have hrn : ∀ᵐ x ∂μ, μ.rnDeriv ν x ≤ c := hac.ae_le <|
    Measure.rnDeriv_le_of_le_smul (c := (c : ℝ≥0∞)) (by rwa [ENNReal.smul_def] at h)
  filter_upwards [hrn, Measure.rnDeriv_pos hac] with x hx hpos
  rw [llr_def]
  exact Real.log_le_log (ENNReal.toReal_pos hpos.ne' (hx.trans_lt ENNReal.coe_lt_top).ne)
    (by simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hx)

/-- If `exp a • ν ≤ μ ≤ exp b • ν` for a σ-finite measure `ν`, then the log-likelihood ratio of `μ`
and `ν` takes values in `[a, b]` almost everywhere. -/
theorem ae_llr_mem_Icc_of_smul_le_of_le_smul {μ ν : Measure α} [SigmaFinite ν] {a b : ℝ}
    (ha : ENNReal.ofReal (Real.exp a) • ν ≤ μ) (hb : μ ≤ ENNReal.ofReal (Real.exp b) • ν) :
    ∀ᵐ x ∂ν, llr μ ν x ∈ Set.Icc a b := by
  have hνμ : ν ≪ μ :=
    Measure.absolutelyContinuous_of_smul_le (ENNReal.ofReal_pos.2 (Real.exp_pos a)).ne' ha
  rw [Measure.smul_le_iff_le_inv_smul (ENNReal.ofReal_pos.2 (Real.exp_pos a)).ne'
    ENNReal.ofReal_ne_top, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos a), ← Real.exp_neg,
    ENNReal.ofReal, Measure.coe_nnreal_smul] at ha
  rw [ENNReal.ofReal, Measure.coe_nnreal_smul] at hb
  have : SigmaFinite μ := Measure.sigmaFinite_of_le _ hb
  filter_upwards [hνμ.ae_le (ae_llr_le_log_of_le_smul hb), ae_llr_le_log_of_le_smul ha,
    neg_llr hνμ] with x h₁ h₂ h₃
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le, Real.log_exp] at h₁ h₂
  rw [Pi.neg_apply] at h₃
  exact ⟨by linarith, h₁⟩

end TauCeti

namespace MeasureTheory

/-- **Comparable measures have a bounded log-density.** If `exp a • ν ≤ μ ≤ exp b • ν` for a
σ-finite measure `ν` and `a ≤ b`, then `μ` has density `exp g` against `ν`, for a measurable
function `g` with values in `[a, b]`. -/
theorem exists_eq_withDensity_exp_of_smul_le_of_le_smul {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [SigmaFinite ν] {a b : ℝ} (hab : a ≤ b)
    (ha : ENNReal.ofReal (Real.exp a) • ν ≤ μ) (hb : μ ≤ ENNReal.ofReal (Real.exp b) • ν) :
    ∃ g : α → ℝ, Measurable g ∧ (∀ x, g x ∈ Set.Icc a b) ∧
      μ = ν.withDensity fun x ↦ ENNReal.ofReal (Real.exp (g x)) := by
  have hνμ : ν ≪ μ :=
    Measure.absolutelyContinuous_of_smul_le (ENNReal.ofReal_pos.2 (Real.exp_pos a)).ne' ha
  have hμν : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul hb
  have : SigmaFinite μ := Measure.sigmaFinite_of_le ((Real.exp b).toNNReal • ν) <| by
    rwa [ENNReal.ofReal, Measure.coe_nnreal_smul] at hb
  refine ⟨fun x ↦ Set.projIcc a b hab (llr μ ν x),
    (continuous_subtypeVal.comp continuous_projIcc).measurable.comp (measurable_llr μ ν),
    fun x ↦ (Set.projIcc a b hab _).property, ?_⟩
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ ν hμν]
  refine withDensity_congr_ae ?_
  filter_upwards [TauCeti.ae_llr_mem_Icc_of_smul_le_of_le_smul ha hb, exp_llr_of_ac' μ ν hνμ,
    Measure.rnDeriv_ne_top μ ν] with x h₁ h₂ h₃
  rw [Set.projIcc_of_mem hab h₁, h₂, ENNReal.ofReal_toReal h₃]

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}

/-- If `μ ≪ ν`, where `μ` is σ-finite and has a Lebesgue decomposition with respect to `ν`, the
extended logarithm of the density `dμ/dν` is `μ`-almost everywhere the log-likelihood ratio. -/
theorem log_rnDeriv_ae_eq_llr [SigmaFinite μ] [μ.HaveLebesgueDecomposition ν] (hμν : μ ≪ ν) :
    (fun x ↦ ENNReal.log (μ.rnDeriv ν x)) =ᵐ[μ] fun x ↦ (llr μ ν x : EReal) := by
  filter_upwards [Measure.rnDeriv_pos hμν, hμν.ae_le (Measure.rnDeriv_ne_top μ ν)] with x hx hx'
  rw [ENNReal.log_pos_real hx.ne' hx', llr_def]

/-- If `μ ≪ ν` with `μ` and `ν` σ-finite, minus the extended logarithm of the reverse density
`dν/dμ` is `μ`-almost everywhere the log-likelihood ratio. -/
theorem neg_log_rnDeriv_ae_eq_llr [SigmaFinite μ] [SigmaFinite ν] (hμν : μ ≪ ν) :
    (fun x ↦ -ENNReal.log (ν.rnDeriv μ x)) =ᵐ[μ] fun x ↦ (llr μ ν x : EReal) := by
  filter_upwards [Measure.inv_rnDeriv' hμν, log_rnDeriv_ae_eq_llr hμν] with x hx hx'
  rw [← hx', ← hx, Pi.inv_apply, ENNReal.log_inv]

/-- The positive part of `log (dν/dμ)` has lower integral at most `ν univ` against `μ`, for
arbitrary measures `μ` and `ν`. -/
theorem lintegral_toENNReal_log_rnDeriv_le (μ ν : Measure α) :
    ∫⁻ x, (ENNReal.log (ν.rnDeriv μ x)).toENNReal ∂μ ≤ ν Set.univ :=
  (lintegral_mono fun _ ↦ ENNReal.toENNReal_log_le _).trans Measure.lintegral_rnDeriv_le

end MeasureTheory
