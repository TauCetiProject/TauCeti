/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio

/-!
# Log-likelihood ratios of measures with real densities

Two measures `P = R.withDensity (ofReal ∘ p)` and `Q = R.withDensity (ofReal ∘ q)` with real
densities against a common reference measure `R` have log-likelihood ratio `log p - log q`,
`P`-almost everywhere, as soon as `P ≪ Q` and `Q` is σ-finite. Writing `P` as a density against
`Q` itself, the proof needs no σ-finiteness instance on `R`.

## Main statements

* `TauCeti.ae_pos_withDensity_ofReal`: a real density is positive almost everywhere for the
  measure it defines.
* `TauCeti.llr_withDensity_ofReal_ae_eq`: `llr P Q =ᵐ[P] log p - log q`.
* `TauCeti.llr_ae_eq_neg_log_rnDeriv`: `llr μ ν =ᵐ[μ] -log (dν/dμ)` when `μ ≪ ν`.
* `TauCeti.llr_inv_smul_ae_eq`: for finite measures `μ ≪ ν`, the log-likelihood ratio of `μ`
  against the normalized measure `(ν univ)⁻¹ • ν` is `log ν(univ) - llr ν μ`, `μ`-almost
  everywhere.

## References

The statement is adapted from `llr_ae_eq_log_sub_log` in the lean-CKSD project
(<https://github.com/bjbraams/lean-CKSD>, `CKSD/Bayes/Evidence/Bounds.lean`), which assumes a
σ-finite reference measure and positive densities.
-/

public section

open MeasureTheory Measure
open scoped ENNReal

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

end TauCeti
