/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import TauCeti.MeasureTheory.Integral.EReal.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.MeasureTheory.Measure.LogLikelihoodRatio

/-!
# The extended integral of a log-likelihood ratio

Let `μ` be a σ-finite measure, absolutely continuous with respect to a finite measure `ν`. The
logarithm of the density `dμ/dν` need not be integrable for `μ`, but its negative part has finite
lower integral. Its extended integral `MeasureTheory.erealIntegral` is therefore not `⊥`, and it is
`⊤` exactly when the logarithm is not integrable. This is why the relative entropy can be written as
an extended integral without any integrability assumption.

Two forms of the log-likelihood ratio are used.

* Mathlib's `MeasureTheory.llr μ ν` is the real logarithm of `dμ/dν`. It is meaningful for `μ ≪ ν`:
  otherwise the density `dμ/dν`, which is only determined `ν`-almost everywhere, is not determined
  `μ`-almost everywhere.
* `-log (dν/dμ)`, with the extended logarithm `ENNReal.log`, agrees with it `μ`-almost everywhere if
  `μ ≪ ν` and both measures are σ-finite (`MeasureTheory.neg_log_rnDeriv_ae_eq_llr`). It is `⊤`
  where `dν/dμ = 0`. For an arbitrary measure `μ` and a finite measure `ν`, its integral is not `⊥`,
  and it is `⊤` if `μ` is not absolutely continuous with respect to `ν`.

## Main statements

* `MeasureTheory.erealIntegral_neg_log_rnDeriv_ne_bot`: the integral of `-log (dν/dμ)` against `μ`
  is not `⊥`, for every measure `μ` and every finite measure `ν`.
* `MeasureTheory.erealIntegral_neg_log_rnDeriv_eq_top`: it is `⊤` if moreover `μ` is not absolutely
  continuous with respect to `ν`.
* `MeasureTheory.erealIntegral_llr_ne_bot`, `MeasureTheory.erealIntegral_llr_eq_top_iff`: for
  a σ-finite measure `μ ≪ ν` with `ν` finite, the integral of `llr μ ν` against `μ` is not `⊥`, and
  it is `⊤` exactly when `llr μ ν` is not integrable.

## Provenance

`MeasureTheory.erealIntegral_llr_ne_bot` is adapted from Statlib
(https://github.com/stat-lib/statlib), commit `8c95743db43600d829d675bf3f8675be65e1ef10`,
Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`Statlib/ForMathlib/MeasureTheory/Measure/LogLikelihoodRatio.lean` by Rémy Degenne, declaration
`eintegral_llr_ne_bot`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}

/-- The integral of `-log (dν/dμ)` against `μ` is not `⊥` if `ν` is finite: the negative part of
this function is at most `dν/dμ`. No absolute continuity is assumed. -/
theorem erealIntegral_neg_log_rnDeriv_ne_bot (μ ν : Measure α) [IsFiniteMeasure ν] :
    erealIntegral μ (fun x ↦ -ENNReal.log (ν.rnDeriv μ x)) ≠ ⊥ := by
  simpa only [ne_eq, erealIntegral_eq_bot_iff, neg_neg] using
    ne_top_of_le_ne_top (measure_ne_top ν _) (lintegral_toENNReal_log_rnDeriv_le μ ν)

/-- If a measure `μ` is not absolutely continuous with respect to the finite measure `ν`, then the
integral of `-log (dν/dμ)` against `μ` is `⊤`: this function is `⊤` on a set of positive measure. No
finiteness of `μ` is assumed. -/
theorem erealIntegral_neg_log_rnDeriv_eq_top [IsFiniteMeasure ν] (hμν : ¬ μ ≪ ν) :
    erealIntegral μ (fun x ↦ -ENNReal.log (ν.rnDeriv μ x)) = ⊤ := by
  refine erealIntegral_eq_top_iff.2 ⟨?_, erealIntegral_eq_bot_iff.not.1
    (erealIntegral_neg_log_rnDeriv_ne_bot μ ν)⟩
  refine lintegral_eq_top_of_measure_eq_top_ne_zero
    (Measure.measurable_rnDeriv ν μ).ennreal_log.neg.ereal_toENNReal.aemeasurable fun h ↦ hμν ?_
  refine Measure.absolutelyContinuous_of_ae_rnDeriv_pos ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with x hx
  simpa [pos_iff_ne_zero] using hx

/-- If `μ ≪ ν` with `μ` σ-finite and `ν` finite, the integral of the log-likelihood ratio against
`μ` is not `⊥`. -/
theorem erealIntegral_llr_ne_bot [SigmaFinite μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν) :
    erealIntegral μ (fun x ↦ (llr μ ν x : EReal)) ≠ ⊥ :=
  erealIntegral_congr_ae (neg_log_rnDeriv_ae_eq_llr hμν) ▸ erealIntegral_neg_log_rnDeriv_ne_bot μ ν

/-- If `μ ≪ ν` with `μ` σ-finite and `ν` finite, the integral of the log-likelihood ratio against
`μ` is `⊤` exactly when the log-likelihood ratio is not integrable. -/
theorem erealIntegral_llr_eq_top_iff [SigmaFinite μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν) :
    erealIntegral μ (fun x ↦ (llr μ ν x : EReal)) = ⊤ ↔ ¬ Integrable (llr μ ν) μ := by
  refine ⟨fun h hint ↦ ?_, fun h ↦ by_contra fun htop ↦ h ?_⟩
  · exact EReal.coe_ne_top _ (erealIntegral_coe hint ▸ h)
  · simpa using integrable_toReal_of_erealIntegral_ne_bot_of_ne_top
      (measurable_llr μ ν).coe_real_ereal.aemeasurable (erealIntegral_llr_ne_bot hμν) htop

end MeasureTheory
