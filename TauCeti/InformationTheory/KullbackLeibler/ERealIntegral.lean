/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.MeasureTheory.Integral.EReal.Basic
import TauCeti.InformationTheory.KullbackLeibler.Integral
import TauCeti.MeasureTheory.Measure.LogLikelihoodRatio

/-!
# The Kullback–Leibler divergence as an extended integral

Mathlib defines `InformationTheory.klDiv μ ν` by cases: it is `∞` unless `μ ≪ ν` and the
log-likelihood ratio is integrable. With the extended integral `MeasureTheory.erealIntegral` a
single formula covers all cases. For finite measures `μ` and `ν`,

`klDiv μ ν + μ univ = ∫ -log (dν/dμ) dμ + ν univ` in `EReal`,

where `log` is the extended logarithm, with `log 0 = ⊥`. No absolute continuity is assumed: on the
part of `μ` singular to `ν` the density `dν/dμ` vanishes, and both sides are `⊤`. If `μ ≪ ν`, the
integrand can be replaced by the log-likelihood ratio `llr μ ν`, integrable or not. If the masses
agree, for instance for probability measures, the mass terms disappear.

The integral on the right is `MeasureTheory.Measure.klIntegral μ ν`, by
`MeasureTheory.Measure.klIntegral_eq_erealIntegral_log_inv_rnDeriv`.

## Main statements

* `InformationTheory.coe_klDiv_add_measure_univ`: the formula for all finite measures.
* `InformationTheory.coe_klDiv_add_measure_univ_eq_erealIntegral_llr`: the formula with `llr μ ν`,
  for `μ ≪ ν`.
* `InformationTheory.coe_klDiv_eq_erealIntegral`,
  `InformationTheory.coe_klDiv_eq_erealIntegral_llr`: the formulas for measures of the same mass.

## Provenance

The two formulas with `llr μ ν` are adapted from Statlib (https://github.com/stat-lib/statlib),
commit `8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`Statlib/ForMathlib/InformationTheory/KullbackLeibler/EIntegral.lean` by Rémy Degenne, declarations
`coe_klDiv_eq_eintegral_llr` and `coe_klDiv_eq_eintegral_llr_of_measure_eq`.
-/

public section

open MeasureTheory Set

namespace InformationTheory

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} [IsFiniteMeasure μ]

/-- **The Kullback–Leibler divergence as an extended integral.** For finite measures, the divergence
plus the mass of `μ` is the extended integral of `-log (dν/dμ)` against `μ` plus the mass of `ν`.
Neither absolute continuity nor integrability is assumed. -/
theorem coe_klDiv_add_measure_univ (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (klDiv μ ν : EReal) + μ univ =
      erealIntegral μ (fun x ↦ -ENNReal.log (ν.rnDeriv μ x)) + ν univ := by
  simp only [Measure.coe_klDiv_add_measure_univ_eq_klIntegral_add,
    Measure.klIntegral_eq_erealIntegral_log_inv_rnDeriv, ENNReal.log_inv]

/-- For finite measures `μ ≪ ν`, the divergence plus the mass of `μ` is the extended integral of the
log-likelihood ratio plus the mass of `ν`. The log-likelihood ratio need not be integrable. -/
theorem coe_klDiv_add_measure_univ_eq_erealIntegral_llr [IsFiniteMeasure ν] (hμν : μ ≪ ν) :
    (klDiv μ ν : EReal) + μ univ = erealIntegral μ (fun x ↦ (llr μ ν x : EReal)) + ν univ := by
  rw [coe_klDiv_add_measure_univ, erealIntegral_congr_ae (neg_log_rnDeriv_ae_eq_llr hμν)]

/-- For finite measures of the same mass, the divergence is the extended integral of `-log (dν/dμ)`
against `μ`. -/
theorem coe_klDiv_eq_erealIntegral (h : μ univ = ν univ) :
    (klDiv μ ν : EReal) = erealIntegral μ (fun x ↦ -ENNReal.log (ν.rnDeriv μ x)) := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  simp only [← Measure.klIntegral_eq_klDiv h, Measure.klIntegral_eq_erealIntegral_log_inv_rnDeriv,
    ENNReal.log_inv]

/-- For finite measures `μ ≪ ν` of the same mass, the divergence is the extended integral of the
log-likelihood ratio. -/
theorem coe_klDiv_eq_erealIntegral_llr (hμν : μ ≪ ν) (h : μ univ = ν univ) :
    (klDiv μ ν : EReal) = erealIntegral μ (fun x ↦ (llr μ ν x : EReal)) := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  rw [coe_klDiv_eq_erealIntegral h, erealIntegral_congr_ae (neg_log_rnDeriv_ae_eq_llr hμν)]

end InformationTheory
