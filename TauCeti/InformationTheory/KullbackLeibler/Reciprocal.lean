/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv

/-!
# Kullback–Leibler divergence in terms of the reciprocal density

The density of the reference measure relative to the integrating measure
determines the logarithmic term and whether the divergence is finite. The
reference measure may have a singular part.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace InformationTheory

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} [SigmaFinite μ] [SigmaFinite ν]

/-- The finite value of the divergence in terms of the density of `ν` relative to `μ`.
The singular part of `ν` contributes to its total mass. -/
theorem klDiv_of_ae_pos_reverse_rnDeriv
    (hpos : ∀ᵐ x ∂μ, 0 < (ν.rnDeriv μ x).toReal)
    (hlog : Integrable (fun x ↦ Real.log (ν.rnDeriv μ x).toReal) μ) :
    klDiv μ ν = ENNReal.ofReal (ν.real univ - μ.real univ -
      ∫ x, Real.log (ν.rnDeriv μ x).toReal ∂μ) := by
  have hac : μ ≪ ν := Measure.absolutelyContinuous_iff_ae_rnDeriv_pos.2 <| by
    filter_upwards [hpos] with x hx using ENNReal.toReal_pos_iff.1 hx |>.1
  have hllr : llr μ ν =ᵐ[μ] fun x ↦ -Real.log (ν.rnDeriv μ x).toReal := by
    filter_upwards [neg_llr hac] with x hx
    simp only [llr_def ν μ, Pi.neg_apply] at hx
    rw [← hx, neg_neg]
  rw [klDiv_of_ac_of_integrable hac (hlog.neg.congr hllr.symm),
    integral_congr_ae hllr, integral_neg]
  congr 1
  ring

/-- The divergence is infinite precisely when the reverse density fails to be positive
almost everywhere or its logarithm fails to be integrable. -/
theorem klDiv_eq_top_iff_reverse_rnDeriv :
    klDiv μ ν = ∞ ↔
      ¬ ((∀ᵐ x ∂μ, 0 < (ν.rnDeriv μ x).toReal) ∧
        Integrable (fun x ↦ Real.log (ν.rnDeriv μ x).toReal) μ) := by
  constructor
  · rintro h ⟨hpos, hlog⟩
    rw [klDiv_of_ae_pos_reverse_rnDeriv hpos hlog] at h
    exact ENNReal.ofReal_ne_top h
  · intro h
    by_cases hac : μ ≪ ν
    · apply klDiv_of_not_integrable
      intro hllr
      refine h ⟨?_, by simpa only [llr_def] using hllr.neg.congr (neg_llr hac)⟩
      filter_upwards [Measure.absolutelyContinuous_iff_ae_rnDeriv_pos.1 hac,
        Measure.rnDeriv_ne_top ν μ] with x hx htop
      exact ENNReal.toReal_pos hx.ne' htop
    · exact klDiv_of_not_ac hac

end InformationTheory
