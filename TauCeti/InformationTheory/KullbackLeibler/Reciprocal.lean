/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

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

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]

omit [IsFiniteMeasure μ] in
private theorem ac_of_ae_pos_reverse_rnDeriv
    (h : ∀ᵐ x ∂μ, 0 < (ν.rnDeriv μ x).toReal) : μ ≪ ν := by
  refine (withDensity_inv_same (Measure.measurable_rnDeriv ν μ) ?_ (Measure.rnDeriv_ne_top _ _)
    ).symm.absolutelyContinuous.trans ?_
  · filter_upwards [h] with x hx
    exact fun he ↦ by simp [he] at hx
  · exact (withDensity_absolutelyContinuous _ _).trans
      ((Measure.withDensity_rnDeriv_le ν μ).absolutelyContinuous)

private theorem ae_pos_reverse_rnDeriv_of_ac (h : μ ≪ ν) :
    ∀ᵐ x ∂μ, 0 < (ν.rnDeriv μ x).toReal := by
  filter_upwards [Measure.rnDeriv_pos' h, Measure.rnDeriv_ne_top ν μ] with x hx htop
  exact ENNReal.toReal_pos hx.ne' htop

private theorem llr_ae_eq_neg_log_reverse_rnDeriv (h : μ ≪ ν) :
    llr μ ν =ᵐ[μ] fun x ↦ -Real.log (ν.rnDeriv μ x).toReal := by
  filter_upwards [Measure.inv_rnDeriv' h] with x hx
  simp only [Pi.inv_apply] at hx
  simp only [llr_def, ← hx, ENNReal.toReal_inv, Real.log_inv]

/-- The finite value of the divergence in terms of the density of `ν` relative to `μ`.
The singular part of `ν` contributes to its total mass. -/
theorem klDiv_of_ae_pos_reverse_rnDeriv
    (hpos : ∀ᵐ x ∂μ, 0 < (ν.rnDeriv μ x).toReal)
    (hlog : Integrable (fun x ↦ Real.log (ν.rnDeriv μ x).toReal) μ) :
    klDiv μ ν = ENNReal.ofReal (ν.real univ - μ.real univ -
      ∫ x, Real.log (ν.rnDeriv μ x).toReal ∂μ) := by
  have hac := ac_of_ae_pos_reverse_rnDeriv hpos
  have hllr := llr_ae_eq_neg_log_reverse_rnDeriv hac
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
      have hneg := hllr.congr (llr_ae_eq_neg_log_reverse_rnDeriv hac)
      refine h ⟨ae_pos_reverse_rnDeriv_of_ac hac, hneg.neg.congr (.of_forall fun x ↦ ?_)⟩
      simp
    · exact klDiv_of_not_ac hac

end InformationTheory
