/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Analysis.Bochner.CharFun.Inversion

/-!
# The characteristic function of a uniform law is not integrable

The uniform law on a nondegenerate interval has a bounded density, but not a continuous one: its
density jumps at the endpoints. A finite measure on `ℝ` with integrable characteristic function has
a continuous density, so the characteristic function of a uniform law is not integrable. It is
square integrable, by Plancherel's theorem
(`MeasureTheory.memLp_charFun_withDensity_two_of_ae_le`).

## Main results

* `TauCeti.Probability.not_integrable_charFun_uniformMeasure`: the characteristic function of the
  uniform law on `(a, b]` is not integrable when `a < b`.
-/

public section

open MeasureTheory Set

namespace TauCeti.Probability

/-- The characteristic function of the uniform law on a nondegenerate interval is not integrable:
otherwise the law would have a continuous density. -/
theorem not_integrable_charFun_uniformMeasure {a b : ℝ} (hab : a < b) :
    ¬ Integrable (charFun (uniformMeasure a b)) := by
  intro h
  set f := (uniformMeasure a b).charFunDensity
  have hf : Continuous f := Measure.continuous_charFunDensity
  -- The continuous density `f` agrees almost everywhere with the uniform density.
  have hae : f =ᵐ[volume] uniformPDFReal a b := by
    have heq := (Measure.eq_withDensity_charFunDensity h).symm.trans uniformMeasure_eq_withDensity
    simp_rw [uniformPDF_eq_ofReal_uniformPDFReal] at heq
    filter_upwards [(withDensity_eq_iff_of_sigmaFinite hf.measurable.ennreal_ofReal.aemeasurable
      measurable_uniformPDFReal.ennreal_ofReal.aemeasurable).1 heq] with x hx
    refine (ENNReal.ofReal_eq_ofReal_iff (Measure.charFunDensity_nonneg x) ?_).1 hx
    by_cases hxm : x ∈ Ioc a b
    · simpa [hxm] using hab.le
    · simp [hxm]
  -- So `f b` is any constant value that the uniform density takes on an open set adherent to `b`.
  have hval {U : Set ℝ} {c : ℝ} (hU : IsOpen U) (hc : ∀ x ∈ U, uniformPDFReal a b x = c)
      (hb : b ∈ closure U) : f b = c := by
    have hon : EqOn f (fun _ ↦ c) U := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hU hf.continuousOn continuousOn_const
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hU.measurableSet] with x hx hxU
      rw [hx, hc x hxU]
    exact hon.closure hf continuous_const hb
  have hleft : f b = (b - a)⁻¹ :=
    hval isOpen_Ioo (fun x hx ↦ uniformPDFReal_of_mem (Ioo_subset_Ioc_self hx))
      (by rw [closure_Ioo hab.ne]; exact right_mem_Icc.2 hab.le)
  have hright : f b = 0 :=
    hval isOpen_Ioi (fun x hx ↦ uniformPDFReal_of_notMem fun hx' ↦ (not_lt.2 hx'.2) hx)
      (by rw [closure_Ioi]; exact self_mem_Ici)
  exact (inv_pos.2 (sub_pos.2 hab)).ne' (hleft.symm.trans hright)

end TauCeti.Probability
