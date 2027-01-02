/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Integrals with respect to inner regular measures

Let `μ` be a measure that is inner regular for compact sets on sets of finite measure, as regular
and inner regular measures are. The integral of the norm of an integrable function is then carried
by a compact set up to an arbitrarily small error: the function is first cut off to a set of finite
measure, which is approximated from inside by a compact set, and absolute continuity of the
integral controls the difference.

## Main results

* `MeasureTheory.Integrable.exists_isCompact_isClosed_setIntegral_compl_norm_lt`: an integrable
  `a` has `∫_{Kᶜ} ‖a‖ < ε` for some closed compact `K`.
-/

public section

namespace MeasureTheory

/-- The integral of an integrable function is concentrated on a compact set, up to an arbitrarily
small error: for a measure inner regular for compact sets on sets of finite measure, every
integrable `a` has `∫_{Kᶜ} ‖a‖ < ε` for some closed compact `K`. -/
theorem Integrable.exists_isCompact_isClosed_setIntegral_compl_norm_lt
    {X E : Type*} [TopologicalSpace X] [R1Space X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.InnerRegularCompactLTTop] [NormedAddCommGroup E] {a : X → E}
    (ha : Integrable a μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, IsCompact K ∧ IsClosed K ∧ ∫ x in Kᶜ, ‖a x‖ ∂μ < ε := by
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := by simpa using hε
  -- Cut off first to a set `s` of finite measure, then to a compact `K ⊆ s`.
  obtain ⟨s, hs, hμs, hsa⟩ :=
    (memLp_one_iff_integrable.2 ha).exists_eLpNorm_indicator_compl_lt ENNReal.one_ne_top hε2
  obtain ⟨δ, hδ, hδa⟩ := exists_pos_setLIntegral_lt_of_measure_lt ha.2.ne hε2
  obtain ⟨K, -, hK, hKc, hKδ⟩ := hs.exists_isCompact_isClosed_sdiff_lt hμs.ne hδ.ne'
  refine ⟨K, hK, hKc, ?_⟩
  rw [eLpNorm_one_eq_lintegral_eNorm (ha.aestronglyMeasurable.indicator hs.compl)] at hsa
  simp_rw [eNorm_indicator_eq_indicator_eNorm] at hsa
  rw [lintegral_indicator hs.compl] at hsa
  rw [← ENNReal.ofReal_lt_ofReal_iff hε, ofReal_integral_norm_eq_lintegral_eNorm ha.restrict]
  calc ∫⁻ x in Kᶜ, ‖a x‖ₑ ∂μ ≤ ∫⁻ x in sᶜ ∪ s \ K, ‖a x‖ₑ ∂μ :=
        lintegral_mono_set fun x hx ↦ by by_cases hxs : x ∈ s <;> simp_all
    _ ≤ ∫⁻ x in sᶜ, ‖a x‖ₑ ∂μ + ∫⁻ x in s \ K, ‖a x‖ₑ ∂μ := lintegral_union_le _ _ _
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hsa (hδa _ hKδ)
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end MeasureTheory
