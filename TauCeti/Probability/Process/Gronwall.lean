/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.TimeMeasure
import TauCeti.Analysis.ODE.Gronwall.Integrable

/-!
# Grönwall inequalities for time measure

Two consequences of Grönwall's inequality for integrals against
`TauCeti.Probability.timeMeasure`, stated for lower integrals so that measurability of the data is
not a separate hypothesis; the second does not assume finiteness either. The first applies to
second moments of stochastic integrals, and the second to a single path of a process with an
absolutely continuous part.

## Main results

* `TauCeti.Probability.eq_zero_of_le_mul_lintegral_timeMeasure`: a monotone function bounded by a
  multiple of its running integral is zero where it is finite.
* `TauCeti.Probability.eNorm_le_add_mul_lintegral_timeMeasure`: if `z t = ∫₀ᵗ β s ds + j t` with
  `‖β‖ ≤ L ‖z‖`, then `‖z t‖` is bounded in terms of `‖j‖` alone.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §5.2.B, Problem 2.7.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-- A monotone function which is finite at `T` and bounded on `[0, T]` by a multiple of its own
running integral vanishes at `T`. -/
theorem eq_zero_of_le_mul_lintegral_timeMeasure {E : ℝ≥0 → ℝ≥0∞} (hE : Monotone E)
    {T C : ℝ≥0} (hT : E T ≠ ∞) (h : ∀ t ≤ T, E t ≤ C * ∫⁻ s, E s ∂timeMeasure t) : E T = 0 := by
  have hfin {s : ℝ≥0} (hs : s ≤ T) : E s ≠ ∞ := ne_top_of_le_ne_top hT (hE hs)
  have hu : IntegrableOn (fun r : ℝ ↦ (E r.toNNReal).toReal) (Icc 0 (T : ℝ)) :=
    MonotoneOn.integrableOn_isCompact isCompact_Icc fun a _ b hb hab ↦
      ENNReal.toReal_mono (hfin (Real.toNNReal_le_iff_le_coe.2 hb.2))
        (hE (Real.toNNReal_le_toNNReal hab))
  have hle (r : ℝ) (hr : r ∈ Icc 0 (T : ℝ)) : (E r.toNNReal).toReal ≤
      0 + C * ∫ s in (0 : ℝ)..r, (E s.toNNReal).toReal := by
    have hrT : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hr.2
    have hlt : ∀ᵐ s ∂timeMeasure r.toNNReal, E s < ∞ :=
      (ae_mem_Ioc_timeMeasure _).mono fun s hs ↦ (hfin (hs.2.trans hrT)).lt_top
    have hint : ∫⁻ s, E s ∂timeMeasure r.toNNReal ≠ ∞ := by
      refine ne_top_of_le_ne_top (b := ∫⁻ _, E T ∂timeMeasure r.toNNReal) ?_
        (lintegral_mono_ae ((ae_mem_Ioc_timeMeasure _).mono fun s hs ↦ hE (hs.2.trans hrT)))
      simpa using ENNReal.mul_ne_top hT ENNReal.coe_ne_top
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hint) (h _ hrT)
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ← integral_toReal hE.measurable.aemeasurable hlt,
      integral_timeMeasure, Real.coe_toNNReal r hr.1, ← zero_add (_ * _)] at this
  have hT' : (T : ℝ) ∈ Icc 0 (T : ℝ) := ⟨T.coe_nonneg, le_rfl⟩
  have := le_mul_exp_of_le_add_mul_integral hu C.coe_nonneg
    (ae_restrict_of_forall_mem measurableSet_Icc hle) hT' (hle T hT')
  rw [zero_mul, Real.toNNReal_coe] at this
  exact ((ENNReal.toReal_eq_zero_iff _).1 (this.antisymm ENNReal.toReal_nonneg)).resolve_right hT

/-- **Grönwall's inequality with a forcing term.** If `z s = ∫₀ˢ β r dr + j s` for all `s ≤ t`, with
`‖β‖ ≤ L ‖z‖` almost everywhere on `(0, t]`, then `‖z t‖` is bounded in terms of `‖j‖` on `[0, t]`.
No regularity of `j` is needed, and `β` is not assumed integrable. -/
theorem eNorm_le_add_mul_lintegral_timeMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z j β : ℝ≥0 → E} {L t : ℝ≥0} (heq : ∀ s ≤ t, z s = (∫ r, β r ∂timeMeasure s) + j s)
    (hβ : ∀ᵐ s ∂timeMeasure t, ‖β s‖ ≤ L * ‖z s‖) :
    ‖z t‖ₑ ≤ ‖j t‖ₑ +
      ENNReal.ofReal (Real.exp (L * t)) * (L * ∫⁻ s, ‖j s‖ₑ ∂timeMeasure t) := by
  by_cases hi : Integrable β (timeMeasure t)
  swap
  · rw [heq t le_rfl, integral_undef hi, zero_add]
    exact le_self_add
  set c := L * ∫⁻ s, ‖j s‖ₑ ∂timeMeasure t with hc
  rcases eq_or_ne c ∞ with htop | hfin
  · simp [htop, Real.exp_pos]
  let B : ℝ≥0 → E := fun s ↦ ∫ r, β r ∂timeMeasure (min s t)
  have hB : Continuous B := (continuousOn_integral_timeMeasure hi).comp_continuous
    (continuous_id.min continuous_const) fun s ↦ min_le_right s t
  have hBeq {s : ℝ≥0} (hs : s ≤ t) : B s = ∫ r, β r ∂timeMeasure s := by
    simp only [B, min_eq_left hs]
  have hzB {s : ℝ≥0} (hs : s ≤ t) : z s = j s + B s := by rw [heq s hs, hBeq hs, add_comm]
  have hle (s : ℝ≥0) (hs : s ≤ t) :
      ‖B s‖ ≤ c.toReal + L * ∫ r in (0 : ℝ)..s, ‖B r.toNNReal‖ := by
    have hBi : Integrable B (timeMeasure s) := (hB.memLp_timeMeasure 1 s).integrable le_rfl
    rw [← integral_timeMeasure s fun r ↦ ‖B r‖, ← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal hfin,
      ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ofReal_integral_norm_eq_lintegral_eNorm hBi, ofReal_norm, hc, ← mul_add]
    calc ‖B s‖ₑ ≤ ∫⁻ r, L * (‖j r‖ₑ + ‖B r‖ₑ) ∂timeMeasure s := by
          rw [hBeq hs]
          refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
          filter_upwards [ae_mono (timeMeasure_mono hs) hβ, ae_mem_Ioc_timeMeasure s] with r hr hrs
          refine le_trans ?_ (mul_le_mul_right (eNorm_add_le _ _) _)
          rw [← hzB (hrs.2.trans hs)]
          simpa [eNorm_eq_nnNorm, ← ENNReal.coe_mul, ← NNReal.coe_le_coe] using hr
      _ = L * (∫⁻ r, ‖j r‖ₑ ∂timeMeasure s + ∫⁻ r, ‖B r‖ₑ ∂timeMeasure s) := by
          rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
            lintegral_add_right _ hB.eNorm.measurable]
      _ ≤ _ := by
          gcongr
          exact timeMeasure_mono hs
  have hBr : IntegrableOn (fun r : ℝ ↦ ‖B r.toNNReal‖) (Icc 0 (t : ℝ)) :=
    (hB.comp continuous_real_toNNReal).norm.integrableOn_Icc
  have h := le_mul_exp_of_le_add_mul_integral hBr L.coe_nonneg
    (ae_restrict_of_forall_mem measurableSet_Icc fun r hr ↦ by
      simpa only [Real.coe_toNNReal r hr.1] using hle _ (Real.toNNReal_le_iff_le_coe.2 hr.2))
    ⟨t.coe_nonneg, le_rfl⟩ (by simpa only [Real.toNNReal_coe] using hle t le_rfl)
  rw [Real.toNNReal_coe, sub_zero, mul_comm] at h
  rw [hzB le_rfl]
  refine (eNorm_add_le _ _).trans (add_le_add_right ?_ _)
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

end TauCeti.Probability
