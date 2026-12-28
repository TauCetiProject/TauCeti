/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.LocalProperty
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Probability.Martingale.Local.Stability
import TauCeti.Probability.Martingale.MaximalInequality.Lp

/-!
# Doob's `L²` inequality for local martingales

Let `M` be a strongly progressive right-continuous local martingale and let `A` be a
right-continuous process such that `‖M‖² - A` is a local martingale. For a real or Hilbert-valued
`M`, the quadratic variation of `M` is such a process. If `A` is nonnegative at time `⊥` and is at
most `C` up to a stopping time `τ`, then
`E (sup_{t ≤ τ} ‖M t‖)² ≤ 4 (E ‖M ⊥‖² + C P(Ω))`. If in addition `M ⊥` is square integrable, then
one square-integrable random variable bounds the path of `M` up to `τ`, which is what optional
sampling at an unbounded `τ` needs.

The process `M` may have jumps, and `A` need be neither monotone nor adapted. No martingale property
of the stopped process is assumed. If `M ⊥` is square integrable, it is a consequence of the bound.

## Main results

* `ProbabilityTheory.Locally.lintegral_iSup_eNorm_sq_le_of_le`: the maximal inequality.
* `ProbabilityTheory.Locally.exists_memLp_two_forall_norm_le`: a square-integrable bound of the path
  up to the stopping time.

## References

* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter IV, §1.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition, Springer,
  1991, Chapter 1, §5.
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  [MeasurableSpace ι] [BorelSpace ι]
  {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : ι → Ω → E} {A : ι → Ω → ℝ} {τ : Ω → WithTop ι}

omit [IsFiniteMeasure P] [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι]
  [BorelSpace ι] [TopologicalSpace ι] [NormedSpace ℝ E] [CompleteSpace E] in
/-- At one sample point let `A ≤ C` up to the time `τ`. Then the squared norm of `stopIndicator θ M`
at the time `t ∧ τ ∧ θ'` is at most `C` plus the value of `stopIndicator θ' (‖M‖² - A)` at the time
`t ∧ τ ∧ θ`, plus the squared norm of the initial value where `θ' = ⊥`. -/
private theorem norm_stage_sq_le {θ θ' : Ω → WithTop ι} {C : ℝ≥0} {ω : Ω} (t : ι)
    (hC : ∀ t : ι, t ≤ τ ω → A t ω ≤ C) :
    ‖stoppedProcess (stopIndicator θ M) (τ ⊓ θ') t ω‖ ^ 2 ≤
      stoppedProcess (stopIndicator θ' fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) (τ ⊓ θ) t ω + C +
        {ω | ⊥ < θ' ω}ᶜ.indicator (fun ω ↦ ‖M ⊥ ω‖ ^ 2) ω := by
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top
    (min_le_left (t : WithTop ι) (τ ω ⊓ θ ω ⊓ θ' ω)))
  have h1 : min (min (t : WithTop ι) ((τ ⊓ θ') ω)) (θ ω) = v := by
    rw [hv, Pi.inf_apply, inf_right_comm (τ ω), inf_assoc]
  have h2 : min (min (t : WithTop ι) ((τ ⊓ θ) ω)) (θ' ω) = v := by
    rw [hv, Pi.inf_apply, inf_assoc]
  have hvτ : (v : WithTop ι) ≤ τ ω := hv ▸ (min_le_right _ _).trans (inf_le_left.trans inf_le_left)
  have hZ : ‖stoppedProcess (stopIndicator θ M) (τ ⊓ θ') t ω‖ ^ 2 ≤ ‖M v ω‖ ^ 2 := by
    rw [stoppedProcess_stopIndicator_apply, h1,
      WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    split_ifs
    · rfl
    · simp
  refine hZ.trans ?_
  rw [stoppedProcess_stopIndicator_apply, h2,
    WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  by_cases hω : ⊥ < θ' ω
  · have := hC v hvτ
    simp only [hω, ite_true, mem_compl_iff, mem_ofPred_eq, not_true_eq_false, not_false_eq_true,
      indicator_of_notMem, add_zero]
    linarith
  · have hv0 : v = ⊥ := by
      have : (v : WithTop ι) ≤ ⊥ := hv ▸ (min_le_right _ _).trans
        (inf_le_right.trans (not_lt.1 hω))
      exact WithTop.coe_eq_bot.1 (le_bot_iff.1 this)
    simp [hω, hv0]

omit [MeasurableSpace ι] [BorelSpace ι] [NormedSpace ℝ E] [CompleteSpace E] in
/-- The second moment of `stopIndicator θ M` at the time `t ∧ τ ∧ θ'` is at most `E ‖M ⊥‖² + C P(Ω)`
if `stopIndicator θ' (‖M‖² - A)` is a martingale, `A` is nonnegative at time `⊥` and at most `C` up
to `τ`, and `M ⊥` is square integrable. -/
private theorem lintegral_eNorm_stage_sq_le {θ θ' : Ω → WithTop ι} {t : ι}
    (hZ : AEStronglyMeasurable (stoppedProcess (stopIndicator θ M) (τ ⊓ θ') t) P)
    (hτ : IsStoppingTime 𝓕 τ) (hθ : IsStoppingTime 𝓕 θ) (hθ' : IsStoppingTime 𝓕 θ')
    (hW : Martingale (stopIndicator θ' fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) 𝓕 P)
    (hc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ ‖M t ω‖ ^ 2 - A t ω)
    (hA0 : ∀ᵐ ω ∂P, 0 ≤ A ⊥ ω) (h0 : MemLp (M ⊥) 2 P) {C : ℝ≥0}
    (hC : ∀ᵐ ω ∂P, ∀ t : ι, t ≤ τ ω → A t ω ≤ C) :
    ∫⁻ ω, ‖stoppedProcess (stopIndicator θ M) (τ ⊓ θ') t ω‖ₑ ^ 2 ∂P ≤
      ∫⁻ ω, ‖M ⊥ ω‖ₑ ^ 2 ∂P + C * P univ := by
  set W := stopIndicator θ' fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω with hWdef
  set S := {ω | ⊥ < θ' ω}
  have hS : MeasurableSet S := by
    simpa only [WithTop.coe_bot] using 𝓕.le ⊥ _ (hθ'.measurableSet_gt ⊥)
  have hWc : ∀ᵐ ω ∂P, IsRightContinuous (W · ω) :=
    hc.mono fun ω h ↦ IsRightContinuous.stopIndicator (X := fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) h
  have h02 := h0.norm.integrable_sq
  have hWi : Integrable (stoppedProcess W (τ ⊓ θ) t) P := by
    rw [stoppedProcess_eq_stoppedValue]
    exact hW.integrable_stoppedValue hWc ((isStoppingTime_const 𝓕 t).min (hτ.min hθ))
      fun _ ↦ min_le_left _ _
  have hle : ∀ᵐ ω ∂P, ‖stoppedProcess (stopIndicator θ M) (τ ⊓ θ') t ω‖ ^ 2 ≤
      stoppedProcess W (τ ⊓ θ) t ω + C + Sᶜ.indicator (fun ω ↦ ‖M ⊥ ω‖ ^ 2) ω :=
    hC.mono fun ω h ↦ norm_stage_sq_le t h
  have hi1 : Integrable (fun ω ↦ stoppedProcess W (τ ⊓ θ) t ω + C) P :=
    hWi.add (integrable_const _)
  have hint : Integrable (fun ω ↦ stoppedProcess W (τ ⊓ θ) t ω + C +
      Sᶜ.indicator (fun ω ↦ ‖M ⊥ ω‖ ^ 2) ω) P := hi1.add (h02.indicator hS.compl)
  have hZi : Integrable (fun ω ↦ ‖stoppedProcess (stopIndicator θ M) (τ ⊓ θ') t ω‖ ^ 2) P :=
    hint.mono' (hZ.norm.pow 2) (hle.mono fun ω h ↦ by simpa using h)
  have hW0 : ∫ ω, stoppedProcess W (τ ⊓ θ) t ω ∂P ≤ ∫ ω in S, ‖M ⊥ ω‖ ^ 2 ∂P := by
    refine (hW.integral_stoppedProcess_eq hWc (hτ.min hθ) t).trans_le ?_
    rw [← integral_indicator hS]
    refine integral_mono_ae (hW.integrable ⊥) (h02.indicator hS) (hA0.mono fun ω h ↦ ?_)
    simp only [hWdef, stopIndicator_bot]
    exact indicator_le_indicator (sub_le_self _ h)
  have key : ∫ ω, ‖stoppedProcess (stopIndicator θ M) (τ ⊓ θ') t ω‖ ^ 2 ∂P ≤
      ∫ ω, ‖M ⊥ ω‖ ^ 2 ∂P + C * P.real univ := by
    refine (integral_mono_ae hZi hint hle).trans ?_
    rw [integral_add hi1 (h02.indicator hS.compl), integral_add hWi (integrable_const _),
      integral_const, smul_eq_mul, mul_comm (P.real _), integral_indicator hS.compl,
      ← integral_add_compl hS h02]
    linarith
  rw [hZi.lintegral_enorm_pow_eq_ofReal_integral, h02.lintegral_enorm_pow_eq_ofReal_integral]
  refine (ENNReal.ofReal_le_ofReal key).trans ?_
  rw [ENNReal.ofReal_add (integral_nonneg fun _ ↦ by positivity) (by positivity),
    ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_measureReal]

omit [IsFiniteMeasure P] [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι]
  [BorelSpace ι] [TopologicalSpace ι] [NormedSpace ℝ E] [CompleteSpace E] in
/-- At a sample point where the times `θ n` and `θ' n` tend to `⊤`, the squared supremum of the norm
of the path of `M` stopped at `τ` is at most the limit inferior of the same quantity for the
processes `stopIndicator (θ n) M` stopped at `τ ∧ θ' n`. -/
private theorem iSup_eNorm_stoppedProcess_sq_le_liminf {θ θ' : ℕ → Ω → WithTop ι} {ω : Ω}
    (h1 : ∀ t : ι, ∀ᶠ n in atTop, t < θ n ω) (h2 : ∀ t : ι, ∀ᶠ n in atTop, t < θ' n ω) :
    (⨆ t, ‖stoppedProcess M τ t ω‖ₑ) ^ 2 ≤ liminf (fun n ↦
      (⨆ t, ‖stoppedProcess (stopIndicator (θ n) M) (τ ⊓ θ' n) t ω‖ₑ) ^ 2) atTop := by
  rw [ENNReal.iSup_pow]
  refine iSup_le fun t ↦ le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [h1 t, h2 t] with n h3 h4
  have h5 : min (min (t : WithTop ι) ((τ ⊓ θ' n) ω)) (θ n ω) = min (t : WithTop ι) (τ ω) := by
    rw [Pi.inf_apply, ← min_assoc, min_eq_left ((min_le_left _ _).trans h4.le),
      min_eq_left ((min_le_left _ _).trans h3.le)]
  have h : stoppedProcess (stopIndicator (θ n) M) (τ ⊓ θ' n) t ω = stoppedProcess M τ t ω := by
    rw [stoppedProcess_stopIndicator_apply, ite_eq_left (bot_le.trans_lt h3), h5,
      stoppedProcess_apply]
  rw [← h]
  gcongr
  exact le_iSup (fun t ↦ ‖stoppedProcess (stopIndicator (θ n) M) (τ ⊓ θ' n) t ω‖ₑ) t

/-- **Doob's `L²` inequality for a local martingale and a compensator of its square.** Let `M` and
`‖M‖² - A` be local martingales, where `M` is strongly progressive, `M` and `A` have almost surely
right-continuous paths, and `A ⊥ ≥ 0` almost surely. If almost surely `A t ≤ C` for all times
`t ≤ τ`, for a stopping time `τ`, then `E (sup_t ‖M (t ∧ τ)‖)² ≤ 4 (E ‖M ⊥‖² + C P(Ω))`. The
right-hand side may be infinite, `τ` may take the value `⊤`, and `A` need be neither monotone nor
adapted. -/
theorem Locally.lintegral_iSup_eNorm_sq_le_of_le
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P) (hprog : IsStronglyProgressive 𝓕 M)
    (hMc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω))
    (hMA : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) P)
    (hAc : ∀ᵐ ω ∂P, IsRightContinuous (A · ω)) (hA0 : ∀ᵐ ω ∂P, 0 ≤ A ⊥ ω)
    (hτ : IsStoppingTime 𝓕 τ) {C : ℝ≥0} (hC : ∀ᵐ ω ∂P, ∀ t : ι, t ≤ τ ω → A t ω ≤ C) :
    ∫⁻ ω, (⨆ t, ‖stoppedProcess M τ t ω‖ₑ) ^ 2 ∂P ≤
      4 * (∫⁻ ω, ‖M ⊥ ω‖ₑ ^ 2 ∂P + C * P univ) := by
  by_cases h0 : MemLp (M ⊥) 2 P
  swap
  · have hm := ((hprog.stronglyAdapted ⊥).mono (𝓕.le ⊥)).aestronglyMeasurable (μ := P)
    simp [not_lt_top_iff.1 (mt hm.memLp_two_iff_lintegral_enorm_sq_lt_top.2 h0)]
  obtain ⟨θ, hθ, hmart⟩ := locally_iff_stopIndicator.mp hM
  obtain ⟨θ', hθ', hmart'⟩ := locally_iff_stopIndicator.mp hMA
  have hc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ ‖M t ω‖ ^ 2 - A t ω := by
    filter_upwards [hMc, hAc] with ω h1 h2 t using ((h1 t).norm.pow 2).sub (h2 t)
  let Z (n : ℕ) := stoppedProcess (stopIndicator (θ n) M) (τ ⊓ θ' n)
  have hZ (n : ℕ) : Martingale (Z n) 𝓕 P ∧ ∀ᵐ ω ∂P, IsRightContinuous (Z n · ω) := by
    have hWc : ∀ᵐ ω ∂P, IsRightContinuous (stopIndicator (θ n) M · ω) :=
      hMc.mono fun ω h ↦ h.stopIndicator
    exact ⟨(hmart n).stoppedProcess (isStable_iff_stopIndicator.1
      𝓕.isStable_isStronglyProgressive M hprog _ (hθ.isStoppingTime n)) hWc
      (hτ.min (hθ'.isStoppingTime n)), hWc.mono fun ω h ↦ h.stoppedProcess⟩
  have hbound (n : ℕ) : ∫⁻ ω, (⨆ t, ‖Z n t ω‖ₑ) ^ 2 ∂P ≤
      4 * (∫⁻ ω, ‖M ⊥ ω‖ₑ ^ 2 ∂P + C * P univ) := by
    have h := (hZ n).1.lintegral_iSup_eNorm_rpow_le_iSup (hZ n).2 one_lt_two
    have h4 : ENNReal.ofReal (2 / (2 - 1)) ^ (2 : ℝ) = 4 := by norm_num
    simp only [ENNReal.rpow_two, h4] at h
    refine h.trans (mul_le_mul_right (iSup_le fun t ↦ ?_) 4)
    exact lintegral_eNorm_stage_sq_le ((hZ n).1.integrable t).aestronglyMeasurable hτ
      (hθ.isStoppingTime n) (hθ'.isStoppingTime n) (hmart' n) hc hA0 h0 hC
  have hlim : ∀ᵐ ω ∂P, (⨆ t, ‖stoppedProcess M τ t ω‖ₑ) ^ 2 ≤
      liminf (fun n ↦ (⨆ t, ‖Z n t ω‖ₑ) ^ 2) atTop := by
    filter_upwards [hθ.tendsto_top, hθ'.tendsto_top] with ω h1 h2
    exact iSup_eNorm_stoppedProcess_sq_le_liminf
      (fun t ↦ h1.eventually_const_lt (WithTop.coe_lt_top t))
      fun t ↦ h2.eventually_const_lt (WithTop.coe_lt_top t)
  calc _ ≤ ∫⁻ ω, liminf (fun n ↦ (⨆ t, ‖Z n t ω‖ₑ) ^ 2) atTop ∂P := lintegral_mono_ae hlim
    _ ≤ liminf (fun n ↦ ∫⁻ ω, (⨆ t, ‖Z n t ω‖ₑ) ^ 2 ∂P) atTop := by
      refine lintegral_liminf_le' fun n ↦ AEMeasurable.pow_const ?_ 2
      exact (hZ n).1.aemeasurable_iSup_eNorm_of_isRightContinuous (hZ n).2
    _ ≤ _ := liminf_le_of_frequently_le' (.of_forall hbound)

/-- **A square-integrable bound up to a stopping time.** Let `M` and `‖M‖² - A` be local
martingales, where `M` is strongly progressive with a square-integrable initial value, `M` and `A`
have almost surely right-continuous paths, and `A ⊥ ≥ 0` almost surely. If almost surely `A t ≤ C`
for all times `t ≤ τ`, for a stopping time `τ`, then a square-integrable random variable almost
surely bounds `‖M t‖` for all times `t ≤ τ` simultaneously. -/
theorem Locally.exists_memLp_two_forall_norm_le
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P) (hprog : IsStronglyProgressive 𝓕 M)
    (hMc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω))
    (hMA : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) P)
    (hAc : ∀ᵐ ω ∂P, IsRightContinuous (A · ω)) (hA0 : ∀ᵐ ω ∂P, 0 ≤ A ⊥ ω)
    (h0 : MemLp (M ⊥) 2 P) (hτ : IsStoppingTime 𝓕 τ) {C : ℝ≥0}
    (hC : ∀ᵐ ω ∂P, ∀ t : ι, t ≤ τ ω → A t ω ≤ C) :
    ∃ g : Ω → ℝ, MemLp g 2 P ∧ ∀ᵐ ω ∂P, ∀ t : ι, t ≤ τ ω → ‖M t ω‖ ≤ g ω := by
  let G (ω : Ω) : ℝ≥0∞ := ⨆ t, ‖stoppedProcess M τ t ω‖ₑ
  have hGm : AEMeasurable G P :=
    aemeasurable_iSup_of_forall_biSup_le fun T ↦ aemeasurable_iSup_le_eNorm
      (fun t _ ↦ (((hprog.stoppedProcess hτ).stronglyAdapted t).mono
        (𝓕.le t)).aestronglyMeasurable.eNorm) (hMc.mono fun ω h t _ ↦ h.stoppedProcess t)
  have hG : ∫⁻ ω, G ω ^ 2 ∂P < ∞ := by
    refine (hM.lintegral_iSup_eNorm_sq_le_of_le hprog hMc hMA hAc hA0 hτ hC).trans_lt ?_
    exact ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.2
      ⟨h0.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top.1 h0,
        ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top P _)⟩)
  have hfin : ∀ᵐ ω ∂P, G ω < ∞ :=
    (ae_lt_top' (hGm.pow_const _) hG.ne).mono fun ω h ↦ by simpa using h
  refine ⟨fun ω ↦ (G ω).toReal, ?_, hfin.mono fun ω h t ht ↦ ?_⟩
  · refine hGm.ennreal_toReal.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top.2 ?_
    rwa [lintegral_congr_ae (hfin.mono fun ω h ↦ by rw [Real.eNorm_toReal h.ne])]
  · rw [← toReal_eNorm, ← stoppedProcess_eq_of_le (u := M) ht]
    exact ENNReal.toReal_mono h.ne (le_iSup (fun t ↦ ‖stoppedProcess M τ t ω‖ₑ) t)

end ProbabilityTheory
