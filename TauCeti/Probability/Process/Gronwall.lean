/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.TimeMeasure
import TauCeti.Analysis.Normed.Group.ENorm
import TauCeti.Analysis.ODE.Gronwall.Integrable

/-!
# Grönwall inequalities for time measure

The three Grönwall bounds for `TauCeti.Probability.timeMeasure` are stated for lower integrals
so that measurability of the data is not a separate hypothesis. The first
one is for monotone functions and applies to second moments of stochastic integrals. The next two
are for a single path of a process with an absolutely continuous part, and do not assume finiteness.

The final result gives Bochner integrability of a measurable drift of linear growth along a
solution path with continuous forcing, allowing the drift integral to be split.

## Main results

* `MonotoneOn.le_mul_exp_of_le_add_mul_lintegral_timeMeasure`: if `E` is monotone on `[0, T]` and
  finite at `T`, and `E t ≤ A + C ∫₀ᵗ E s ds` for `t ≤ T`, then `E T ≤ A exp (C T)`.
* `TauCeti.Probability.eNorm_le_add_mul_lintegral_timeMeasure`: if `z t = ∫₀ᵗ β s ds + j t` with
  `‖β‖ ≤ a + L ‖z‖`, then `‖z t‖` is bounded in terms of `a` and `‖j‖`.
* `TauCeti.Probability.eNorm_le_mul_iSup_eNorm_timeMeasure`: under the same assumptions on `[0, T]`,
  `‖z t‖ ≤ (1 + exp (L T) L T) sup_(s ≤ T) ‖j s‖ + exp (L T) a T` for all `t ≤ T`.
* `TauCeti.Probability.integrable_comp_timeMeasure_of_eq_integral_add`: a measurable drift
  of linear growth is integrable along a solution path with continuous forcing.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §5.2.B, Problem 2.7.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-- **Grönwall's inequality for monotone functions.** If `E` is monotone on `[0, T]` and finite at
`T`, and `E t ≤ A + C ∫_(0,t] E ds` for all `t ≤ T`, then `E T ≤ A exp (C T)`. -/
theorem _root_.MonotoneOn.le_mul_exp_of_le_add_mul_lintegral_timeMeasure {E : ℝ≥0 → ℝ≥0∞} {T : ℝ≥0}
    (hE : MonotoneOn E (Iic T)) {C : ℝ≥0} {A : ℝ≥0∞} (hT : E T ≠ ∞)
    (h : ∀ t ≤ T, E t ≤ A + C * ∫⁻ s, E s ∂timeMeasure t) :
    E T ≤ A * ENNReal.ofReal (Real.exp (C * T)) := by
  rcases eq_or_ne A ∞ with rfl | hA
  · simp [Real.exp_pos]
  have hfin {s : ℝ≥0} (hs : s ≤ T) : E s ≠ ∞ := ne_top_of_le_ne_top hT (hE hs self_mem_Iic hs)
  have hu : IntegrableOn (fun r : ℝ ↦ (E r.toNNReal).toReal) (Icc 0 (T : ℝ)) :=
    MonotoneOn.integrableOn_isCompact isCompact_Icc fun a ha b hb hab ↦
      ENNReal.toReal_mono (hfin (Real.toNNReal_le_iff_le_coe.2 hb.2))
        (hE (Real.toNNReal_le_iff_le_coe.2 ha.2) (Real.toNNReal_le_iff_le_coe.2 hb.2)
          (Real.toNNReal_le_toNNReal hab))
  have hle (r : ℝ) (hr : r ∈ Icc 0 (T : ℝ)) : (E r.toNNReal).toReal ≤
      A.toReal + C * ∫ s in (0 : ℝ)..r, (E s.toNNReal).toReal := by
    have hrT : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hr.2
    have hlt : ∀ᵐ s ∂timeMeasure r.toNNReal, E s < ∞ :=
      (ae_mem_Ioc_timeMeasure _).mono fun s hs ↦ (hfin (hs.2.trans hrT)).lt_top
    have hint : C * ∫⁻ s, E s ∂timeMeasure r.toNNReal ≠ ∞ := by
      refine ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ne_top_of_le_ne_top (b := ∫⁻ _, E T ∂timeMeasure r.toNNReal) ?_
          (lintegral_mono_ae ((ae_mem_Ioc_timeMeasure _).mono fun s hs ↦
            hE (hs.2.trans hrT) self_mem_Iic (hs.2.trans hrT))))
      simpa using ENNReal.mul_ne_top hT ENNReal.coe_ne_top
    have hm : AEMeasurable E (timeMeasure r.toNNReal) := by
      rw [timeMeasure_eq_nnvolume_restrict]
      exact aemeasurable_restrict_of_monotoneOn measurableSet_Ioc
        (hE.mono fun s hs ↦ hs.2.trans hrT)
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hA, hint⟩) (h _ hrT)
    rwa [ENNReal.toReal_add hA hint, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ← integral_toReal hm hlt, integral_timeMeasure,
      Real.coe_toNNReal r hr.1] at this
  have hT' : (T : ℝ) ∈ Icc 0 (T : ℝ) := ⟨T.coe_nonneg, le_rfl⟩
  have := le_mul_exp_of_le_add_mul_integral hu C.coe_nonneg
    (ae_restrict_of_forall_mem measurableSet_Icc hle) hT' (hle T hT')
  rw [Real.toNNReal_coe, sub_zero] at this
  rw [← ENNReal.ofReal_toReal hT, ← ENNReal.ofReal_toReal hA,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal this

/-- **Grönwall's inequality with a forcing term.** If
`z s = ∫₀ˢ β r dr + j s` for all `s ≤ t`, with `‖β‖ ≤ a + L ‖z‖` almost everywhere on `(0, t]`, then
`‖z t‖ ≤ ‖j t‖ + exp (L t) (a t + L ∫₀ᵗ ‖j‖)`. No regularity of `j` is needed, and `β` is not
assumed integrable. -/
theorem eNorm_le_add_mul_lintegral_timeMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z j β : ℝ≥0 → E} {a L t : ℝ≥0}
    (heq : ∀ s ≤ t, z s = (∫ r, β r ∂timeMeasure s) + j s)
    (hβ : ∀ᵐ s ∂timeMeasure t, ‖β s‖ ≤ a + L * ‖z s‖) :
    ‖z t‖ₑ ≤ ‖j t‖ₑ +
      ENNReal.ofReal (Real.exp (L * t)) * (a * t + L * ∫⁻ s, ‖j s‖ₑ ∂timeMeasure t) := by
  by_cases hi : Integrable β (timeMeasure t)
  swap
  · rw [heq t le_rfl, integral_undef hi, zero_add]
    exact le_self_add
  set c := a * t + L * ∫⁻ s, ‖j s‖ₑ ∂timeMeasure t with hc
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
      ofReal_integral_norm_eq_lintegral_eNorm hBi, ofReal_norm, hc, add_assoc, ← mul_add]
    calc ‖B s‖ₑ ≤ ∫⁻ r, (a + L * (‖j r‖ₑ + ‖B r‖ₑ)) ∂timeMeasure s := by
          rw [hBeq hs]
          refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
          filter_upwards [ae_mono (timeMeasure_mono hs) hβ, ae_mem_Ioc_timeMeasure s] with r hr hrs
          refine le_trans ?_ (add_le_add_right (mul_le_mul_right (eNorm_add_le _ _) _) _)
          rw [← hzB (hrs.2.trans hs)]
          exact eNorm_le_add_mul_eNorm hr
      _ = a * s + L * (∫⁻ r, ‖j r‖ₑ ∂timeMeasure s + ∫⁻ r, ‖B r‖ₑ ∂timeMeasure s) := by
          rw [lintegral_add_left measurable_const, lintegral_const, timeMeasure_univ,
            lintegral_const_mul' _ _ ENNReal.coe_ne_top,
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

/-- **Grönwall's inequality for a bounded forcing term.** If
`z s = ∫₀ˢ β r dr + j s` for all `s ≤ T`, with `‖β‖ ≤ a + L ‖z‖` almost everywhere on `(0, T]`, then
`‖z t‖ ≤ (1 + exp (L T) L T) sup_(s ≤ T) ‖j s‖ + exp (L T) a T` for all `t ≤ T`. The supremum may be
infinite. -/
theorem eNorm_le_mul_iSup_eNorm_timeMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z j β : ℝ≥0 → E} {a L T : ℝ≥0}
    (heq : ∀ s ≤ T, z s = (∫ r, β r ∂timeMeasure s) + j s)
    (hβ : ∀ᵐ s ∂timeMeasure T, ‖β s‖ ≤ a + L * ‖z s‖) {t : ℝ≥0} (ht : t ≤ T) :
    ‖z t‖ₑ ≤ (1 + ENNReal.ofReal (Real.exp (L * T)) * (L * T)) * (⨆ s ≤ T, ‖j s‖ₑ) +
      ENNReal.ofReal (Real.exp (L * T)) * (a * T) := by
  set M := ⨆ s ≤ T, ‖j s‖ₑ
  have hM {s : ℝ≥0} (hs : s ≤ T) : ‖j s‖ₑ ≤ M := le_iSup₂ (f := fun s (_ : s ≤ T) ↦ ‖j s‖ₑ) s hs
  have hint : ∫⁻ s, ‖j s‖ₑ ∂timeMeasure t ≤ M * T :=
    calc _ ≤ ∫⁻ _, M ∂timeMeasure t :=
          lintegral_mono_ae ((ae_mem_Ioc_timeMeasure t).mono fun s hs ↦ hM (hs.2.trans ht))
      _ ≤ M * T := by
          rw [lintegral_const, timeMeasure_univ]
          gcongr
  calc ‖z t‖ₑ ≤ ‖j t‖ₑ +
        ENNReal.ofReal (Real.exp (L * t)) * (a * t + L * ∫⁻ s, ‖j s‖ₑ ∂timeMeasure t) :=
        eNorm_le_add_mul_lintegral_timeMeasure (fun s hs ↦ heq s (hs.trans ht))
          (ae_mono (timeMeasure_mono ht) hβ)
    _ ≤ M + ENNReal.ofReal (Real.exp (L * T)) * (a * T + L * (M * T)) := by
        gcongr
        exact hM ht
    _ = _ := by ring

/-- A solution path `x t = x₀ + ∫₀ᵗ f (x s) ds + j t` with continuous `j` and a measurable drift
coefficient of linear growth has an integrable drift. -/
theorem integrable_comp_timeMeasure_of_eq_integral_add {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {f : E → E} {x j : ℝ≥0 → E} {x₀ c : E}
    {a L T : ℝ≥0} (hf : Measurable f)
    (hgrow : ∀ y, ‖f y‖ ≤ a + L * ‖y - c‖) (hj : ContinuousOn j (Iic T))
    (hx : ∀ t ≤ T, x t = x₀ + (∫ s, f (x s) ∂timeMeasure t) + j t) :
    Integrable (fun s ↦ f (x s)) (timeMeasure T) := by
  -- The path is measurable, because every cumulative integral is.
  have hF := measurable_integral_timeMeasure fun s ↦ f (x s)
  have hjm : AEMeasurable j (timeMeasure T) := by
    rw [timeMeasure_eq_nnvolume_restrict]
    exact (hj.mono Ioc_subset_Iic_self).aemeasurable measurableSet_Ioc
  have hxm : AEMeasurable x (timeMeasure T) :=
    ((hF.const_add x₀).aemeasurable.add hjm).congr
      ((ae_mem_Ioc_timeMeasure T).mono fun t ht ↦ (hx t ht.2).symm)
  -- By Grönwall's inequality it is bounded.
  let k := fun t ↦ x₀ - c + j t
  have hk : ContinuousOn k (Iic T) := continuousOn_const.add hj
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    (hk.mono Icc_subset_Iic_self)
  have hsup : ⨆ s ≤ T, ‖k s‖ₑ ≤ ENNReal.ofReal M := iSup₂_le fun s hs ↦ by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hM s ⟨zero_le, hs⟩)
  have hb (t : ℝ≥0) (ht : t ≤ T) := eNorm_le_mul_iSup_eNorm_timeMeasure (j := k)
    (z := fun s ↦ x s - c) (β := fun s ↦ f (x s)) (fun s hs ↦ by dsimp [k]; rw [hx s hs]; abel)
    (.of_forall fun s ↦ hgrow (x s)) ht
  set B := (1 + ENNReal.ofReal (Real.exp (L * T)) * (L * T)) * (⨆ s ≤ T, ‖k s‖ₑ) +
    ENNReal.ofReal (Real.exp (L * T)) * (a * T)
  have hB : B ≠ ∞ := by
    have := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsup
    finiteness
  refine .of_bound (hf.comp_aemeasurable hxm).aestronglyMeasurable (a + L * B.toReal) ?_
  filter_upwards [ae_mem_Ioc_timeMeasure T] with t ht
  refine (hgrow (x t)).trans ?_
  gcongr
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono hB (hb t ht.2)

end TauCeti.Probability
