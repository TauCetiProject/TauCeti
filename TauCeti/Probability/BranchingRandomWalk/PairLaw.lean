/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BranchingRandomWalk.Intensity
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# A family and its selected child on the spine

At a spine vertex we bias the law of a family by its total normalized weight and pick a
child in proportion to its individual weight. The joint law `pairLaw` implements both
operations in one density, avoiding division by the mass of an empty family. It retains
the slot index even when several children share a displacement.

* `pairLaw_map_fst` gives the law of the whole family at a spine vertex.
* `measurePreserving_pairLaw_stepLaw` identifies the displacement of the selected child
  with a step of the tilted walk.
* `integral_log_slotWeight_pairLaw` and `integral_log_slotWeight_pairLaw_eq_integral_tsum`
  compute the drift of the log weight in terms of the tilted walk and the original family.
* `integrable_posLog_familyWeight_pairLaw_iff` transfers the logarithmic moment test.

The construction follows R. Lyons, *A Simple Path to Biggins' Martingale Convergence*,
pp. 3–4, and B. Mallein, *Extrêmes des processus branchants spatiaux*, Theorem 2.5.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.BranchingRandomWalk

variable (L : Measure Family)

/-- Normalized weight of slot `i`, with zero contribution from absent children. -/
noncomputable def slotWeight (t : ℝ) (f : Family) (i : ℕ) : ℝ≥0∞ :=
  (f i).elim 0 (weight L t 1)

/-- The total normalized weight of one family, allowing infinite mass. -/
noncomputable def familyWeight (t : ℝ) (f : Family) : ℝ≥0∞ :=
  ∑' i, slotWeight L t f i

/-- Joint law of a family and the slot continuing the spine, normalized at admissible
parameters. The reference law counts each slot once, independently of its label. -/
noncomputable def pairLaw (t : ℝ) : Measure (Family × ℕ) :=
  (L.prod Measure.count).withDensity (fun p ↦ slotWeight L t p.1 p.2)

theorem slotWeight_def (t : ℝ) (f : Family) (i : ℕ) :
    slotWeight L t f i = (f i).elim 0 (weight L t 1) := (rfl)

theorem familyWeight_def (t : ℝ) (f : Family) :
    familyWeight L t f = ∑' i, slotWeight L t f i := (rfl)

theorem pairLaw_def (t : ℝ) :
    pairLaw L t = (L.prod Measure.count).withDensity (fun p ↦ slotWeight L t p.1 p.2) := (rfl)

variable {L}

@[fun_prop]
theorem measurable_slotWeight (t : ℝ) :
    Measurable fun p : Family × ℕ ↦ slotWeight L t p.1 p.2 := by
  refine measurable_from_prod_countable_left fun i ↦ ?_
  simp only [slotWeight_def]
  exact (Option.measurable_elim 0 (measurable_weight t 1)).comp (measurable_pi_apply i)

@[fun_prop]
theorem measurable_familyWeight (t : ℝ) : Measurable (familyWeight L t) := by
  simp only [funext (familyWeight_def L t)]
  exact Measurable.tsum fun i ↦ (measurable_slotWeight t).comp
    (measurable_id.prodMk (measurable_const (a := i)))

/-- Integration under the joint bias sums over slots inside the family expectation. -/
theorem lintegral_pairLaw (t : ℝ) {g : Family × ℕ → ℝ≥0∞}
    (hg : AEMeasurable g (pairLaw L t)) :
    ∫⁻ p, g p ∂pairLaw L t = ∫⁻ f, ∑' i, slotWeight L t f i * g (f, i) ∂L := by
  rw [pairLaw_def] at hg ⊢
  have hw := (measurable_slotWeight (L := L) t).aemeasurable (μ := L.prod Measure.count)
  rw [lintegral_withDensity_eq_lintegral_mul₀' hw hg]
  simp only [Pi.mul_apply]
  rw [lintegral_prod _ (hw.mul_of_withDensity hg)]
  simp only [lintegral_count]

/-- The family on the spine has density equal to its total normalized weight. -/
theorem pairLaw_map_fst (t : ℝ) :
    (pairLaw L t).map Prod.fst = L.withDensity (familyWeight L t) := by
  ext s hs
  rw [← lintegral_indicator_one hs, lintegral_map (measurable_one.indicator hs) measurable_fst,
    lintegral_pairLaw t (g := fun p ↦ s.indicator 1 p.1) (by fun_prop),
    withDensity_apply _ hs, ← lintegral_indicator hs]
  congr 1 with f
  by_cases hf : f ∈ s <;> simp [hf, familyWeight_def]

/-- The selected slot is occupied almost surely, so a default displacement is immaterial. -/
theorem ae_slot_ne_none_pairLaw (t : ℝ) : ∀ᵐ p ∂pairLaw L t, p.1 p.2 ≠ none := by
  rw [pairLaw_def, ae_withDensity_iff (measurable_slotWeight t)]
  exact ae_of_all _ fun p hp h ↦ hp (by simp [slotWeight_def, h])

/-- The displacement selected by the joint bias has the tilted step law. -/
theorem measurePreserving_pairLaw_stepLaw (t : ℝ) :
    MeasurePreserving (fun p : Family × ℕ ↦ (p.1 p.2).getD 0) (pairLaw L t) (stepLaw L t) := by
  have hm : Measurable fun p : Family × ℕ ↦ (p.1 p.2).getD 0 :=
    measurable_from_prod_countable_left measurable_getD_slot
  refine ⟨hm, ?_⟩
  ext s hs
  rw [← lintegral_indicator_one hs, lintegral_map (measurable_one.indicator hs) hm,
    lintegral_pairLaw t (g := fun p ↦ s.indicator 1 ((p.1 p.2).getD 0))
      ((measurable_one.indicator hs).comp hm).aemeasurable,
    ← lintegral_indicator_one hs, lintegral_stepLaw t (measurable_one.indicator hs).aemeasurable]
  congr 1 with f
  refine tsum_congr fun i ↦ ?_
  cases h : f i <;> simp [slotWeight_def, h]

/-- The joint law has the same total mass as its displacement marginal. -/
theorem pairLaw_univ (t : ℝ) : pairLaw L t univ = stepLaw L t univ :=
  (measurePreserving_pairLaw_stepLaw t).measure_preimage MeasurableSet.univ.nullMeasurableSet

instance isZeroOrProbabilityMeasure_pairLaw (t : ℝ) :
    IsZeroOrProbabilityMeasure (pairLaw L t) := by
  rw [isZeroOrProbabilityMeasure_iff, pairLaw_univ, ← isZeroOrProbabilityMeasure_iff]
  infer_instance

/-- At admissible parameters the joint bias is a probability law. -/
theorem isProbabilityMeasure_pairLaw {t : ℝ} (ht : Admissible L t) :
    IsProbabilityMeasure (pairLaw L t) := by
  have := isProbabilityMeasure_stepLaw ht
  rw [isProbabilityMeasure_iff, pairLaw_univ, measure_univ]

/-- Outside the admissible range the joint bias vanishes. -/
theorem pairLaw_eq_zero_iff {t : ℝ} : pairLaw L t = 0 ↔ ¬ Admissible L t := by
  constructor
  · intro h ht
    have := isProbabilityMeasure_pairLaw ht
    exact NeZero.ne _ h
  · intro ht
    rw [← Measure.measure_univ_eq_zero, pairLaw_univ, stepLaw_def]
    by_cases h : laplace L t = 0
    · simp [laplace_eq_zero_iff.mp h]
    · have hnot := mt (integrable_exp_neg_mul_iff (L := L) (t := t)).mp
        (fun hfin ↦ ht ((admissible_def L t).mpr ⟨h, hfin⟩))
      rw [tilted_of_not_integrable (f := fun x ↦ -t * x) hnot]
      simp

/-- The expected family weight is the total mass of the tilted law, hence one at
admissible parameters. -/
theorem lintegral_familyWeight (t : ℝ) :
    ∫⁻ f, familyWeight L t f ∂L = stepLaw L t univ := by
  have h := congrArg (fun μ : Measure Family ↦ μ univ) (pairLaw_map_fst (L := L) t)
  simpa only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
    pairLaw_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using h.symm

/-- Even for countably infinite families the total weight is almost surely finite. -/
theorem ae_familyWeight_lt_top (t : ℝ) : ∀ᵐ f ∂L, familyWeight L t f < ∞ :=
  ae_lt_top (measurable_familyWeight t) (by rw [lintegral_familyWeight]; exact measure_ne_top _ _)

/-! ### The one-family test -/

/-- The family part of the logarithmic moment test under the spine law is precisely
the weighted logarithmic moment under the original family law. -/
theorem integrable_posLog_familyWeight_pairLaw_iff (t : ℝ) :
    Integrable (fun p ↦ Real.posLog (familyWeight L t p.1).toReal) (pairLaw L t) ↔
      Integrable (fun f ↦ (familyWeight L t f).toReal *
        Real.posLog (familyWeight L t f).toReal) L := by
  have hm : Measurable fun f ↦ Real.posLog (familyWeight L t f).toReal :=
    Real.continuous_posLog.measurable.comp (measurable_familyWeight t).ennreal_toReal
  have hp : MeasurePreserving Prod.fst (pairLaw L t) (L.withDensity (familyWeight L t)) :=
    ⟨measurable_fst, pairLaw_map_fst t⟩
  exact (hp.integrable_comp hm.aestronglyMeasurable).trans
    (integrable_withDensity_iff_integrable_smul' (measurable_familyWeight t)
      (ae_familyWeight_lt_top t))

/-- Rescaling the family mass by a nonzero constant preserves the weighted logarithmic
moment test. For negative scales `Real.posLog` uses the absolute value. -/
theorem integrable_mul_posLog_familyWeight_const_mul_iff (t : ℝ) {c : ℝ} (hc : c ≠ 0) :
    Integrable (fun f ↦ c * (familyWeight L t f).toReal *
      Real.posLog (c * (familyWeight L t f).toReal)) L ↔
    Integrable (fun f ↦ (familyWeight L t f).toReal *
      Real.posLog (familyWeight L t f).toReal) L := by
  let Y := fun f ↦ (familyWeight L t f).toReal
  have hY : Integrable Y L := by
    refine integrable_toReal_of_lintegral_ne_top (measurable_familyWeight t).aemeasurable ?_
    rw [lintegral_familyWeight]
    exact measure_ne_top _ _
  have hdiff : Integrable (fun f ↦ Y f * (Real.posLog (c * Y f) - Real.posLog (Y f))) L := by
    refine (hY.mul_const (Real.posLog c + Real.posLog c⁻¹)).mono' ?_ ?_
    · have hm : Measurable Y := (measurable_familyWeight t).ennreal_toReal
      exact (hm.mul ((Real.continuous_posLog.measurable.comp (measurable_const.mul hm)).sub
        (Real.continuous_posLog.measurable.comp hm))).aestronglyMeasurable
    · refine ae_of_all _ fun f ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (Real.abs_posLog_mul_sub_posLog_le_posLog_add_posLog hc)
        ENNReal.toReal_nonneg
  simp only [mul_assoc, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc)]
  simpa only [Y, mul_sub, sub_add_cancel] using
    (integrable_add_iff_integrable_right' (g := fun f ↦ Y f * Real.posLog (Y f)) hdiff)

/-- Under the joint law the selected weight is the exponential of an affine function
of the tilted displacement. -/
theorem ae_log_slotWeight_pairLaw (t : ℝ) :
    ∀ᵐ p ∂pairLaw L t, Real.log (slotWeight L t p.1 p.2).toReal =
      -t * (p.1 p.2).getD 0 - logLaplace (intensity L) t := by
  by_cases ht : Admissible L t
  · filter_upwards [ae_slot_ne_none_pairLaw t] with p hp
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hp
    simp [slotWeight_def, hx, weight_eq_ofReal_exp ht, (Real.exp_pos _).le]
  · simp [pairLaw_eq_zero_iff.mpr ht]

/-- A finite tilted first moment suffices for integrability of the selected log weight. -/
theorem integrable_log_slotWeight_pairLaw {t : ℝ}
    (hx : Integrable (fun x ↦ x) (stepLaw L t)) :
    Integrable (fun p ↦ Real.log (slotWeight L t p.1 p.2).toReal) (pairLaw L t) := by
  have h := (hx.const_mul (-t)).sub (integrable_const (logLaplace (intensity L) t))
  exact ((measurePreserving_pairLaw_stepLaw t).integrable_comp_of_integrable h).congr
    ((ae_log_slotWeight_pairLaw t).mono fun _ hp ↦ hp.symm)

/-- Mean log weight along the spine, with the sign convention for leftmost positions.
This uses only the tilted moment at `t`, without differentiating a Laplace transform. -/
theorem integral_log_slotWeight_pairLaw {t : ℝ}
    (hx : Integrable (fun x ↦ x) (stepLaw L t)) :
    ∫ p, Real.log (slotWeight L t p.1 p.2).toReal ∂pairLaw L t =
      -t * (∫ x, x ∂stepLaw L t) - logLaplace (intensity L) t := by
  by_cases ht : Admissible L t
  swap
  · have hzero := pairLaw_eq_zero_iff.mpr ht
    have hstep := (measurePreserving_pairLaw_stepLaw (L := L) t).map_eq.symm
    rw [hzero, Measure.map_zero] at hstep
    rw [admissible_def, not_and_or, not_ne_iff, not_ne_iff] at ht
    rcases ht with h | h <;> simp [hzero, hstep, logLaplace_intensity, h]
  have := isProbabilityMeasure_stepLaw ht
  have hp := measurePreserving_pairLaw_stepLaw (L := L) t
  rw [integral_congr_ae (ae_log_slotWeight_pairLaw t),
    ← integral_map hp.measurable.aemeasurable
      (f := fun x ↦ -t * x - logLaplace (intensity L) t) (by fun_prop),
    hp.map_eq, integral_sub (hx.const_mul _) (integrable_const _), integral_const_mul]
  simp

/-- The selected logarithmic drift is also the original expectation of the sum
of individual weights times their logarithms. Absent slots contribute zero. -/
theorem integral_log_slotWeight_pairLaw_eq_integral_tsum {t : ℝ}
    (h : Integrable (fun p ↦ Real.log (slotWeight L t p.1 p.2).toReal) (pairLaw L t)) :
    ∫ p, Real.log (slotWeight L t p.1 p.2).toReal ∂pairLaw L t =
      ∫ f, ∑' i, (slotWeight L t f i).toReal * Real.log (slotWeight L t f i).toReal ∂L := by
  let g := fun x ↦ Real.log (weight L t 1 x).toReal
  have hp := measurePreserving_pairLaw_stepLaw (L := L) t
  have hg : Measurable g := (measurable_weight t 1).ennreal_toReal.log
  have heq : (fun p ↦ Real.log (slotWeight L t p.1 p.2).toReal) =ᵐ[pairLaw L t]
      g ∘ (fun p : Family × ℕ ↦ (p.1 p.2).getD 0) := by
    filter_upwards [ae_slot_ne_none_pairLaw t] with p hslot
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hslot
    simp [slotWeight_def, hx, g]
  have hi := (hp.integrable_comp hg.aestronglyMeasurable).mp (h.congr heq)
  calc
    _ = ∫ x, g x ∂stepLaw L t := by
      rw [integral_congr_ae heq, ← hp.map_eq, integral_map hp.measurable.aemeasurable
        hg.aestronglyMeasurable]
      rfl
    _ = _ := by
      rw [integral_stepLaw hi]
      congr 1 with f
      refine tsum_congr fun i ↦ ?_
      cases hfi : f i <;> simp [slotWeight_def, hfi, g]

/-- At a supercritical mean the selected log weight cannot vanish almost surely.
This excludes the degenerate walk in the zero-drift case of Biggins' theorem. -/
theorem not_ae_log_slotWeight_eq_zero {t : ℝ} (ht : Admissible L t)
    (hN : 1 < ∫⁻ f, (numChildren f : ℝ≥0∞) ∂L) :
    ¬ ∀ᵐ p ∂pairLaw L t, Real.log (slotWeight L t p.1 p.2).toReal = 0 := by
  intro h
  rw [pairLaw_def, ae_withDensity_iff (measurable_slotWeight t)] at h
  have hmass : (fun f ↦ (numChildren f : ℝ≥0∞)) =ᵐ[L] familyWeight L t := by
    filter_upwards [Measure.ae_ae_of_ae_prod h] with f hf
    rw [← childMeasure_univ, ← lintegral_one, lintegral_childMeasure, familyWeight_def]
    refine tsum_congr fun i ↦ ?_
    have hi := Measure.ae_count_iff.mp hf i
    cases hfi : f i with
    | none => simp [slotWeight_def, hfi]
    | some x =>
      have hw := (weight_pos ht.laplace_ne_top 1 x).ne'
      have hfin := weight_ne_top ht.laplace_ne_zero 1 x
      simp only [slotWeight_def, hfi, Option.elim_some] at hi ⊢
      have hone := Real.eq_one_of_pos_of_log_eq_zero (ENNReal.toReal_pos hw hfin) (hi hw)
      rw [← ENNReal.ofReal_toReal hfin, hone, ENNReal.ofReal_one]
  have := isProbabilityMeasure_stepLaw ht
  rw [lintegral_congr_ae hmass, lintegral_familyWeight, measure_univ] at hN
  exact lt_irrefl _ hN

end TauCeti.BranchingRandomWalk
