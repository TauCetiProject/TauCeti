/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.Levy.Basic
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Probability.CDF
import TauCeti.MeasureTheory.Measure.Interval
import TauCeti.Probability.BrownianMotion.NowhereDifferentiable
import TauCeti.Probability.BrownianMotion.Reflection
import TauCeti.Probability.BrownianMotion.Version
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Distributions.Levy.Cdf
import TauCeti.Probability.Distributions.Levy.Transforms
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.HittingTime.Countable

/-!
# One-dimensional Brownian level-hitting times and Laplace transforms

This file establishes open/closed half-line hit equivalence, level recurrence, finite exit from
proper subsets, and explicit hitting-time distributions and Laplace transforms directly on native
`ProbabilityTheory.IsBrownianReal` (unwrapping finite hitting times via `WithTop.untopA` without
filtration or completeness hypotheses). For `B` a real Brownian motion, `x : ℝ`, and
`τ_a := (fun ω ↦ Function.hittingAfter (fun t ↦ x + B t ω) {a} 0)`:
* `ProbabilityTheory.IsBrownianReal.hittingAfter_Ioi_ae_eq_Ici` and `hittingAfter_Iio_ae_eq_Iic`
  identify open and closed half-line hitting times almost surely; for a multiple `σ B`, unless
  `σ = a = 0`, this is `hittingAfter_const_mul_Ioi_ae_eq_Ici`, and
  `hittingAfter_const_mul_Ioi_ae_eq_singleton` identifies the hitting time of `(a, ∞)` by `σ B` with
  that of `{a / σ}` by `B`, for `σ ≠ 0` and `a ≥ 0`.
* `ProbabilityTheory.IsBrownianReal.measure_hittingAfter_singleton_le` gives
  `P {ω | τ_a ω ≤ t} = 2 * P {ω | |a - x| ≤ B t ω}` for `x ≠ a`, while
  `measureReal_hittingAfter_singleton_le` gives `erfc (|a - x| / √(2 * t))` for all `x, a : ℝ` and
  `t ≠ 0`; moreover `τ_a ω ≠ t` a.s. for `t ≠ 0` (`ae_hittingAfter_singleton_ne_coe`).
* `ProbabilityTheory.IsBrownianReal.measure_forall_le_ne_eq` is the probability that `B` avoids a
  level `c` up to time `t`, which is positive for `c ≠ 0` (`measure_forall_le_ne_pos`).
* `ProbabilityTheory.IsBrownianReal.ae_forall_frequently_eq_atTop`: almost surely, `B` takes every
  real value at arbitrarily large times. Hence `τ_a ω ≠ ⊤` a.s.
  (`ae_hittingAfter_singleton_ne_top`), and the exit from any `A ≠ univ` is finite a.s.
  (`ae_hittingAfter_compl_ne_top`).
* `ProbabilityTheory.IsBrownianReal.hasLaw_hittingAfter_singleton` establishes the Lévy law
  `levyMeasure 0 ((a - x) ^ 2)` for `x ≠ a` (`Measure.dirac 0` at `x = a` via
  `hasLaw_hittingAfter_singleton_self`), and `integral_exp_neg_mul_hittingAfter_singleton` proves
  the Laplace transform `exp (-√(2 * θ) * |a - x|)` for `θ ≥ 0`.

## References
* Ioannis Karatzas and Steven E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., §2.8.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology Pointwise

namespace TauCeti.Probability

private theorem hittingAfter_Ioi_ae_eq_Ici_of_pos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hWm : ∀ t, StronglyMeasurable (W t)) (hWc : ∀ ω, Continuous (W · ω)) {a : ℝ} (ha : 0 < a) :
    (fun ω ↦ Function.hittingAfter (W · ω) (Ioi a) 0) =ᵐ[P]
      fun ω ↦ Function.hittingAfter (W · ω) (Ici a) 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ₁ := fun ω ↦ Function.hittingAfter (W · ω) (Ici a) 0
  let τ₂ := fun ω ↦ Function.hittingAfter (W · ω) (Ioi a) 0
  have hτ₂_meas : Measurable τ₂ :=
    measurable_hittingAfter_of_isOpen_of_isRightContinuous (fun t ↦ (hWm t).measurable)
      (fun ω ↦ (hWc ω).isRightContinuous) isOpen_Ioi 0
  have hstep (t : ℝ≥0) : ∀ᵐ ω ∂P, τ₁ ω ≤ t → τ₂ ω ≤ t := by
    have hST : {ω | τ₂ ω ≤ t} ⊆ {ω | τ₁ ω ≤ t} :=
      fun ω hω ↦ (Function.hittingAfter_set_antitone (W · ω) 0 Ioi_subset_Ici_self).trans hω
    have hτ₁ : {ω | τ₁ ω ≤ t} = {ω | ∃ s ≤ t, a ≤ W s ω} := by
      ext ω; simp only [τ₁, mem_ofPred_eq]
      rw [isClosed_Ici.hittingAfter_le_iff_of_isRightContinuous (hWc ω).isRightContinuous]; simp
    have hle : P {ω | τ₁ ω ≤ t} ≤ P {ω | τ₂ ω ≤ t} := by
      rw [hτ₁, hW.measure_exists_le_ge t ha,
        hW.toIsPreBrownianReal.measure_eval_ge_eq_measure_eval_gt (.inr ha.ne'),
        ← hW.measure_exists_le_gt t ha.le]
      exact measure_mono fun ω ⟨s, hst, hs⟩ ↦
        (Function.hittingAfter_le_of_mem bot_le hs).trans (WithTop.coe_le_coe.mpr hst)
    exact ((ae_eq_of_subset_of_measure_ge hST hle (measurableSet_Iic.preimage
      hτ₂_meas).nullMeasurableSet (measure_ne_top P _)).mem_iff).mono fun _ ↦ Iff.mpr
  filter_upwards [ae_all_iff.mpr fun k ↦ hstep (TopologicalSpace.denseSeq ℝ≥0 k)] with ω hω
  refine le_antisymm (le_of_forall_gt fun b hb ↦ ?_)
    (Function.hittingAfter_set_antitone (W · ω) 0 Ioi_subset_Ici_self)
  obtain ⟨u, h₁u, hub⟩ := WithTop.lt_iff_exists_coe_btwn.mp hb
  obtain ⟨v, huv, hvb⟩ := WithTop.lt_iff_exists_coe_btwn.mp hub
  obtain ⟨k, hk₁, hk₂⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (WithTop.coe_lt_coe.mp huv))
  exact (hω k (h₁u.le.trans (WithTop.coe_le_coe.mpr hk₁.le))).trans_lt
    ((WithTop.coe_lt_coe.mpr hk₂).trans hvb)

end TauCeti.Probability

namespace ProbabilityTheory.IsBrownianReal

open TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- First entrance of a real Brownian motion from any starting time `u` into any closed set is
almost-everywhere measurable, without assuming completeness of the ambient measurable space. -/
theorem aemeasurable_hittingAfter_of_isClosed (hB : IsBrownianReal B P) {s : Set ℝ}
    (hs : IsClosed s) (u : ℝ≥0) : AEMeasurable (fun ω ↦ Function.hittingAfter (B · ω) s u) P :=
  MeasureTheory.aemeasurable_hittingAfter_of_isClosed
    (fun t ↦ (hB.integrable_eval t).aestronglyMeasurable) hB.cont hs u

/-- First entrance of a real Brownian motion from any starting time `u` into any open set is
almost-everywhere measurable, without assuming completeness of the ambient measurable space. -/
theorem aemeasurable_hittingAfter_of_isOpen (hB : IsBrownianReal B P) {s : Set ℝ} (hs : IsOpen s)
    (u : ℝ≥0) : AEMeasurable (fun ω ↦ Function.hittingAfter (B · ω) s u) P :=
  aemeasurable_hittingAfter_of_isOpen_of_isRightContinuous
    (fun t ↦ (hB.integrable_eval t).aemeasurable) (hB.cont.mono fun _ hω ↦ hω.isRightContinuous)
    hs u

/-- **Immediate upward level crossing**: for every real threshold `a`, a real Brownian motion
enters `(a, ∞)` at the same time it enters `[a, ∞)` almost surely. -/
theorem hittingAfter_Ioi_ae_eq_Ici (hB : IsBrownianReal B P) (a : ℝ) :
    (fun ω ↦ Function.hittingAfter (B · ω) (Ioi a) 0) =ᵐ[P]
      fun ω ↦ Function.hittingAfter (B · ω) (Ici a) 0 := by
  obtain ⟨W, hWm, hWc, hW0, hW, hWB⟩ := hB.exists_stronglyMeasurable_continuous_indist
  refine (hWB.symm.hittingAfter_ae_eq (Ioi a) 0).trans
    (Filter.EventuallyEq.trans ?_ (hWB.hittingAfter_ae_eq (Ici a) 0))
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · exact .of_forall fun ω ↦
      (le_antisymm (Function.hittingAfter_le_of_mem le_rfl (by simpa [hW0 ω] using ha))
        bot_le).trans (le_antisymm (Function.hittingAfter_le_of_mem le_rfl
          (by simpa [hW0 ω] using ha.le)) bot_le).symm
  · exact hW.hittingAfter_Ioi_zero_ae_eq_zero.mono fun ω hω ↦ hω.trans
      (le_antisymm (Function.hittingAfter_le_of_mem le_rfl (by simp [hW0 ω])) bot_le).symm
  · exact hittingAfter_Ioi_ae_eq_Ici_of_pos hW hWm hWc ha

/-- **Immediate downward level crossing**: for every real threshold `a`, a real Brownian motion
enters `(-∞, a)` at the same time it enters `(-∞, a]` almost surely. -/
theorem hittingAfter_Iio_ae_eq_Iic (hB : IsBrownianReal B P) (a : ℝ) :
    (fun ω ↦ Function.hittingAfter (B · ω) (Iio a) 0) =ᵐ[P]
      fun ω ↦ Function.hittingAfter (B · ω) (Iic a) 0 := by
  simpa only [hittingAfter_neg, Set.neg_preimage, Set.neg_Ioi, Set.neg_Ici, neg_neg] using
    hB.neg.hittingAfter_Ioi_ae_eq_Ici (-a)

/-- When the Brownian path starts at `x`, its hitting time of `{x}` is almost surely `0`. -/
theorem hittingAfter_singleton_self_ae_eq_zero (hB : IsBrownianReal B P) (x : ℝ) :
    (fun ω ↦ Function.hittingAfter (fun t ↦ x + B t ω) {x} 0) =ᵐ[P] 0 := by
  obtain ⟨W, _, _, hW0, _, hWB⟩ := hB.exists_stronglyMeasurable_continuous_indist
  exact ((hWB.symm.fun_comp (x + ·)).hittingAfter_ae_eq {x} 0).trans (.of_forall fun ω ↦
    le_antisymm (Function.hittingAfter_le_of_mem le_rfl (by simp [hW0 ω])) bot_le)

/-- For `x ≤ a`, the hitting time of `{a}` by `x + B` agrees almost surely with `[a, ∞)`. -/
theorem hittingAfter_singleton_ae_eq_Ici (hB : IsBrownianReal B P) {x a : ℝ} (hxa : x ≤ a) :
    (fun ω ↦ Function.hittingAfter (fun t ↦ x + B t ω) {a} 0) =ᵐ[P]
      (fun ω ↦ Function.hittingAfter (fun t ↦ x + B t ω) (Ici a) 0) := by
  obtain ⟨W, _, hWc, hW0, _, hWB⟩ := hB.exists_stronglyMeasurable_continuous_indist
  have hW_eq := funext fun ω ↦ ((continuous_const_add x).comp (hWc ω)).hittingAfter_singleton_eq_Ici
    (X := fun t ω ↦ x + W t ω) (a := 0) (C := a) (by simpa [hW0 ω] using hxa)
  exact ((hWB.symm.fun_comp (x + ·)).hittingAfter_ae_eq {a} 0).trans
    (hW_eq ▸ (hWB.fun_comp (x + ·)).hittingAfter_ae_eq (Ici a) 0)

/-- For `a ≤ x`, the hitting time of `{a}` by `x + B` agrees almost surely with `(-∞, a]`. -/
theorem hittingAfter_singleton_ae_eq_Iic (hB : IsBrownianReal B P) {x a : ℝ} (hax : a ≤ x) :
    (fun ω ↦ Function.hittingAfter (fun t ↦ x + B t ω) {a} 0) =ᵐ[P]
      (fun ω ↦ Function.hittingAfter (fun t ↦ x + B t ω) (Iic a) 0) := by
  simpa only [hittingAfter_neg_const_add_neg, Set.neg_preimage, Set.neg_singleton,
    Set.neg_Ici, neg_neg] using hB.neg.hittingAfter_singleton_ae_eq_Ici (neg_le_neg hax)

/-- **Immediate upward level crossing for a multiple of Brownian motion**: `σ B` enters `(a, ∞)` at
the same time it enters `[a, ∞)` almost surely. The case `σ = a = 0` is excluded: the zero path
enters `[0, ∞)` at time `0` and never enters `(0, ∞)`. -/
theorem hittingAfter_const_mul_Ioi_ae_eq_Ici (hB : IsBrownianReal B P) {σ a : ℝ}
    (h : σ ≠ 0 ∨ a ≠ 0) :
    (fun ω ↦ Function.hittingAfter (fun t ↦ σ * B t ω) (Ioi a) 0) =ᵐ[P]
      fun ω ↦ Function.hittingAfter (fun t ↦ σ * B t ω) (Ici a) 0 := by
  rw [hittingAfter_comp B (σ * ·), hittingAfter_comp B (σ * ·)]
  rcases lt_trichotomy σ 0 with hσ | rfl | hσ
  · simpa only [preimage_const_mul_Ioi_of_neg _ hσ, preimage_const_mul_Ici_of_neg _ hσ] using
      hB.hittingAfter_Iio_ae_eq_Iic (a / σ)
  · have hset : (fun x : ℝ ↦ 0 * x) ⁻¹' Ioi a = (fun x : ℝ ↦ 0 * x) ⁻¹' Ici a := by
      ext x
      simp [(h.resolve_left (by simp)).le_iff_lt]
    rw [hset]
  · simpa only [preimage_const_mul_Ioi₀ _ hσ, preimage_const_mul_Ici₀ _ hσ] using
      hB.hittingAfter_Ioi_ae_eq_Ici (a / σ)

/-- For `σ ≠ 0` and `a ≥ 0`, the hitting time of `(a, ∞)` by `σ B` agrees almost surely with the
hitting time of the point `a / σ` by `B`. For `a < 0` the first time is `0` and the second is not,
since `B` starts at `0`. -/
theorem hittingAfter_const_mul_Ioi_ae_eq_singleton (hB : IsBrownianReal B P) {σ a : ℝ}
    (hσ : σ ≠ 0) (ha : 0 ≤ a) :
    (fun ω ↦ Function.hittingAfter (fun t ↦ σ * B t ω) (Ioi a) 0) =ᵐ[P]
      fun ω ↦ Function.hittingAfter (B · ω) {a / σ} 0 := by
  refine (hB.hittingAfter_const_mul_Ioi_ae_eq_Ici (.inl hσ)).trans ?_
  rw [hittingAfter_comp B (σ * ·)]
  rcases hσ.lt_or_gt with hσ | hσ
  · simpa only [preimage_const_mul_Ici_of_neg _ hσ, zero_add] using
      (hB.hittingAfter_singleton_ae_eq_Iic (x := 0) (div_nonpos_of_nonneg_of_nonpos ha hσ.le)).symm
  · simpa only [preimage_const_mul_Ici₀ _ hσ, zero_add] using
      (hB.hittingAfter_singleton_ae_eq_Ici (x := 0) (div_nonneg ha hσ.le)).symm

/-- **Reflection formula for the Brownian level-hitting time**: for `x ≠ a` and `t ≥ 0`
(including `t = 0`, where both sides vanish), the probability that `x + B` hits `a` by time `t`
equals `2 * P {ω | |a - x| ≤ B t ω}`. -/
theorem measure_hittingAfter_singleton_le (hB : IsBrownianReal B P) {x a : ℝ} (hx : x ≠ a)
    (t : ℝ≥0) : P {ω | Function.hittingAfter (fun s ↦ x + B s ω) {a} 0 ≤ t} =
      2 * P {ω | |a - x| ≤ B t ω} := by
  have hhit : P {ω | Function.hittingAfter (fun s ↦ x + B s ω) {a} 0 ≤ t} =
      P {ω | ∃ s ≤ t, B s ω = a - x} := by
    refine measure_congr (eventuallyEqSet_iff.mpr ?_)
    filter_upwards [hB.cont] with ω hc
    rw [isClosed_singleton.hittingAfter_le_iff_of_isRightContinuous (X := fun s ω ↦ x + B s ω)
      (hc.const_add x).isRightContinuous]
    simp [eq_sub_iff_add_eq']
  rw [hhit, hB.measure_exists_le_eq,
    Measure.measure_setOf_le_abs _ (abs_pos.2 (sub_ne_zero.2 hx.symm)),
    (hB.hasLaw_eval t).measure_eq (p := (|a - x| ≤ ·)) measurableSet_Ici, Ici_def]

/-- Real-valued complementary-error-function formula for the Brownian level-hitting cumulative
distribution function at positive time `t ≠ 0` for all `x, a : ℝ`. -/
theorem measureReal_hittingAfter_singleton_le (hB : IsBrownianReal B P) (x a : ℝ) {t : ℝ≥0}
    (ht : t ≠ 0) : P.real {ω | Function.hittingAfter (fun s ↦ x + B s ω) {a} 0 ≤ t} =
      TauCeti.Real.erfc (|a - x| / √(2 * (t : ℝ))) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  rcases eq_or_ne x a with rfl | hx
  · have huniv : ({ω | Function.hittingAfter (fun s ↦ x + B s ω) {x} 0 ≤ t} : Set Ω) =ᵐ[P] univ :=
      eventuallyEqSet_univ.mpr ((hB.hittingAfter_singleton_self_ae_eq_zero x).mono fun _ hω ↦
        (hω.trans rfl).trans_le (bot_le : (0 : WithTop ℝ≥0) ≤ t))
    rw [measureReal_congr huniv]; simp [TauCeti.Real.erfc_zero]
  · rw [measureReal_def, hB.measure_hittingAfter_singleton_le hx t,
      hB.toIsPreBrownianReal.measure_eval_ge_eq_measure_eval_gt (.inl ht),
      (hB.hasLaw_eval t).measure_eq (p := (|a - x| < ·)) measurableSet_Ioi, Ioi_def,
      ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← measureReal_def,
      measureReal_Ioi_gaussianReal 0 ht |a - x|, sub_zero]; ring

/-- **Avoiding a level.** A real Brownian motion does not take the value `c` by time `t` with the
probability that a centred Gaussian variable of variance `t` has absolute value less than `|c|`. -/
theorem measure_forall_le_ne_eq (hB : IsBrownianReal B P) (t : ℝ≥0) (c : ℝ) :
    P {ω | ∀ s ≤ t, B s ω ≠ c} = gaussianReal 0 t {z | |z| < |c|} := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  -- The level is hit by time `t` exactly when its hitting time, a random variable, is at most `t`.
  have hhit : NullMeasurableSet {ω | ∃ s ≤ t, B s ω = c} P := by
    have hτ := hB.aemeasurable_hittingAfter_of_isClosed (s := {c}) isClosed_singleton 0
    refine (hτ.nullMeasurable (measurableSet_Iic (a := (t : WithTop ℝ≥0)))).congr
      (eventuallyEqSet_iff.2 ?_)
    filter_upwards [hB.cont] with ω hc
    rw [mem_preimage, mem_Iic, isClosed_singleton.hittingAfter_le_iff_of_isRightContinuous (X := B)
      hc.isRightContinuous]
    simp
  have hcompl : {ω | ∀ s ≤ t, B s ω ≠ c} = {ω | ∃ s ≤ t, B s ω = c}ᶜ := by ext; simp
  have hcompl' : {z : ℝ | |z| < |c|} = {z | |c| ≤ |z|}ᶜ := by ext; simp
  rw [hcompl, hcompl', prob_compl_eq_one_sub₀ hhit, hB.measure_exists_le_eq,
    prob_compl_eq_one_sub (measurableSet_le measurable_const continuous_abs.measurable)]

/-- With positive probability, a real Brownian motion does not take a given value `c ≠ 0` by
time `t`. -/
theorem measure_forall_le_ne_pos (hB : IsBrownianReal B P) (t : ℝ≥0) {c : ℝ} (hc : c ≠ 0) :
    0 < P {ω | ∀ s ≤ t, B s ω ≠ c} := by
  rw [hB.measure_forall_le_ne_eq]
  rcases eq_or_ne t 0 with rfl | ht
  · simp [hc]
  · refine pos_iff_ne_zero.2 fun h ↦ ?_
    exact (isOpen_lt continuous_abs continuous_const).measure_ne_zero volume
      ⟨0, by simpa using hc⟩ (gaussianReal_absolutelyContinuous' 0 ht h)

/-- **Recurrence of all levels.** Almost surely, a real Brownian motion takes every real value at
arbitrarily large times. The null set does not depend on the value. -/
theorem ae_forall_frequently_eq_atTop (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ c : ℝ, ∃ᶠ t : ℝ≥0 in atTop, B t ω = c := by
  filter_upwards [hB.cont, hB.ae_frequently_gt_atTop, hB.ae_frequently_lt_atTop] with ω hc hgt hlt c
  refine frequently_atTop.2 fun T ↦ ?_
  obtain ⟨u, hu, huc⟩ := frequently_atTop.1 (hgt c) T
  obtain ⟨v, hv, hvc⟩ := frequently_atTop.1 (hlt c) T
  exact isPreconnected_Ici.intermediate_value (mem_Ici.2 hv) (mem_Ici.2 hu) hc.continuousOn
    ⟨hvc.le, huc.le⟩

/-- **One-dimensional Brownian recurrence of levels**: starting from any `x : ℝ`, the path
`t ↦ x + B t ω` hits every real level `a` in finite time almost surely. -/
theorem ae_hittingAfter_singleton_ne_top (hB : IsBrownianReal B P) (x a : ℝ) :
    ∀ᵐ ω ∂P, Function.hittingAfter (fun t ↦ x + B t ω) {a} 0 ≠ ⊤ := by
  filter_upwards [hB.ae_forall_frequently_eq_atTop] with ω hω htop
  obtain ⟨t, ht⟩ := (hω (a - x)).exists
  exact Function.hittingAfter_eq_top_iff.1 htop t zero_le (by simp [ht])

/-- Starting from any `x : ℝ`, a one-dimensional Brownian path exits every proper subset `A ≠ univ`
(i.e. hits `Aᶜ`) in finite time almost surely. -/
theorem ae_hittingAfter_compl_ne_top (hB : IsBrownianReal B P) (x : ℝ) {A : Set ℝ} (hA : A ≠ univ) :
    ∀ᵐ ω ∂P, Function.hittingAfter (fun t ↦ x + B t ω) Aᶜ 0 ≠ ⊤ :=
  let ⟨y, hy⟩ := nonempty_compl.mpr hA
  (hB.ae_hittingAfter_singleton_ne_top x y).mono fun _ hω ↦
    ne_top_of_le_ne_top hω (Function.hittingAfter_set_antitone _ 0 (singleton_subset_iff.mpr hy))

/-- At a time `t ≠ 0`, the hitting time of `{a}` by `x + B` is almost surely not equal to `t`. At
`t = 0` it is, when `x = a`. -/
theorem ae_hittingAfter_singleton_ne_coe (hB : IsBrownianReal B P) (x a : ℝ) {t : ℝ≥0}
    (ht : t ≠ 0) :
    ∀ᵐ ω ∂P, Function.hittingAfter (fun s ↦ x + B s ω) {a} 0 ≠ t := by
  have := nullSingletonClass_gaussianReal (μ := 0) ht
  have hBt : ∀ᵐ ω ∂P, B t ω ≠ a - x :=
    ((hB.hasLaw_eval t).ae_iff (by fun_prop)).2 (Measure.ae_ne _ _)
  filter_upwards [hBt, hB.cont] with ω hne hc heq
  -- At its hitting time the path is at `a`, and `B t` does not charge the point `a - x`.
  have hmem := isClosed_singleton.hittingAfter_mem_set_of_isRightContinuous_of_ne_top
    (X := fun s ω ↦ x + B s ω) ((continuous_const_add x).comp hc).isRightContinuous
    (heq.trans_ne WithTop.coe_ne_top)
  rw [heq, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] at hmem
  exact hne (eq_sub_of_add_eq' hmem)

/-- When `x ≠ a`, the level-hitting time `(Function.hittingAfter (fun t ↦ x + B t ω) {a} 0).untopA`
of `x + B` has the Lévy law `levyMeasure 0 ((a - x) ^ 2)`. -/
theorem hasLaw_hittingAfter_singleton (hB : IsBrownianReal B P) {x a : ℝ} (hx : x ≠ a) :
    HasLaw (fun ω ↦ ((Function.hittingAfter (fun t ↦ x + B t ω) {a} 0).untopA : ℝ))
      (levyMeasure 0 ((a - x) ^ 2)) P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hc : 0 < (a - x) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx.symm)
  have := isProbabilityMeasure_levyMeasure hc 0
  let τ := fun ω ↦ Function.hittingAfter (fun t ↦ x + B t ω) {a} 0
  let X : Ω → ℝ := fun ω ↦ ((τ ω).untopA : ℝ)
  have hX_ae : AEMeasurable X P :=
    (NNReal.continuous_coe.measurable.comp
      (measurable_id (α := WithTop ℝ≥0)).untopA).comp_aemeasurable <|
        (hittingAfter_comp B (x + ·) {a} 0).symm.subst (motive := (AEMeasurable · P)) <|
          hB.aemeasurable_hittingAfter_of_isClosed
            (isClosed_singleton.preimage (continuous_const_add x)) 0
  refine ⟨hX_ae, ?_⟩
  have := (Measure.isProbabilityMeasure_map_iff hX_ae).mpr ‹IsProbabilityMeasure P›
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun u ↦ ?_)
  rw [cdf_eq_real, map_measureReal_apply_of_aemeasurable hX_ae measurableSet_Iic,
    cdf_levyMeasure_eq hc 0 u]
  have hae (t : ℝ≥0) : X ⁻¹' Iic (t : ℝ) =ᵐ[P] {ω | τ ω ≤ t} :=
    eventuallyEqSet_iff.mpr <| (hB.ae_hittingAfter_singleton_ne_top x a).mono fun ω hfin ↦ by
      simp [X, τ, WithTop.untopA_le_iff hfin]
  by_cases hu : u ≤ 0
  · rw [ite_eq_left hu]
    rcases hu.lt_or_eq with hlt | rfl
    · rw [eq_empty_of_forall_notMem (s := X ⁻¹' Iic u) fun ω hω ↦
        (hlt.trans_le (NNReal.coe_nonneg _)).not_ge hω, measureReal_empty]
    · rw [← NNReal.coe_zero, measureReal_congr (hae 0), measureReal_def,
        hB.measure_hittingAfter_singleton_le hx 0,
        (hB.hasLaw_eval 0).measure_eq (p := (|a - x| ≤ ·)) measurableSet_Ici]
      simp [(abs_pos.mpr (sub_ne_zero.mpr hx.symm)).not_ge]
  · rw [ite_eq_right hu]; lift u to ℝ≥0 using (not_le.mp hu).le with t
    rw [measureReal_congr (hae t),
      hB.measureReal_hittingAfter_singleton_le x a fun h0 ↦ hu (by simp [h0])]
    congr 1; rw [sub_zero, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- At `a = x`, the level-hitting time `(Function.hittingAfter (fun t ↦ x + B t ω) {x} 0).untopA`
has law `Measure.dirac 0`. -/
theorem hasLaw_hittingAfter_singleton_self (hB : IsBrownianReal B P) (x : ℝ) :
    HasLaw (fun ω ↦ ((Function.hittingAfter (fun t ↦ x + B t ω) {x} 0).untopA : ℝ))
      (Measure.dirac 0) P :=
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  hasLaw_dirac_of_ae_eq ((hB.hittingAfter_singleton_self_ae_eq_zero x).mono fun _ hω ↦ by simp [hω])

/-- **Laplace transform of the Brownian level-hitting time**: for all `x, a : ℝ` and `θ ≥ 0`
(including `θ = 0` and `x = a`), `∫ ω, exp (-θ * (τ_a ω).untopA) ∂P = exp (-√(2 * θ) * |a - x|)`.
-/
theorem integral_exp_neg_mul_hittingAfter_singleton (hB : IsBrownianReal B P) (x a : ℝ) {θ : ℝ}
    (hθ : 0 ≤ θ) :
    ∫ ω, Real.exp (-θ * ((Function.hittingAfter (fun t ↦ x + B t ω) {a} 0).untopA : ℝ))
      ∂P = Real.exp (-√(2 * θ) * |a - x|) := by
  rcases eq_or_ne x a with rfl | hx
  · simpa [mgf] using mgf_dirac (hB.hasLaw_hittingAfter_singleton_self x) (-θ)
  · refine (mgf_of_hasLaw_levyMeasure (sq_pos_of_ne_zero (sub_ne_zero.mpr hx.symm))
      (hB.hasLaw_hittingAfter_singleton hx) (neg_nonpos.mpr hθ)).trans ?_
    rw [zero_mul, zero_sub, neg_mul, neg_mul_neg, mul_right_comm 2 _ θ,
      Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs, neg_mul]

end ProbabilityTheory.IsBrownianReal
