/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.LocalProperty
public import TauCeti.Order.LeftStep
public import TauCeti.Probability.Process.StopIndicator
public import TauCeti.Probability.Process.TendstoUcp
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.MeasureTheory.Measure.Trim
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Martingale.FiniteVariation
import TauCeti.Probability.Martingale.Local.Bounded
import TauCeti.Probability.Martingale.Local.Centering
import TauCeti.Probability.Martingale.Local.Dominated
import TauCeti.Probability.Martingale.Local.Stability
import TauCeti.Probability.Martingale.Local.Version
import TauCeti.Probability.Martingale.MaximalInequality.Weighted
import TauCeti.Probability.Martingale.QuadraticSums.Continuous
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.Patching
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.Order.LeftStep.Basic

/-!
# The quadratic variation of a continuous local martingale

Let `M` be a local martingale on the time index `ℝ≥0`, with values in a real Hilbert space and with
almost surely continuous paths. A quadratic variation of `M` is a strongly progressive process `A`
with almost surely continuous and nondecreasing paths, zero at time `0`, such that
`‖M‖² - ‖M 0‖² - A` is a local martingale (`TauCeti.IsQuadraticVariation`). This file proves that
`M` has a quadratic variation, that it is unique up to indistinguishability, and that it is the
limit of the sums of squared increments of `M`, uniformly on compacts in probability, along every
sequence of finite sets of times which is eventually fine.

The filtration is arbitrary: it need not be complete or right-continuous, and `M` itself is not
assumed to be adapted. No moment of `M 0` is needed. The measure is finite for existence and for the
convergence of the sums; for uniqueness it is enough that it is σ-finite on the filtration.

## Main definitions

* `TauCeti.IsQuadraticVariation ℱ P M A`: `A` is a quadratic variation of `M`.

## Main statements

* `ProbabilityTheory.Locally.exists_isQuadraticVariation`: **existence**.
* `TauCeti.IsQuadraticVariation.indist`: **uniqueness**; `TauCeti.IsQuadraticVariation.congr` is a
  converse.
* `TauCeti.IsQuadraticVariation.of_locally_martingale_norm_sq_sub`: a strongly progressive process
  `A` with the required paths is a quadratic variation of `M` if `‖M‖² - A` is a local martingale.
* `TauCeti.IsQuadraticVariation.sub_initial`: a quadratic variation of a continuous local martingale
  `M` is a quadratic variation of `M - M 0`.
* `TauCeti.IsQuadraticVariation.restrict`: restriction of the measure to an event known at time `0`.
* `TauCeti.IsQuadraticVariation.congr_left`: a quadratic variation of `M` is a quadratic variation
  of every strongly progressive process indistinguishable from `M`;
  `TauCeti.IsQuadraticVariation.congr_of_norm_eq` only compares the norms.
* `TauCeti.IsQuadraticVariation.const_smul`, `TauCeti.IsQuadraticVariation.neg`: if `A` is a
  quadratic variation of `M`, then `c ^ 2 • A` is one of `c • M`, and `A` is one of `-M`.
* `TauCeti.IsQuadraticVariation.stopIndicator`: the quadratic variation of a stopped process is the
  stopped quadratic variation.
* `TauCeti.IsQuadraticVariation.tendstoUcp_sum_norm_sub_leftStep_sq`: convergence of the sums of
  squared increments to the quadratic variation, uniformly on compacts in probability.
* `TauCeti.IsQuadraticVariation.tendsto_eLpNorm_sum_norm_sub_leftStep_sq`: for a martingale whose
  increment `M t - M 0` is essentially bounded, the sums at time `t` converge in `L²`.
* `TauCeti.IsQuadraticVariation.locally_martingale_norm_sq_sub`: if `‖M 0‖` is known at time `0`,
  then `‖M‖² - A` is a local martingale.
* `TauCeti.IsQuadraticVariation.integrable`, `TauCeti.IsQuadraticVariation.martingale`: if `M` is a
  square-integrable martingale with almost surely right-continuous paths, then `A t` is integrable
  and `‖M‖² - ‖M 0‖² - A` is a martingale; so is `‖M‖² - A`, by
  `TauCeti.IsQuadraticVariation.martingale_norm_sq_sub`.
* `MeasureTheory.Filtration.isQuadraticVariation_const`: a process constant in time has quadratic
  variation zero.

## Implementation notes

The initial value is subtracted in the definition because `M 0` need not be measurable for `ℱ 0`:
a local martingale is only indistinguishable from an adapted process. The path properties of `A`
hold almost surely, since on a filtration which is not complete a continuous version of the limit
need not be adapted.

For a finite set `D` of times, the sum of squared increments at `t` runs over the points of `D`
strictly before `t`, and over `t`; the point before `d` is `D.leftStep d`. The sets `D n` are
eventually fine if for all `a < t` the left step of `D n` at `t` is eventually at least `a`.

## Proof

For a bounded martingale the limit of the sums of squared increments is constructed in
`MeasureTheory.Martingale.exists_tendstoUcp_sum_norm_sub_leftStep_sq`. In general, `M` is stopped at
a localizing sequence `ρ n` for which the stages are bounded. The quadratic variations of two stages
agree up to the smaller of the two times, as limits of the same sums, and are patched together. For
uniqueness, the difference of two quadratic variations is a continuous local martingale of finite
variation, so it is constant; this is proved for a finite measure, and then applied to the
restrictions of the measure to the events of finite measure known at time `0`.

## References

* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter IV, §1.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition, Springer,
  1991, §1.5.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  [NormedAddCommGroup H] {M : ℝ≥0 → Ω → H} {A A' : ℝ≥0 → Ω → ℝ}

/-- The process `A` is a **quadratic variation** of the process `M`, for the filtration `ℱ` and the
measure `P`: it is strongly progressive, its paths are almost surely continuous and nondecreasing
and start at zero, and `‖M‖² - ‖M 0‖² - A` is a local martingale.

It is meant for local martingales `M` with almost surely continuous paths. If the measure is
σ-finite on the filtration, it is then unique up to indistinguishability
(`TauCeti.IsQuadraticVariation.indist`). It exists if moreover the measure is finite and `M` has
values in a real Hilbert space (`ProbabilityTheory.Locally.exists_isQuadraticVariation`). -/
structure IsQuadraticVariation (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (M : ℝ≥0 → Ω → H)
    (A : ℝ≥0 → Ω → ℝ) : Prop where
  /-- The process `A` is strongly progressive. -/
  isStronglyProgressive : IsStronglyProgressive ℱ A
  /-- The paths of `A` are almost surely continuous. -/
  ae_continuous : ∀ᵐ ω ∂P, Continuous (A · ω)
  /-- The paths of `A` are almost surely nondecreasing. -/
  ae_monotone : ∀ᵐ ω ∂P, Monotone (A · ω)
  /-- The process `A` starts at zero. -/
  ae_apply_zero : ∀ᵐ ω ∂P, A 0 ω = 0
  /-- The process `A` compensates the square of `M`. -/
  locally_martingale :
    Locally (fun Y ↦ Martingale Y ℱ P) ℱ (fun t ω ↦ ‖M t ω‖ ^ 2 - ‖M 0 ω‖ ^ 2 - A t ω) P

/-- The stopped compensated square in terms of the stopped processes. -/
private theorem stopIndicator_norm_sq_sub (ρ : Ω → WithTop ℝ≥0) (M : ℝ≥0 → Ω → H)
    (A : ℝ≥0 → Ω → ℝ) :
    (stopIndicator ρ fun t ω ↦ ‖M t ω‖ ^ 2 - ‖M 0 ω‖ ^ 2 - A t ω) = fun t ω ↦
      ‖stopIndicator ρ M t ω‖ ^ 2 - ‖stopIndicator ρ M 0 ω‖ ^ 2 - stopIndicator ρ A t ω := by
  ext t ω
  obtain h | h := eq_bot_or_bot_lt (ρ ω)
  · simp [stopIndicator_apply_of_eq_bot h]
  · rw [stopIndicator_apply_of_le (t := 0) h zero_le]
    simp only [stopIndicator_apply, h, ↓reduceIte]

/-- The compensated square is strongly progressive if the norm and the compensator are. -/
private theorem isStronglyProgressive_norm_sq_sub
    (hM : IsStronglyProgressive ℱ fun t ω ↦ ‖M t ω‖) (hA : IsStronglyProgressive ℱ A) :
    IsStronglyProgressive ℱ fun t ω ↦ ‖M t ω‖ ^ 2 - ‖M 0 ω‖ ^ 2 - A t ω := fun t ↦
  (((hM t).pow 2).sub ((((hM.stronglyAdapted 0).mono (ℱ.mono zero_le)).comp_measurable
    measurable_snd).pow 2)).sub (hA t)

namespace IsQuadraticVariation

/-- The quadratic variation is almost surely nonnegative at all times. -/
theorem ae_nonneg (hA : IsQuadraticVariation ℱ P M A) : ∀ᵐ ω ∂P, ∀ t, 0 ≤ A t ω := by
  filter_upwards [hA.ae_monotone, hA.ae_apply_zero] with ω h h0 t
  exact h0.ge.trans (h zero_le)

/-- A quadratic variation for the measure `P` is a quadratic variation for the restriction of `P` to
an event known at time `0`. -/
protected theorem restrict [SigmaFiniteFiltration P ℱ] (hA : IsQuadraticVariation ℱ P M A)
    {S : Set Ω} (hS : MeasurableSet[ℱ 0] S) : IsQuadraticVariation ℱ (P.restrict S) M A where
  isStronglyProgressive := hA.isStronglyProgressive
  ae_continuous := ae_restrict_of_ae hA.ae_continuous
  ae_monotone := ae_restrict_of_ae hA.ae_monotone
  ae_apply_zero := ae_restrict_of_ae hA.ae_apply_zero
  locally_martingale :=
    have ⟨τ, hτ, h⟩ := hA.locally_martingale
    ⟨τ, hτ.mono_ac Measure.absolutelyContinuous_restrict, fun n ↦
      (h n).restrict fun _ ↦ ℱ.mono zero_le _ hS⟩

/-- Uniqueness of the quadratic variation for a finite measure. -/
private theorem indist_of_isFiniteMeasure [IsFiniteMeasure P] (hA : IsQuadraticVariation ℱ P M A)
    (hA' : IsQuadraticVariation ℱ P M A') (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ ‖M t ω‖) :
    A ≡ᵐ[P] A' := by
  have hcov (X : ℝ≥0 → Ω → ℝ) : ∀ᵐ ω ∂P, ∀ s t, s ⋖ t → X t ω = X s ω :=
    ae_of_all _ fun _ _ _ h ↦ (not_covBy_of_denselyOrdered h).elim
  have bv {f : ℝ≥0 → ℝ} {t : ℝ≥0} (hf : Monotone f) : BoundedVariationOn f (Set.Icc ⊥ t) := by
    simpa using (hf.monotoneOn Set.univ).locallyBoundedVariationOn ⊥ t
      (Set.mem_univ _) (Set.mem_univ _)
  have hX {B : ℝ≥0 → Ω → ℝ} (hB : IsQuadraticVariation ℱ P M B) :
      ∃ Y, StronglyAdapted ℱ Y ∧ (∀ᵐ ω ∂P, Continuous (Y · ω)) ∧
        Locally (fun U ↦ Martingale U ℱ P) ℱ Y P ∧
        Y ≡ᵐ[P] fun t ω ↦ ‖M t ω‖ ^ 2 - ‖M 0 ω‖ ^ 2 - B t ω := by
    have hc' : ∀ᵐ ω ∂P, Continuous fun t ↦ ‖M t ω‖ ^ 2 - ‖M 0 ω‖ ^ 2 - B t ω := by
      filter_upwards [hc, hB.ae_continuous] with ω h₁ h₂
      fun_prop
    obtain ⟨Y, hYp, hY, hYl⟩ := hB.locally_martingale
      |>.exists_isStronglyPredictable_indist_locally_martingale_of_ae_isLeftContinuous_of_covBy
        (hc'.mono fun _ h ↦ h.isLeftContinuous) (hcov _)
    exact ⟨Y, hYp.isStronglyProgressive.stronglyAdapted,
      (hY.and hc').mono fun ω h ↦ by simpa only [h.1] using h.2, hYl, hY⟩
  obtain ⟨Y, hYa, hYc, hYl, hY⟩ := hX hA
  obtain ⟨Y', hYa', hYc', hYl', hY'⟩ := hX hA'
  have hneg : Locally (fun U ↦ Martingale U ℱ P) ℱ (-Y') P :=
    hYl'.map (- ·) neg_zero fun _ h ↦ h.neg
  -- The difference of the two local martingales is the difference of two nondecreasing processes.
  have hdiff : ∀ᵐ ω ∂P, ∀ t, Y t ω + (-Y') t ω = A' t ω - A t ω := by
    filter_upwards [hY, hY'] with ω h h' t
    simp only [Pi.neg_apply, h, h']
    ring
  have hconst := (hYa.locally_martingale_add hYa'.neg hYc (hYc'.mono fun _ h ↦ h.neg) (hcov _)
    (hcov _) hYl hneg).indist_initial_of_boundedVariationOn
      ((hYc.and hYc').mono fun _ h ↦ h.1.add h.2.neg)
      (ae_of_all _ fun _ _ _ h ↦ (not_covBy_of_denselyOrdered h).elim) fun t ↦ by
        filter_upwards [hdiff, hA.ae_monotone, hA'.ae_monotone] with ω h hm hm'
        simp only [h]
        exact BoundedVariationOn.sub (bv hm') (bv hm)
  filter_upwards [hconst, hdiff, hA.ae_apply_zero, hA'.ae_apply_zero] with ω h h' h₀ h₀' t
  have := h t
  rw [h', h', bot_eq_zero, h₀, h₀'] at this
  linarith

/-- **Uniqueness of the quadratic variation.** Two quadratic variations of a process whose norm
has almost surely continuous paths are indistinguishable. The measure may be infinite, provided that
it is σ-finite on the filtration. -/
theorem indist [SigmaFiniteFiltration P ℱ] (hA : IsQuadraticVariation ℱ P M A)
    (hA' : IsQuadraticVariation ℱ P M A') (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ ‖M t ω‖) :
    A ≡ᵐ[P] A' :=
  ae_of_forall_ae_restrict_of_sigmaFinite_trim (ℱ.le 0) fun _ hS _ ↦
    (hA.restrict hS).indist_of_isFiniteMeasure (hA'.restrict hS) (ae_restrict_of_ae hc)

/-- A strongly progressive process indistinguishable from a quadratic variation of `M` is a
quadratic variation of `M`. -/
theorem congr (hA : IsQuadraticVariation ℱ P M A) (hA' : IsStronglyProgressive ℱ A')
    (h : A ≡ᵐ[P] A') : IsQuadraticVariation ℱ P M A' where
  isStronglyProgressive := hA'
  ae_continuous := (hA.ae_continuous.and h).mono fun ω h ↦ by simpa only [h.2] using h.1
  ae_monotone := (hA.ae_monotone.and h).mono fun ω h ↦ by simpa only [h.2] using h.1
  ae_apply_zero := (hA.ae_apply_zero.and h).mono fun ω h ↦ by simpa only [h.2] using h.1
  locally_martingale := by
    obtain ⟨τ, hτ, hmart⟩ := locally_iff_stopIndicator.1 hA.locally_martingale
    refine locally_iff_stopIndicator.2 ⟨τ, hτ, fun n ↦ (hmart n).congr (fun t ↦ ?_) fun t ↦ ?_⟩
    · have hst {B : ℝ≥0 → Ω → ℝ} (hB : IsStronglyProgressive ℱ B) :
          StronglyMeasurable[ℱ t] (stopIndicator (τ n) B t) :=
        (isStable_iff_stopIndicator.1 ℱ.isStable_isStronglyProgressive B hB _
          (hτ.isStoppingTime n)).stronglyAdapted t
      convert (((hmart n).stronglyMeasurable t).add (hst hA.isStronglyProgressive)).sub
        (hst hA') using 1
      ext ω
      simp [stopIndicator_norm_sq_sub]
    · filter_upwards [h.stopIndicator (τ n)] with ω h
      simp only [stopIndicator_norm_sq_sub, h]

/-- **Introduction rule.** Let `A` be a strongly progressive process with almost surely continuous
and nondecreasing paths which start at zero. If `‖M‖² - A` is a local martingale, then `A` is a
quadratic variation of `M`. Nothing is assumed about `M 0`;
`TauCeti.IsQuadraticVariation.locally_martingale_norm_sq_sub` is a converse. -/
theorem of_locally_martingale_norm_sq_sub (hA : IsStronglyProgressive ℱ A)
    (hc : ∀ᵐ ω ∂P, Continuous (A · ω)) (hm : ∀ᵐ ω ∂P, Monotone (A · ω))
    (h0 : ∀ᵐ ω ∂P, A 0 ω = 0)
    (h : Locally (fun Y ↦ Martingale Y ℱ P) ℱ (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) P) :
    IsQuadraticVariation ℱ P M A := by
  -- Subtracting the initial value of `‖M‖² - A` compensates with `A - A 0`, a version of `A`.
  have hB : IsQuadraticVariation ℱ P M fun t ω ↦ A t ω - A 0 ω :=
    { isStronglyProgressive := fun t ↦ (hA t).sub
        (((hA.stronglyAdapted 0).mono (ℱ.mono zero_le)).comp_measurable measurable_snd)
      ae_continuous := hc.mono fun _ h ↦ h.sub continuous_const
      ae_monotone := hm.mono fun _ h _ _ hst ↦ sub_le_sub_right (h hst) _
      ae_apply_zero := ae_of_all _ fun _ ↦ sub_self _
      locally_martingale := by
        convert h.martingale_sub_initialValue using 3
        rw [bot_eq_zero]
        ring }
  exact hB.congr hA (h0.mono fun ω h t ↦ by simp only [h, sub_zero])

/-- Let `A` be a quadratic variation of `M`, and let `M'` be a process, possibly with values in
another space, whose norm is strongly progressive and almost surely equal to the norm of `M` at all
times. Then `A` is a quadratic variation of `M'`. -/
theorem congr_of_norm_eq {H' : Type*} [NormedAddCommGroup H'] {M' : ℝ≥0 → Ω → H'}
    (hA : IsQuadraticVariation ℱ P M A) (hM' : IsStronglyProgressive ℱ fun t ω ↦ ‖M' t ω‖)
    (h : ∀ᵐ ω ∂P, ∀ t, ‖M t ω‖ = ‖M' t ω‖) : IsQuadraticVariation ℱ P M' A where
  isStronglyProgressive := hA.isStronglyProgressive
  ae_continuous := hA.ae_continuous
  ae_monotone := hA.ae_monotone
  ae_apply_zero := hA.ae_apply_zero
  locally_martingale :=
    (isStronglyProgressive_norm_sq_sub hM' hA.isStronglyProgressive).locally_martingale_of_indist
      hA.locally_martingale (h.mono fun ω h t ↦ by simp only [h])

/-- A quadratic variation of `M` is a quadratic variation of every strongly progressive process
indistinguishable from `M`. -/
theorem congr_left {M' : ℝ≥0 → Ω → H} (hA : IsQuadraticVariation ℱ P M A)
    (hM' : IsStronglyProgressive ℱ M') (h : M ≡ᵐ[P] M') : IsQuadraticVariation ℱ P M' A :=
  hA.congr_of_norm_eq (fun t ↦ (hM' t).norm) (h.mono fun _ h t ↦ congrArg norm (h t))

/-- If `A` is a quadratic variation of `M`, then `c ^ 2 • A` is a quadratic variation of
`c • M`. -/
protected theorem const_smul [NormedSpace ℝ H] (hA : IsQuadraticVariation ℱ P M A) (c : ℝ) :
    IsQuadraticVariation ℱ P (c • M) (c ^ 2 • A) where
  isStronglyProgressive t := (hA.isStronglyProgressive t).const_smul (c ^ 2)
  ae_continuous := hA.ae_continuous.mono fun _ h ↦ h.const_smul (c ^ 2)
  ae_monotone := hA.ae_monotone.mono fun _ h ↦ h.const_smul (sq_nonneg c)
  ae_apply_zero := hA.ae_apply_zero.mono fun ω h ↦ by simp [h]
  locally_martingale := by
    have h := hA.locally_martingale.map (q := fun Y ↦ Martingale Y ℱ P) (c ^ 2 * ·) (mul_zero _)
      fun _ h ↦ h.smul (c ^ 2)
    convert h using 3
    simp only [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, smul_eq_mul]
    ring

/-- A quadratic variation of `M` is a quadratic variation of `-M`. -/
protected theorem neg (hA : IsQuadraticVariation ℱ P M A) : IsQuadraticVariation ℱ P (-M) A where
  __ := hA
  locally_martingale := by simpa only [Pi.neg_apply, norm_neg] using hA.locally_martingale

/-- **Stopping the quadratic variation.** Let `τ` be a stopping time, and let the norm of `M` be
strongly progressive with almost surely right-continuous paths. If `A` is a quadratic variation of
`M`, then `1_{τ > 0} A^τ` is a quadratic variation of `1_{τ > 0} M^τ`. The filtration need not be
complete or right-continuous; this is why `M` has to be strongly progressive. -/
protected theorem stopIndicator [SigmaFiniteFiltration P ℱ] (hA : IsQuadraticVariation ℱ P M A)
    (hM : IsStronglyProgressive ℱ fun t ω ↦ ‖M t ω‖)
    (hc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ ‖M t ω‖) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) :
    IsQuadraticVariation ℱ P (stopIndicator τ M) (stopIndicator τ A) where
  isStronglyProgressive := isStable_iff_stopIndicator.1 ℱ.isStable_isStronglyProgressive A
    hA.isStronglyProgressive τ hτ
  ae_continuous := isStable_iff_stopIndicator.1 (ℱ.isStable_ae_continuous P) A hA.ae_continuous τ hτ
  ae_monotone := by
    filter_upwards [hA.ae_monotone] with ω h
    exact h.stopIndicator
  ae_apply_zero := by
    filter_upwards [hA.ae_apply_zero] with ω h
    obtain h0 | ⟨r, hr, -, h0⟩ := stopIndicator_apply_eq_zero_or_exists τ A 0 ω
    exacts [h0, h0.trans (by rwa [nonpos_iff_eq_zero.1 hr])]
  locally_martingale := by
    rw [← stopIndicator_norm_sq_sub]
    refine (isStronglyProgressive_norm_sq_sub hM hA.isStronglyProgressive)
      |>.locally_martingale_stopIndicator hA.locally_martingale ?_ hτ
    filter_upwards [hc, hA.ae_continuous] with ω h h' t
    exact (((h t).pow 2).sub continuousWithinAt_const).sub h'.continuousWithinAt

/-- If `‖M 0‖` is known at time `0`, then `‖M‖² - A` is a local martingale: the initial value need
not be subtracted. It need not be integrable. -/
theorem locally_martingale_norm_sq_sub [SigmaFiniteFiltration P ℱ]
    (hA : IsQuadraticVariation ℱ P M A) (h0 : StronglyMeasurable[ℱ 0] fun ω ↦ ‖M 0 ω‖) :
    Locally (fun Y ↦ Martingale Y ℱ P) ℱ (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) P := by
  rw [← bot_eq_zero] at h0
  have h := hA.locally_martingale.martingale_add_initial (h0.pow 2)
  refine (congrArg (Locally (fun Y ↦ Martingale Y ℱ P) ℱ · P) ?_).mp h
  ext t ω
  simp only [Pi.pow_apply, bot_eq_zero]
  ring

/-- Let `A` be a quadratic variation of a martingale `M` whose paths are almost surely
right-continuous before time `t`. If `M t` is square integrable, then `A t` is integrable. The
measure may be infinite, provided that it is σ-finite on the filtration. -/
theorem integrable [NormedSpace ℝ H] [CompleteSpace H] [SigmaFiniteFiltration P ℱ]
    (hA : IsQuadraticVariation ℱ P M A) (hM : Martingale M ℱ P) {t : ℝ≥0}
    (hc : ∀ᵐ ω ∂P, ∀ s < t, ContinuousWithinAt (M · ω) (Set.Ioi s) s) (ht : MemLp (M t) 2 P) :
    Integrable (A t) P := by
  obtain ⟨R, hR, hMR⟩ := hM.martingaleOnCover.exists_memLp_forall_norm_le hc (by norm_num) ht
  obtain ⟨τ, hτ, hmart⟩ := locally_iff_stopIndicator.1 hA.locally_martingale
  let U (n : ℕ) (ω : Ω) : ℝ := ‖stopIndicator (τ n) M t ω‖ ^ 2 - ‖stopIndicator (τ n) M 0 ω‖ ^ 2
  let S (n : ℕ) := stopIndicator (τ n) fun t ω ↦ ‖M t ω‖ ^ 2 - ‖M 0 ω‖ ^ 2 - A t ω
  have hUS (n : ℕ) : stopIndicator (τ n) A t = U n - S n t := by
    ext ω
    simp [U, S, stopIndicator_norm_sq_sub]
  have hUle (n : ℕ) : ∀ᵐ ω ∂P, ‖U n ω‖ ≤ R ω ^ 2 := by
    filter_upwards [hMR] with ω h
    have hle (s : ℝ≥0) (hs : s ≤ t) : ‖stopIndicator (τ n) M s ω‖ ^ 2 ≤ R ω ^ 2 := by
      obtain h0 | ⟨r, hr, -, h0⟩ := stopIndicator_apply_eq_zero_or_exists (τ n) M s ω
      · simp [h0, sq_nonneg]
      · exact h0 ▸ pow_le_pow_left₀ (norm_nonneg _) (h r (hr.trans hs)) 2
    exact abs_sub_le_of_nonneg_of_le (sq_nonneg _) (hle t le_rfl) (sq_nonneg _) (hle 0 zero_le)
  have hU (n : ℕ) : Integrable (U n) P := by
    have hAn := (isStable_iff_stopIndicator.1 ℱ.isStable_isStronglyProgressive A
      hA.isStronglyProgressive _ (hτ.isStoppingTime n)).stronglyAdapted t
    refine hR.integrable_sq.mono' ?_ (hUle n)
    rw [← sub_add_cancel (U n) (S n t), ← hUS]
    exact (hAn.mono (ℱ.le t)).aestronglyMeasurable.add ((hmart n).integrable t).aestronglyMeasurable
  refine integrable_of_tendsto_of_integral_le (l := atTop) (D := ∫ ω, R ω ^ 2 ∂P)
    (.of_forall fun n ↦ hUS n ▸ (hU n).sub ((hmart n).integrable t))
    (.of_forall fun n ↦ ae_nonneg_stopIndicator hA.ae_nonneg (τ n) t)
    (hτ.ae_tendsto_stopIndicator A t) (Eventually.of_forall fun n ↦ ?_).frequently
  -- The stage is a martingale starting at zero, so its expectation vanishes.
  have hS0 : ∫ ω, S n t ω ∂P = 0 := by
    have h := (hmart n).setIntegral_eq (zero_le (a := t)) MeasurableSet.univ
    simp only [Measure.restrict_univ] at h
    rw [← h, ← bot_eq_zero, stopIndicator_bot]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hA.ae_apply_zero] with ω h
    simp [Set.indicator_apply, h]
  rw [hUS, integral_sub' (hU n) ((hmart n).integrable t), hS0, sub_zero]
  exact integral_mono_ae (hU n) hR.integrable_sq ((hUle n).mono fun _ h ↦ (le_abs_self _).trans h)

/-- **The quadratic variation of a square-integrable martingale.** If `M` is a square-integrable
martingale, and not only a local one, with almost surely right-continuous paths, then
`‖M‖² - ‖M 0‖² - A` is a martingale. The measure may be infinite, provided that it is σ-finite on
the filtration. -/
theorem martingale [NormedSpace ℝ H] [CompleteSpace H] [SigmaFiniteFiltration P ℱ]
    (hA : IsQuadraticVariation ℱ P M A) (hM : Martingale M ℱ P)
    (hc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) (h2 : ∀ t, MemLp (M t) 2 P) :
    Martingale (fun t ω ↦ ‖M t ω‖ ^ 2 - ‖M 0 ω‖ ^ 2 - A t ω) ℱ P := by
  refine StronglyAdapted.martingale_of_locally_martingale_of_dominated
    (fun t ↦ (((hM.stronglyMeasurable t).norm.pow 2).sub
      (((hM.stronglyMeasurable 0).mono (ℱ.mono zero_le)).norm.pow 2)).sub
        (hA.isStronglyProgressive.stronglyAdapted t)) hA.locally_martingale fun t ↦ ?_
  have hct := hc.mono fun _ h s (_ : s < t) ↦ h s
  obtain ⟨R, hR, hMR⟩ := hM.martingaleOnCover.exists_memLp_forall_norm_le hct (by norm_num) (h2 t)
  refine ⟨fun ω ↦ R ω ^ 2 + A t ω, hR.integrable_sq.add (hA.integrable hM hct (h2 t)), ?_⟩
  filter_upwards [hMR, hA.ae_nonneg, hA.ae_monotone] with ω h h0 hm s hs
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (h s hs) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (h 0 zero_le) 2
  have h₃ := hm hs
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [h0 s, sq_nonneg ‖M s ω‖, sq_nonneg ‖M 0 ω‖]

/-- If `M` is a square-integrable martingale with almost surely right-continuous paths, then
`‖M‖² - A` is a martingale: the initial value need not be subtracted. -/
theorem martingale_norm_sq_sub [NormedSpace ℝ H] [CompleteSpace H] [SigmaFiniteFiltration P ℱ]
    (hA : IsQuadraticVariation ℱ P M A) (hM : Martingale M ℱ P)
    (hc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) (h2 : ∀ t, MemLp (M t) 2 P) :
    Martingale (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) ℱ P := by
  have h0 : StronglyMeasurable[ℱ ⊥] fun ω ↦ ‖M 0 ω‖ ^ 2 := (hM.stronglyMeasurable 0).norm.pow 2
  convert (hA.martingale hM hc h2).add
    (martingale_const_fun ℱ P h0 (h2 0).norm.integrable_sq) using 1
  ext t ω
  simp only [Pi.add_apply]
  ring

end IsQuadraticVariation

/-- A process constant in time has quadratic variation zero. Its value need not be measurable. -/
theorem _root_.MeasureTheory.Filtration.isQuadraticVariation_const (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (ξ : Ω → H) :
    IsQuadraticVariation ℱ P (fun _ ↦ ξ) 0 where
  isStronglyProgressive _ := stronglyMeasurable_const
  ae_continuous := ae_of_all _ fun _ ↦ continuous_const
  ae_monotone := ae_of_all _ fun _ ↦ monotone_const
  ae_apply_zero := ae_of_all _ fun _ ↦ rfl
  locally_martingale := .of_prop (by simpa [Pi.zero_def] using martingale_zero ℝ ℱ P)

/-- If `B` compensates the square of `M` stopped at `ρ`, and agrees with `A` up to `ρ`, then
`‖M‖² - ‖M 0‖² - A` stopped at `ρ` is a martingale. -/
private theorem martingale_stopIndicator [IsFiniteMeasure P] {ρ : Ω → WithTop ℝ≥0}
    (hρ : IsStoppingTime ℱ ρ) (hM : StronglyAdapted ℱ (stopIndicator ρ M))
    (hc : ∀ᵐ ω ∂P, Continuous (M · ω)) (hA : IsStronglyProgressive ℱ A)
    {B : ℝ≥0 → Ω → ℝ} (hBc : ∀ᵐ ω ∂P, Continuous (B · ω))
    (hB : Martingale (fun t ω ↦ ‖stopIndicator ρ M t ω‖ ^ 2 - ‖stopIndicator ρ M 0 ω‖ ^ 2 - B t ω)
      ℱ P) (hAB : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ ρ ω → A t ω = B t ω) :
    Martingale (stopIndicator ρ fun t ω ↦ ‖M t ω‖ ^ 2 - ‖M 0 ω‖ ^ 2 - A t ω) ℱ P := by
  have hcont : ∀ᵐ ω ∂P, Continuous (stopIndicator ρ M · ω) :=
    isStable_iff_stopIndicator.1 (ℱ.isStable_ae_continuous P) M hc _ hρ
  obtain ⟨N, hNp, hNc, hN⟩ :=
    hB.stronglyAdapted.exists_isStronglyPredictable_indist_of_ae_continuous (P := P) (by
      filter_upwards [hcont, hBc] with ω h h'
      fun_prop)
  have hNm : Martingale N ℱ P := hB.congr hNp.isStronglyProgressive.stronglyAdapted
    fun t ↦ (hN.ae_eq_eval t).symm
  have hstop := hNm.stopIndicator hNp.isStronglyProgressive
    (hNc.mono fun _ h ↦ h.isRightContinuous) hρ
  have hAs : StronglyAdapted ℱ (stopIndicator ρ A) :=
    (isStable_iff_stopIndicator.1 ℱ.isStable_isStronglyProgressive A hA _ hρ).stronglyAdapted
  refine hstop.congr (fun t ↦ ?_) fun t ↦ ?_
  · rw [stopIndicator_norm_sq_sub]
    exact (((hM t).norm.pow 2).sub (((hM 0).mono (ℱ.mono zero_le)).norm.pow 2)).sub (hAs t)
  filter_upwards [hN, hAB] with ω h h'
  obtain hω | hω := eq_bot_or_bot_lt (ρ ω)
  · rw [stopIndicator_apply_of_eq_bot hω, stopIndicator_apply_of_eq_bot hω]
  · have hle : (((min (t : WithTop ℝ≥0) (ρ ω)).untopA : ℝ≥0) : WithTop ℝ≥0) ≤ ρ ω :=
      (WithTop.coe_untopD_le _ _).trans (min_le_right _ _)
    rw [stopIndicator_apply, stopIndicator_apply, ite_eq_left hω, ite_eq_left hω, h, h' _ hle,
      stopIndicator_apply_of_le hω hle, stopIndicator_apply_of_le (t := 0) hω zero_le]

variable [InnerProductSpace ℝ H] [CompleteSpace H] [IsFiniteMeasure P]

/-- Bounded stages of a continuous local martingale, with the limits of their sums of squared
increments. -/
private theorem exists_stages (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P)
    (hc : ∀ᵐ ω ∂P, Continuous (M · ω)) {D : ℕ → Finset ℝ≥0}
    (hD : ∀ t, ∀ a < t, ∀ᶠ n in atTop, a ≤ (D n).leftStep t) :
    ∃ (ρ : ℕ → Ω → WithTop ℝ≥0) (B : ℕ → ℝ≥0 → Ω → ℝ), IsLocalizingSequence ℱ ρ P ∧
      (∀ n, StronglyAdapted ℱ (stopIndicator (ρ n) M)) ∧ ∀ n, IsStronglyPredictable ℱ (B n) ∧
        (∀ᵐ ω ∂P, Continuous (B n · ω) ∧ Monotone (B n · ω) ∧ B n 0 ω = 0) ∧
        Martingale (fun t ω ↦ ‖stopIndicator (ρ n) M t ω‖ ^ 2 - ‖stopIndicator (ρ n) M 0 ω‖ ^ 2 -
          B n t ω) ℱ P ∧
        TendstoUcp P (fun k t ω ↦ ∑ d ∈ insert t ((D k).filter (· < t)),
          ‖stopIndicator (ρ n) M d ω - stopIndicator (ρ n) M ((D k).leftStep d) ω‖ ^ 2) (B n) := by
  obtain ⟨ρ, hρ, hmart, hb⟩ := hM.exists_isLocalizingSequence_bounded_martingale hc
    (ae_of_all _ fun _ _ _ h ↦ (not_covBy_of_denselyOrdered h).elim)
  have hcont (n : ℕ) : ∀ᵐ ω ∂P, Continuous (stopIndicator (ρ n) M · ω) :=
    isStable_iff_stopIndicator.1 (ℱ.isStable_ae_continuous P) M hc _ (hρ.isStoppingTime n)
  choose B hB using fun n ↦ (hmart n).exists_tendstoUcp_sum_norm_sub_leftStep_sq (hcont n)
    (hb.mono fun _ h t ↦ (h n t).2) hD
  exact ⟨ρ, B, hρ, fun n ↦ (hmart n).stronglyAdapted, fun n ↦
    ⟨(hB n).1, (hB n).2.1, (hB n).2.2.1, (hB n).2.2.2.1⟩⟩

/-- Existence, together with the convergence of the sums of squared increments along a given
sequence of finite sets. -/
private theorem exists_isQuadraticVariation_and_tendstoUcp
    (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P) (hc : ∀ᵐ ω ∂P, Continuous (M · ω))
    {D : ℕ → Finset ℝ≥0} (hD : ∀ t, ∀ a < t, ∀ᶠ n in atTop, a ≤ (D n).leftStep t) :
    ∃ A, IsQuadraticVariation ℱ P M A ∧
      TendstoUcp P (fun n t ω ↦ ∑ d ∈ insert t ((D n).filter (· < t)),
        ‖M d ω - M ((D n).leftStep d) ω‖ ^ 2) A := by
  obtain ⟨ρ, B, hρ, hZ, hB⟩ := exists_stages hM hc hD
  have hB0 : ∀ᵐ ω ∂P, ∀ n, Continuous (B n · ω) ∧ Monotone (B n · ω) ∧ B n 0 ω = 0 :=
    ae_all_iff.2 fun n ↦ (hB n).2.1
  -- Before `ρ n`, the sums of squared increments of the stage are those of `M`.
  have hsum (n k : ℕ) (ω : Ω) (t : ℝ≥0) (ht : t ≤ ρ n ω) :
      ∑ d ∈ insert t ((D k).filter (· < t)),
          ‖stopIndicator (ρ n) M d ω - stopIndicator (ρ n) M ((D k).leftStep d) ω‖ ^ 2 =
        ∑ d ∈ insert t ((D k).filter (· < t)), ‖M d ω - M ((D k).leftStep d) ω‖ ^ 2 := by
    have h0 : (D k).leftStep 0 = 0 := by rw [← bot_eq_zero, Finset.leftStep_bot]
    obtain rfl | h0t := eq_zero_or_pos t
    · simp [h0]
    have hpos : ⊥ < ρ n ω := (WithTop.coe_lt_coe.2 h0t).trans_le ht
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdt : (d : WithTop ℝ≥0) ≤ ρ n ω := (WithTop.coe_le_coe.2 (by grind)).trans ht
    rw [stopIndicator_apply_of_le hpos hdt,
      stopIndicator_apply_of_le hpos ((WithTop.coe_le_coe.2 ((D k).leftStep_le d)).trans hdt)]
  obtain ⟨A, hAp, hAc, hAB⟩ := exists_isStronglyProgressive_patch hρ.tendsto_top
    (fun n ↦ (hB n).1.isStronglyProgressive) (fun n ↦ (hB n).2.1.mono fun _ h ↦ h.1)
    fun n m hnm ↦ by
      filter_upwards [(hB m).2.2.2.ae_forall_apply_eq (hB n).2.2.2 .rfl .rfl, hρ.mono]
        with ω h hmono t ht
      exact h t fun k ↦ (hsum m k ω t (ht.trans (hmono hnm))).trans (hsum n k ω t ht).symm
  have hlt : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∃ n, (t : WithTop ℝ≥0) ≤ ρ n ω := by
    filter_upwards [hρ.tendsto_top] with ω h t
    exact ((h.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).mono fun _ h ↦ h.le).exists
  refine ⟨A, ⟨hAp, hAc, ?_, ?_, locally_iff_stopIndicator.2 ⟨ρ, hρ, fun n ↦
    martingale_stopIndicator (hρ.isStoppingTime n) (hZ n) hc hAp
      ((hB n).2.1.mono fun _ h ↦ h.1) (hB n).2.2.1 (hAB.mono fun _ h ↦ h n)⟩⟩, ?_⟩
  · filter_upwards [hAB, hB0, hlt] with ω h h' hlt s t hst
    obtain ⟨n, hn⟩ := hlt t
    simp only [h n t hn, h n s ((WithTop.coe_le_coe.2 hst).trans hn)]
    exact (h' n).2.1 hst
  · filter_upwards [hAB, hB0] with ω h h'
    rw [h 0 0 zero_le, (h' 0).2.2]
  · exact tendstoUcp_of_forall_le hρ.toIsPreLocalizingSequence.tendsto_measure_le
      (fun n ↦ (hB n).2.2.2) (ae_of_all _ fun ω n t ht k ↦ hsum n k ω t ht)
      (hAB.mono fun _ h n t ht ↦ (h n t ht).symm)

/-- **Existence of the quadratic variation.** Every local martingale with values in a real Hilbert
space and with almost surely continuous paths has a quadratic variation. The filtration need not be
complete or right-continuous, and the initial value need not be integrable. -/
theorem _root_.ProbabilityTheory.Locally.exists_isQuadraticVariation
    (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P) (hc : ∀ᵐ ω ∂P, Continuous (M · ω)) :
    ∃ A, IsQuadraticVariation ℱ P M A :=
  have ⟨_, _, hD⟩ := exists_seq_finset_eventually_le_leftStep ℝ≥0
  (exists_isQuadraticVariation_and_tendstoUcp hM hc hD).imp fun _ h ↦ h.1

/-- **The quadratic variation is the limit of the sums of squared increments.** Let `A` be a
quadratic variation of a local martingale `M` with values in a real Hilbert space and with almost
surely continuous paths. Along every sequence of finite sets of times which is eventually fine, the
sums of the squared increments of `M` converge to `A`, uniformly on compacts in probability. The
finite sets are deterministic and need not be nested. -/
theorem IsQuadraticVariation.tendstoUcp_sum_norm_sub_leftStep_sq
    (hA : IsQuadraticVariation ℱ P M A) (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P)
    (hc : ∀ᵐ ω ∂P, Continuous (M · ω)) {D : ℕ → Finset ℝ≥0}
    (hD : ∀ t, ∀ a < t, ∀ᶠ n in atTop, a ≤ (D n).leftStep t) :
    TendstoUcp P (fun n t ω ↦ ∑ d ∈ insert t ((D n).filter (· < t)),
      ‖M d ω - M ((D n).leftStep d) ω‖ ^ 2) A :=
  have ⟨_, hB, h⟩ := exists_isQuadraticVariation_and_tendstoUcp hM hc hD
  h.congr_right (hB.indist hA (hc.mono fun _ h ↦ h.norm))

/-- **Centering.** A quadratic variation of a local martingale `M` with values in a real Hilbert
space and with almost surely continuous paths is a quadratic variation of `M - M 0`. -/
theorem IsQuadraticVariation.sub_initial (hA : IsQuadraticVariation ℱ P M A)
    (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P) (hc : ∀ᵐ ω ∂P, Continuous (M · ω)) :
    IsQuadraticVariation ℱ P (fun t ω ↦ M t ω - M 0 ω) A := by
  have hM' : Locally (fun Y ↦ Martingale Y ℱ P) ℱ (fun t ω ↦ M t ω - M 0 ω) P := by
    simpa only [bot_eq_zero] using hM.martingale_sub_initialValue
  have hc' : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω - M 0 ω :=
    hc.mono fun _ h ↦ h.sub continuous_const
  obtain ⟨_, _, hD⟩ := exists_seq_finset_eventually_le_leftStep ℝ≥0
  obtain ⟨B, hB⟩ := hM'.exists_isQuadraticVariation hc'
  -- The two processes have the same increments, hence the same sums of squared increments.
  refine hB.congr hA.isStronglyProgressive ?_
  filter_upwards [(hB.tendstoUcp_sum_norm_sub_leftStep_sq hM' hc' hD).ae_forall_apply_eq
    (hA.tendstoUcp_sum_norm_sub_leftStep_sq hM hc hD) .rfl .rfl] with ω h t
  exact h t fun n ↦ by simp only [sub_sub_sub_cancel_right]

/-- **Convergence in `L²` at a fixed time.** Let `A` be a quadratic variation of a martingale `M`
with values in a real Hilbert space and with almost surely continuous paths, and let the increment
`M t - M 0` be essentially bounded. Along every sequence of finite sets of times which is eventually
fine, the sums of the squared increments of `M` up to time `t` converge to `A t` in `L²`. The
initial value `M 0` need not be bounded. -/
theorem IsQuadraticVariation.tendsto_eLpNorm_sum_norm_sub_leftStep_sq
    (hA : IsQuadraticVariation ℱ P M A) (hM : Martingale M ℱ P)
    (hc : ∀ᵐ ω ∂P, Continuous (M · ω)) {D : ℕ → Finset ℝ≥0}
    (hD : ∀ t, ∀ a < t, ∀ᶠ n in atTop, a ≤ (D n).leftStep t) {t : ℝ≥0}
    (ht : MemLp (M t - M 0) ∞ P) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ ∑ d ∈ insert t ((D n).filter (· < t)),
      ‖M d ω - M ((D n).leftStep d) ω‖ ^ 2 - A t ω) 2 P) atTop (𝓝 0) := by
  rw [← bot_eq_zero] at ht
  have hc' : ∀ᵐ ω ∂P, Continuous fun s ↦ (M - fun _ ↦ M ⊥ : ℝ≥0 → Ω → H) s ω :=
    hc.mono fun _ h ↦ h.sub continuous_const
  obtain ⟨R, hR, hMR⟩ := hM.sub_bot.martingaleOnCover.exists_memLp_forall_norm_le
    (hc'.mono fun _ h _ _ ↦ h.continuousWithinAt) ENNReal.one_lt_top ht
  -- The martingale `M - M 0` frozen at time `t` is bounded, and has the same sums up to time `t`.
  obtain ⟨B, -, -, -, hB, hB2⟩ := (hM.sub_bot.const_min t)
    |>.exists_tendstoUcp_sum_norm_sub_leftStep_sq
    (hc'.mono fun _ h ↦ h.comp (continuous_const.min continuous_id)) (C := lpNorm R ∞ P) (by
      filter_upwards [hMR, ae_le_lpNorm_exponent_top hR] with ω h h' s
      exact (h _ (min_le_left _ _)).trans ((le_abs_self _).trans h')) hD
  have hsum (n : ℕ) (ω : Ω) : ∑ d ∈ insert t ((D n).filter (· < t)),
      ‖(M - fun _ ↦ M ⊥ : ℝ≥0 → Ω → H) (min t d) ω -
        (M - fun _ ↦ M ⊥ : ℝ≥0 → Ω → H) (min t ((D n).leftStep d)) ω‖ ^ 2 =
        ∑ d ∈ insert t ((D n).filter (· < t)), ‖M d ω - M ((D n).leftStep d) ω‖ ^ 2 := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdt : d ≤ t := by grind
    rw [min_eq_right hdt, min_eq_right (((D n).leftStep_le d).trans hdt)]
    simp only [Pi.sub_apply, sub_sub_sub_cancel_right]
  refine (hB2 t).congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [hB.ae_forall_apply_eq
    (hA.tendstoUcp_sum_norm_sub_leftStep_sq (.of_prop hM) hc hD) .rfl .rfl] with ω h
  rw [hsum, h t fun n ↦ hsum n ω]

end TauCeti
