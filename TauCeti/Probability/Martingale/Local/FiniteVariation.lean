/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Predictable
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Probability.Martingale.Local.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Martingale.DoobMeyer.Uniqueness
import TauCeti.Probability.Martingale.Local.Stability
import TauCeti.Probability.Process.HittingTime.Monotone
import TauCeti.Probability.Process.Indistinguishable
import TauCeti.Probability.Process.LevelLocalizer
import TauCeti.Probability.Process.Patching
import TauCeti.Probability.Process.Predictable.Variation
import TauCeti.Probability.Process.StochasticInterval
import TauCeti.Probability.Process.StopIndicator
import TauCeti.Probability.Process.Stopping
import TauCeti.Probability.Process.Variation
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.EMetricSpace.BoundedVariation.RightContinuous

/-!
# Predictable local martingales of finite variation

A predictable local martingale whose paths have locally bounded variation is constant in time. This
is the uniqueness statement behind every decomposition of a process into a local martingale and a
predictable process of finite variation: the Doob–Meyer decomposition of a local submartingale, the
canonical decomposition of a special semimartingale, the predictable quadratic variation of a
locally square-integrable martingale, and the compensator of a process of locally integrable
variation.

The processes take values in a Banach space, the filtration is σ-finite, and no usual conditions are
imposed on it. No integrability of the variation is assumed. The time index is a conditionally
complete linear order with a least element and a second-countable order topology, such as `ℝ≥0`, `ℕ`
or a compact interval. Predictability cannot be removed: a compensated Poisson process is a
martingale of finite variation which is not constant.

## Main results

* `ProbabilityTheory.IsLocalMartingale.indist_initial_of_isStronglyPredictable`: a predictable local
  martingale with paths of locally bounded variation is indistinguishable from its initial value.
* `ProbabilityTheory.IsLocalMartingale.indist_of_isStronglyPredictable_sub`: two processes with
  paths of locally bounded variation and the same initial value, whose difference is a predictable
  local martingale, are indistinguishable.
* `ProbabilityTheory.doob_meyer_unique_of_isLocalMartingale`: a process has at most one
  decomposition into a local martingale and a predictable process with right-continuous paths of
  locally bounded variation and a given initial value.

## Provenance

The statement on two decompositions follows the declaration `doob_meyer_unique` of brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/StochasticIntegral/DoobMeyerUniqueness.lean` by Rémy Degenne, which is about
martingales and integrable increasing processes.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and CRC
  Press, 1992, Chapter V.
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Chapter I, §3.
-/

public section

open MeasureTheory Set TauCeti

namespace ProbabilityTheory

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι]

/-! ### Real processes -/

/-- The first time at which the variation process of `X` from the initial time reaches the
level `c`. -/
private noncomputable def variationHitting (X : ι → Ω → ℝ) (c : ℝ) (ω : Ω) : WithTop ι :=
  Function.hittingAfter (variationProcess X ⊥ · ω) (Ici c) ⊥

/-- The variation process stopped when it reaches the level `c` exceeds `2 * c` at most by the
distance of the stopped process to its initial value. -/
private lemma stoppedProcess_variationProcess_le {X : ι → Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) (t : ι)
    (ω : Ω) :
    stoppedProcess (variationProcess X ⊥) (variationHitting X c) t ω ≤
      2 * c + |stoppedProcess X (variationHitting X c) t ω - X ⊥ ω| := by
  rw [abs_sub_comm, ← Real.dist_eq, stoppedProcess_apply, stoppedProcess_apply]
  refine variationProcess_bot_le_of_forall_lt hc fun s hs ↦
    (notMem_Ici.1 (Function.notMem_of_lt_hittingAfter (f := (variationProcess X ⊥ · ω))
      bot_le ?_)).le
  exact ((WithTop.lt_untopA_iff (ne_top_of_le_ne_top WithTop.coe_ne_top
    (min_le_left _ _))).1 hs).trans_le (min_le_right _ _)

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}

/-- A real predictable martingale with right-continuous paths of locally bounded variation, stopped
when its variation reaches a level, is constant in time. -/
private lemma stoppedProcess_variationHitting_indist [IsFiniteMeasure P] {M : ι → Ω → ℝ}
    (hM : Martingale M 𝓕 P) (hM_pred : IsStronglyPredictable 𝓕 M)
    (hM_rc : ∀ ω, IsRightContinuous (M · ω))
    (hM_var : ∀ ω, LocallyBoundedVariationOn (M · ω) univ) {c : ℝ} (hc : 0 ≤ c) :
    stoppedProcess M (variationHitting M c) ≡ᵐ[P] fun _ ↦ M ⊥ := by
  borelize ι
  have hV_pred : IsStronglyPredictable 𝓕 (variationProcess M ⊥) := hM_pred.variationProcess hM_rc
  have hV_rc (ω : Ω) : IsRightContinuous (variationProcess M ⊥ · ω) :=
    (hM_var ω).isRightContinuous_variationProcess (hM_rc ω) ⊥
  have hV_mono (ω : Ω) : Monotone (variationProcess M ⊥ · ω) :=
    (hM_var ω).monotone_variationProcess ⊥
  have hσ : IsStoppingTime 𝓕 (variationHitting M c) :=
    hV_pred.stronglyAdapted.adapted.isStoppingTime_hittingAfter_of_monotone hV_mono hV_rc
      isClosed_Ici (IsUpperSet.Ici c) ⊥
  set σ := variationHitting M c
  have hMσ : Martingale (stoppedProcess M σ) 𝓕 P :=
    hM.stoppedProcess hM_pred.isStronglyProgressive (ae_of_all _ hM_rc) hσ
  have hS_pred : IsStronglyPredictable 𝓕 (variationProcess M ⊥ + M) := hV_pred.add hM_pred
  have hS_mono (ω : Ω) : Monotone ((variationProcess M ⊥ + M) · ω) := by
    simpa only [Pi.add_def, variationProcess_apply] using
      monotoneOn_univ.1 (variationOnFromTo.add_self_monotoneOn (hM_var ω) (mem_univ ⊥))
  have hVσ_meas (t : ι) : Measurable (stoppedProcess (variationProcess M ⊥) σ t) :=
    (((hV_pred.stoppedProcess hσ).stronglyAdapted t).mono (𝓕.le t)).measurable
  have hVσ_int (t : ι) : Integrable (stoppedProcess (variationProcess M ⊥) σ t) P := by
    refine ((integrable_const (2 * c)).add ((hMσ.integrable t).sub (hM.integrable ⊥)).abs).mono'
      (hVσ_meas t).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have h0 : 0 ≤ stoppedProcess (variationProcess M ⊥) σ t ω := by
      rw [stoppedProcess_apply]
      exact variationProcess_nonneg bot_le
    rw [Real.norm_of_nonneg h0]
    exact stoppedProcess_variationProcess_le hc t ω
  have hsub : stoppedProcess (variationProcess M ⊥ + M) σ -
      stoppedProcess (variationProcess M ⊥) σ = stoppedProcess M σ := by
    rw [stoppedProcess_add, add_sub_cancel_left]
  have hS_int (t : ι) : Integrable (stoppedProcess (variationProcess M ⊥ + M) σ t) P := by
    rw [stoppedProcess_add]
    exact (hVσ_int t).add (hMσ.integrable t)
  -- The stopped martingale is the difference of two nondecreasing processes with integrable values.
  have h := Martingale.indist_initial_of_isStronglyPredictable_sub (P := P) (𝓕 := 𝓕)
    (A := stoppedProcess (variationProcess M ⊥ + M) σ)
    (B := stoppedProcess (variationProcess M ⊥) σ) (hsub ▸ hMσ)
    (hsub ▸ hM_pred.stoppedProcess hσ)
    (fun t ↦ (((hS_pred.stoppedProcess hσ).stronglyAdapted t).mono (𝓕.le t)).measurable)
    (fun ω ↦ (hS_mono ω).stoppedProcess)
    (fun ω ↦ IsRightContinuous.stoppedProcess fun t ↦ (hV_rc ω t).add (hM_rc ω t))
    (fun t ↦ (hS_int t).sub (hS_int ⊥)) (fun ω ↦ (hV_mono ω).stoppedProcess)
    fun ω ↦ (hV_rc ω).stoppedProcess
  simpa only [hsub, stoppedProcess_bot] using h

/-- A real predictable martingale with right-continuous paths of locally bounded variation is
constant in time, for a finite measure. -/
private lemma indist_initial_of_martingale_of_isFiniteMeasure [IsFiniteMeasure P]
    {M : ι → Ω → ℝ} (hM : Martingale M 𝓕 P) (hM_pred : IsStronglyPredictable 𝓕 M)
    (hM_rc : ∀ ω, IsRightContinuous (M · ω))
    (hM_var : ∀ ω, LocallyBoundedVariationOn (M · ω) univ) : M ≡ᵐ[P] fun _ ↦ M ⊥ := by
  filter_upwards [ae_all_iff.2 fun n : ℕ ↦
    stoppedProcess_variationHitting_indist hM hM_pred hM_rc hM_var n.cast_nonneg] with ω hω t
  obtain ⟨n, hn⟩ := exists_nat_gt (variationProcess M ⊥ t ω)
  -- The variation at time `t` is less than `n`, so the path is not stopped before `t`.
  have ht : (t : WithTop ι) ≤ variationHitting M n ω :=
    ((((hM_var ω).monotone_variationProcess ⊥).lt_hittingAfter_Ici_iff
      (isRightContinuous_iff_continuousWithinAt_Ici.1
        ((hM_var ω).isRightContinuous_variationProcess (hM_rc ω) ⊥))).2 (Or.inr hn)).le
  rw [← hω n t, stoppedProcess_eq_of_le ht]

variable [SigmaFiniteFiltration P 𝓕]

/-- A real predictable martingale with right-continuous paths of locally bounded variation is
constant in time. -/
private lemma indist_initial_of_martingale {M : ι → Ω → ℝ} (hM : Martingale M 𝓕 P)
    (hM_pred : IsStronglyPredictable 𝓕 M) (hM_rc : ∀ ω, IsRightContinuous (M · ω))
    (hM_var : ∀ ω, LocallyBoundedVariationOn (M · ω) univ) : M ≡ᵐ[P] fun _ ↦ M ⊥ := by
  -- Restrict the measure to initial events of finite measure which cover the space.
  let S := spanningSets (P.trim (𝓕.le ⊥))
  have h (n : ℕ) : M ≡ᵐ[P.restrict (S n)] fun _ ↦ M ⊥ := by
    have hS : MeasurableSet[𝓕 ⊥] (S n) := measurableSet_spanningSets _ n
    have : IsFiniteMeasure (P.restrict (S n)) := isFiniteMeasure_restrict.2
      (trim_measurableSet_eq (𝓕.le ⊥) hS ▸ (measure_spanningSets_lt_top _ n).ne)
    exact indist_initial_of_martingale_of_isFiniteMeasure
      (hM.restrict fun t ↦ 𝓕.mono bot_le _ hS) hM_pred hM_rc hM_var
  have hS := (ae_restrict_iUnion_iff S _).2 h
  rwa [iUnion_spanningSets, Measure.restrict_univ] at hS

/-- A real predictable local martingale with paths of locally bounded variation is constant in
time. -/
private lemma IsLocalMartingale.indist_initial_real {X : ι → Ω → ℝ} (hX : IsLocalMartingale X 𝓕 P)
    (hX_pred : IsStronglyPredictable 𝓕 X)
    (hX_var : ∀ ω, LocallyBoundedVariationOn (X · ω) univ) : X ≡ᵐ[P] fun _ ↦ X ⊥ := by
  obtain ⟨τ, hτ, h⟩ := locally_iff_stopIndicator.1 (isLocalMartingale_iff.1 hX)
  refine indist_of_stopIndicator hτ.tendsto_top fun n ↦ ?_
  have hpred : IsStronglyPredictable 𝓕 (stopIndicator (τ n) X) := by
    rw [stopIndicator_eq_indicator']
    exact (hX_pred.stoppedProcess (hτ.isStoppingTime n)).indicator_of_bot
      ((hτ.isStoppingTime n).measurableSet_gt ⊥)
  have := indist_initial_of_martingale (h n).1 hpred (fun ω ↦ ((h n).2 ω).isRightContinuous)
    fun ω ↦ (hX_var ω).stopIndicator
  rwa [stopIndicator_bot, ← stopIndicator_const] at this

/-! ### Banach-valued processes -/

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **A predictable local martingale of finite variation is constant in time**: if its paths have
locally bounded variation, then it is indistinguishable from its initial value. Neither the
variation nor the initial value need be integrable, and no usual conditions are needed. For paths
without jumps, `ProbabilityTheory.Locally.indist_initial_of_boundedVariationOn` gives the same
conclusion without predictability. -/
theorem IsLocalMartingale.indist_initial_of_isStronglyPredictable {X : ι → Ω → E}
    (hX : IsLocalMartingale X 𝓕 P) (hX_pred : IsStronglyPredictable 𝓕 X)
    (hX_var : ∀ ω, LocallyBoundedVariationOn (X · ω) univ) : X ≡ᵐ[P] fun _ ↦ X ⊥ := by
  refine indist_of_ae_isRightContinuous (hX.ae_isCadlag.mono fun _ h ↦ h.isRightContinuous)
    (ae_of_all _ fun _ ↦ continuous_const.isRightContinuous) fun t ↦ ?_
  borelize ι
  have hXm (s : ι) : StronglyMeasurable (X s) := (hX_pred.stronglyAdapted s).mono (𝓕.le s)
  -- It is enough to test against the continuous linear functionals.
  have hzero : X t - X ⊥ =ᵐ[P] 0 := by
    refine ae_eq_zero_of_forall_dual_of_isSeparable ℝ ((hXm t).sub (hXm ⊥)).isSeparable_range
      (fun φ ↦ ?_) (ae_of_all _ mem_range_self)
    have hφ := IsLocalMartingale.indist_initial_real (hX.continuousLinearMap_comp φ)
      (hX_pred.continuous_comp φ.continuous)
      fun ω ↦ φ.lipschitzWith.comp_locallyBoundedVariationOn (hX_var ω)
    filter_upwards [hφ.ae_eq_eval t] with ω hω
    simpa [sub_eq_zero] using hω
  exact (sub_ae_eq_zero _ _).1 hzero

/-- Let `A` and `B` be processes with paths of locally bounded variation and almost surely the same
initial value. If `A - B` is a predictable local martingale, then `A` and `B` are indistinguishable.

Real processes with nondecreasing paths, and differences of two such processes, satisfy the
assumption on the paths, by `MonotoneOn.locallyBoundedVariationOn` and
`LocallyBoundedVariationOn.sub`. -/
theorem IsLocalMartingale.indist_of_isStronglyPredictable_sub {A B : ι → Ω → E}
    (hAB : IsLocalMartingale (A - B) 𝓕 P) (hAB_pred : IsStronglyPredictable 𝓕 (A - B))
    (hA_var : ∀ ω, LocallyBoundedVariationOn (A · ω) univ)
    (hB_var : ∀ ω, LocallyBoundedVariationOn (B · ω) univ) (h_bot : A ⊥ =ᵐ[P] B ⊥) :
    A ≡ᵐ[P] B := by
  filter_upwards [hAB.indist_initial_of_isStronglyPredictable hAB_pred
    fun ω ↦ (hA_var ω).sub (hB_var ω), h_bot] with ω hω h0 t
  simpa [h0, sub_eq_zero] using hω t

/-- **Uniqueness of the decomposition into a local martingale and a predictable process of finite
variation.** If `M + A` and `M' + A'` are indistinguishable, where `M` and `M'` are local
martingales and `A` and `A'` are predictable processes with right-continuous paths of locally
bounded variation and almost surely the same initial value, then `A` and `A'` are
indistinguishable, and so are `M` and `M'`.

For nondecreasing `A` and `A'` this is the uniqueness of the Doob–Meyer decomposition of a local
submartingale. `MeasureTheory.doob_meyer_unique` is the version for martingales. -/
theorem doob_meyer_unique_of_isLocalMartingale {M M' A A' : ι → Ω → E}
    (h : M + A ≡ᵐ[P] M' + A') (hM : IsLocalMartingale M 𝓕 P) (hM' : IsLocalMartingale M' 𝓕 P)
    (hA : IsStronglyPredictable 𝓕 A) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_var : ∀ ω, LocallyBoundedVariationOn (A · ω) univ)
    (hA' : IsStronglyPredictable 𝓕 A') (hA'_rc : ∀ ω, IsRightContinuous (A' · ω))
    (hA'_var : ∀ ω, LocallyBoundedVariationOn (A' · ω) univ) (h_bot : A ⊥ =ᵐ[P] A' ⊥) :
    A ≡ᵐ[P] A' ∧ M ≡ᵐ[P] M' := by
  borelize ι
  have hsub : IsStronglyPredictable 𝓕 (A - A') := hA.sub hA'
  have heq : M' - M ≡ᵐ[P] A - A' := by
    filter_upwards [h] with ω hω t
    have := hω t
    simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
    rw [sub_eq_sub_iff_add_eq_add, ← this, add_comm]
  have hAA' : A ≡ᵐ[P] A' :=
    ((hM'.sub hM).congr hsub.stronglyAdapted (fun ω ↦ ((hA_var ω).isCadlag (hA_rc ω)).sub
      ((hA'_var ω).isCadlag (hA'_rc ω))) heq).indist_of_isStronglyPredictable_sub hsub
        hA_var hA'_var h_bot
  refine ⟨hAA', ?_⟩
  filter_upwards [hAA', h] with ω hω hω' t
  have := hω' t
  simp only [Pi.add_apply, hω t] at this
  exact add_right_cancel this

end ProbabilityTheory
