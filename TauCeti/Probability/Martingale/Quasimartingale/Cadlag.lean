/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Martingale.Quasimartingale.Basic
public import TauCeti.Topology.Order.LimWithin
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.CountableDiscontinuity
import TauCeti.Probability.Martingale.Quasimartingale
import TauCeti.Probability.Process.Alternation
import TauCeti.Probability.Process.RightLimit

/-!
# Càdlàg regularization of real quasimartingales

Let `X` be a real quasimartingale for a finite measure, indexed by a second countable linear order
with a least element. No regularity of its paths is assumed. Along a countable set `T` of times,
almost every path of `X` has nevertheless a limit on each side of every time, simultaneously
(`TauCeti.IsQuasimartingale.ae_forall_exists_tendsto`).

Under the usual conditions, this gives an adapted process `Y`, all of whose paths are càdlàg, such
that `X s → Y t` in probability as `s` decreases to `t`, for every `t`
(`TauCeti.IsQuasimartingale.exists_isCadlag_tendstoInMeasure`). In general `Y` is not a modification
of `X`: a deterministic process of bounded variation is a quasimartingale, and `Y` is then its
right-continuous version. The times at which the two processes agree are known exactly: `Y t = X t`
almost surely if and only if `X` is right-continuous in probability at `t`. This is so at all times
isolated on the right, and outside a countable set of times. In particular, a real quasimartingale
which is right-continuous in probability has a càdlàg modification
(`TauCeti.IsQuasimartingale.exists_isCadlag_ae_eq`).

## Main results

* `TauCeti.IsQuasimartingale.ae_forall_exists_tendsto`: one-sided limits along a countable set, at
  all times simultaneously.
* `TauCeti.IsQuasimartingale.tendstoInMeasure_rightLimWithin` and
  `TauCeti.IsQuasimartingale.rightLimWithin_ae_eq_iff`: the right limits along a countable dense set
  are limits in probability, and agree with the process exactly at the times at which it is
  right-continuous in probability.
* `TauCeti.IsQuasimartingale.countable_not_tendstoInMeasure_nhds`: continuity in probability outside
  a countable set of times.
* `TauCeti.IsQuasimartingale.exists_isCadlag_tendstoInMeasure`: the càdlàg regularization.
* `TauCeti.IsQuasimartingale.exists_isCadlag_ae_eq`: the càdlàg modification of a quasimartingale
  which is right-continuous in probability.

## References

* K. M. Rao, *Quasi-martingales*, Math. Scand. 24 (1969), 79–92.
* S. He, J. Wang, J. Yan, *Semimartingale theory and stochastic calculus*, Science Press and CRC
  Press, 1992, Chapter VIII, §2.

## Provenance

The càdlàg regularization of a real quasimartingale under the usual conditions was formalized
before in brownian-motion (https://github.com/RemyDegenne/brownian-motion, commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0), file
`BrownianMotion/StochasticIntegral/Quasimartingale/CadlagModification.lean` by Kexing Ying, Rohit
Manokaran and Rémy Degenne.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace TauCeti.IsQuasimartingale

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} {X : ι → Ω → ℝ} {T : Set ι}

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]

/-- **One-sided limits of a real quasimartingale along a countable set of times.** Almost surely,
the path of a real quasimartingale along a countable set `T` of times has a limit from the right and
a limit from the left at every time. -/
theorem ae_forall_exists_tendsto (hX : IsQuasimartingale 𝓕 X P) (hT : T.Countable) :
    ∀ᵐ ω ∂P, ∀ t, (∃ y, Tendsto (X · ω) (𝓝[T ∩ Set.Ioi t] t) (𝓝 y)) ∧
      ∃ y, Tendsto (X · ω) (𝓝[T ∩ Set.Iio t] t) (𝓝 y) := by
  -- it is enough to have regular paths up to each time of a countable cofinal set
  obtain ⟨D, hD, hDd, -, hDtop⟩ := exists_countable_dense_bot_top ι
  have hreg : ∀ᵐ ω ∂P, ∀ d ∈ D, ω ∈ regularitySet T X d := by
    refine (ae_ball_iff hD).2 fun d _ ↦ ?_
    obtain ⟨C, hC⟩ := hX.exists_integral_sum_indicator_sub_le d
    exact hX.stronglyAdapted.ae_mem_regularitySet (r := ⊥) hX.integrable
      (fun n s A hs _ ↦ hC n s A hs) hT fun _ _ ↦ bot_le
  filter_upwards [hreg] with ω hω t
  have hR := isRegularityFamily_regularitySet T X
  by_cases ht : IsTop t
  · have : Set.Ioi t = ∅ := Set.eq_empty_of_forall_notMem fun s hs ↦ (ht s).not_gt hs
    exact ⟨by simp [this], hR.exists_tendsto_nhdsLT le_rfl (hω t (hDtop t ht))⟩
  · obtain ⟨u, hu⟩ := not_forall.1 ht
    obtain ⟨d, htd, hd⟩ := hDd.inter_open_nonempty _ isOpen_Ioi ⟨u, not_le.1 hu⟩
    exact ⟨hR.exists_tendsto_nhdsGT htd (hω d hd), hR.exists_tendsto_nhdsLT htd.le (hω d hd)⟩

/-- **The right limits of a real quasimartingale are limits in probability.** Let `T` be a countable
dense set of times. As `s` decreases to `t` among all times, `X s` tends in probability to the right
limit of `X` at `t` along `T`. -/
theorem tendstoInMeasure_rightLimWithin (hX : IsQuasimartingale 𝓕 X P) (hT : T.Countable)
    (hTd : Dense T) (t : ι) :
    TendstoInMeasure P X (𝓝[>] t) fun ω ↦ Function.rightLimWithin (X · ω) T t :=
  MeasureTheory.tendstoInMeasure_rightLimWithin (fun s ↦ (hX.integrable s).aestronglyMeasurable)
    (fun _ hS ↦ (hX.ae_forall_exists_tendsto hS).mono fun _ h ↦ (h t).1) hT hTd

/-- The right limit at `t` of a real quasimartingale along a countable dense set of times is almost
surely its value at `t` if and only if the quasimartingale is right-continuous in probability at
`t`. -/
theorem rightLimWithin_ae_eq_iff (hX : IsQuasimartingale 𝓕 X P) (hT : T.Countable)
    (hTd : Dense T) {t : ι} :
    (fun ω ↦ Function.rightLimWithin (X · ω) T t) =ᵐ[P] X t ↔
      TendstoInMeasure P X (𝓝[>] t) (X t) :=
  MeasureTheory.rightLimWithin_ae_eq_iff (fun s ↦ (hX.integrable s).aestronglyMeasurable)
    (fun _ hS ↦ (hX.ae_forall_exists_tendsto hS).mono fun _ h ↦ (h t).1) hT hTd

/-- **A real quasimartingale is continuous in probability outside a countable set of times**: for
all `t` outside a countable set, `X s → X t` in probability as `s → t`, from both sides. -/
theorem countable_not_tendstoInMeasure_nhds (hX : IsQuasimartingale 𝓕 X P) :
    {t | ¬TendstoInMeasure P X (𝓝 t) (X t)}.Countable :=
  countable_not_tendstoInMeasure_nhds_of_forall_countable
    (fun s ↦ (hX.integrable s).aestronglyMeasurable)
    fun p _ hS ↦ (hX.ae_forall_exists_tendsto hS).mono fun _ h ↦ (h p).1

/-- **Càdlàg regularization of a real quasimartingale.** Under the usual conditions, for every real
quasimartingale `X` there is a strongly adapted process `Y`, all of whose paths are càdlàg, such
that `X s → Y t` in probability as `s` decreases to `t`, for every `t`. Moreover `Y t = X t` almost
surely if and only if `X` is right-continuous in probability at `t`, which holds for all `t` outside
a countable set and for all `t` isolated on the right. -/
theorem exists_isCadlag_tendstoInMeasure [𝓕.IsRightContinuous] [𝓕.IsComplete P]
    (hX : IsQuasimartingale 𝓕 X P) :
    ∃ Y : ι → Ω → ℝ, StronglyAdapted 𝓕 Y ∧ (∀ ω, IsCadlag (Y · ω)) ∧
      (∀ t, TendstoInMeasure P X (𝓝[>] t) (Y t)) ∧
      (∀ t, Y t =ᵐ[P] X t ↔ TendstoInMeasure P X (𝓝[>] t) (X t)) ∧
      {t | ¬Y t =ᵐ[P] X t}.Countable :=
  hX.stronglyAdapted.exists_isCadlag_tendstoInMeasure fun _ hS ↦ hX.ae_forall_exists_tendsto hS

/-- **Càdlàg modification of a real quasimartingale.** Under the usual conditions, a real
quasimartingale which is right-continuous in probability at every time has a strongly adapted
modification all of whose paths are càdlàg. -/
theorem exists_isCadlag_ae_eq [𝓕.IsRightContinuous] [𝓕.IsComplete P]
    (hX : IsQuasimartingale 𝓕 X P) (hright : ∀ t, TendstoInMeasure P X (𝓝[>] t) (X t)) :
    ∃ Y : ι → Ω → ℝ, StronglyAdapted 𝓕 Y ∧ (∀ ω, IsCadlag (Y · ω)) ∧ ∀ t, Y t =ᵐ[P] X t :=
  hX.stronglyAdapted.exists_isCadlag_ae_eq (fun _ hS ↦ hX.ae_forall_exists_tendsto hS) hright

end TauCeti.IsQuasimartingale
