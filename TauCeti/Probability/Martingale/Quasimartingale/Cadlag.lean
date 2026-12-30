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
import TauCeti.Probability.Martingale.Quasimartingale.Indicator
import TauCeti.Probability.Martingale.Quasimartingale.StoppedValue
import TauCeti.Probability.Process.RightLimit
import TauCeti.Topology.Order.LeftRight

/-!
# Càdlàg regularization of real quasimartingales

Let `X` be a real quasimartingale for a finite measure, indexed by a linear order with a least
element. No regularity of its paths is assumed. Along a countable set `T` of times, almost every
path of `X` has nevertheless a limit on each side of every time, simultaneously
(`TauCeti.IsQuasimartingale.ae_forall_exists_tendsto`).

If the set of times is second countable, then under the usual conditions this gives an adapted
integrable process `Y`, all of whose paths are càdlàg, such that `X s → Y t` in probability as `s`
decreases to `t`, for every `t` (`TauCeti.IsQuasimartingale.exists_isCadlag_tendstoInMeasure`). In
general `Y` is not a modification of `X`: a deterministic step function with one jump, which is not
right-continuous at that jump, is a quasimartingale, and `Y` is its right-continuous regularization,
which differs from it there. The times at which the two processes agree are known exactly:
`Y t = X t` almost surely if and only if `X` is right-continuous in probability at `t`. This is so
at all times isolated on the right, and outside a countable set of times. So a real quasimartingale
has a càdlàg modification if and only if it is right-continuous in probability at every time, and
the modification is then a quasimartingale (`TauCeti.IsQuasimartingale.exists_isCadlag_ae_eq_iff`).

## Main results

* `TauCeti.IsQuasimartingale.ae_forall_exists_tendsto`: one-sided limits along a countable set, at
  all times simultaneously.
* `TauCeti.IsQuasimartingale.tendstoInMeasure_rightLimWithin` and
  `TauCeti.IsQuasimartingale.rightLimWithin_ae_eq_iff`: the right limits along a countable set of
  times which accumulates at `t` from the right are limits in probability, and agree with the
  process at `t` exactly when it is right-continuous in probability there.
* `TauCeti.IsQuasimartingale.integrable_rightLimWithin`: integrability of the right limits.
* `TauCeti.IsQuasimartingale.countable_not_tendstoInMeasure_nhds`: continuity in probability outside
  a countable set of times.
* `TauCeti.IsQuasimartingale.countable_not_rightLimWithin_ae_eq`: the right limits along any
  countable set of times agree with the process outside a countable set of times.
* `TauCeti.IsQuasimartingale.exists_isCadlag_tendstoInMeasure`: the càdlàg regularization.
* `TauCeti.IsQuasimartingale.exists_isCadlag_ae_eq`: the càdlàg modification of a quasimartingale
  which is right-continuous in probability.
* `TauCeti.IsQuasimartingale.exists_isCadlag_ae_eq_iff`: right-continuity in probability is also
  necessary for the existence of a càdlàg modification.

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
  [TopologicalSpace ι]

/-- **One-sided limits of a real quasimartingale along a countable set of times.** Almost surely,
the path of a real quasimartingale along a countable set `T` of times has a limit from the right and
a limit from the left at every time. -/
theorem ae_forall_exists_tendsto [OrderClosedTopology ι] (hX : IsQuasimartingale 𝓕 X P)
    (hT : T.Countable) :
    ∀ᵐ ω ∂P, ∀ t, (∃ y, Tendsto (X · ω) (𝓝[T ∩ Set.Ioi t] t) (𝓝 y)) ∧
      ∃ y, Tendsto (X · ω) (𝓝[T ∩ Set.Iio t] t) (𝓝 y) := by
  have hC (r t : ι) (_ : r < t) := (hX.exists_integral_sum_indicator_sub_le t).imp
    fun _ hC n s A hs (_ : r ≤ s 0) ↦ hC n s A hs
  filter_upwards [hX.stronglyAdapted.ae_forall_exists_tendsto_nhdsGT hX.integrable hC hT,
    hX.stronglyAdapted.ae_forall_exists_tendsto_nhdsLT hX.integrable hC hT] with ω hr hl t
    using ⟨hr t, hl t⟩

variable [OrderTopology ι]

/-- The right limits of a real quasimartingale along a countable set of times are integrable. -/
theorem integrable_rightLimWithin (hX : IsQuasimartingale 𝓕 X P) (hT : T.Countable) (t : ι) :
    Integrable (fun ω ↦ Function.rightLimWithin (X · ω) T t) P := by
  rcases eq_or_neBot (𝓝[T ∩ Set.Ioi t] t) with ht | ht
  · simpa only [rightLimWithin_eq_of_eq_bot _ ht] using hX.integrable t
  -- the right limit is the limit along a sequence of times bounded by some `u`
  obtain ⟨u, -, htu⟩ := ht.nonempty_of_mem self_mem_nhdsWithin
  have := hT.isCountablyGenerated_nhdsWithin_inter_Ioi t
  have hle : ∀ᶠ s in 𝓝[T ∩ Set.Ioi t] t, s ≤ u := mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds htu)
  obtain ⟨v, hv, hvu⟩ := exists_seq_forall_of_frequently hle.frequently
  obtain ⟨C, hC⟩ := hX.boundedVariation u
  refine (hX.stronglyAdapted.integrable_and_integral_norm_le_of_tendsto_stoppedValue
    (fun s _ ↦ hX.integrable s) hC (l := atTop) (σ := fun n _ ↦ (v n : WithTop ι))
    (fun n ↦ isStoppingTime_const 𝓕 (v n)) (fun n ↦ (Set.finite_range_const).countable)
    (fun n ↦ .of_forall fun _ ↦ WithTop.coe_le_coe.2 (hvu n)) ?_).1
  filter_upwards [hX.ae_forall_exists_tendsto hT] with ω hω
  simpa only [stoppedValue_const, Function.comp_def] using
    (tendsto_rightLimWithin_of_tendsto (hω t).1).comp hv

/-- **The right limits of a real quasimartingale are limits in probability.** Let `T` be a countable
set of times which accumulates at `t` from the right, unless `t` is isolated on the right; a
countable dense set has this property at every `t`. As `s` decreases to `t` among all times, `X s`
tends in probability to the right limit of `X` at `t` along `T`. -/
theorem tendstoInMeasure_rightLimWithin (hX : IsQuasimartingale 𝓕 X P) (hT : T.Countable) {t : ι}
    (hTt : (𝓝[>] t).NeBot → (𝓝[T ∩ Set.Ioi t] t).NeBot) :
    TendstoInMeasure P X (𝓝[>] t) fun ω ↦ Function.rightLimWithin (X · ω) T t :=
  MeasureTheory.tendstoInMeasure_rightLimWithin (fun s ↦ (hX.integrable s).aestronglyMeasurable)
    (fun _ hS ↦ (hX.ae_forall_exists_tendsto hS).mono fun _ h ↦ (h t).1) hT hTt

/-- Let `T` be a countable set of times which accumulates at `t` from the right, unless `t` is
isolated on the right; a countable dense set has this property at every `t`. The right limit at `t`
of a real quasimartingale along `T` is almost surely its value at `t` if and only if the
quasimartingale is right-continuous in probability at `t`. -/
theorem rightLimWithin_ae_eq_iff (hX : IsQuasimartingale 𝓕 X P) (hT : T.Countable) {t : ι}
    (hTt : (𝓝[>] t).NeBot → (𝓝[T ∩ Set.Ioi t] t).NeBot) :
    (fun ω ↦ Function.rightLimWithin (X · ω) T t) =ᵐ[P] X t ↔
      TendstoInMeasure P X (𝓝[>] t) (X t) :=
  MeasureTheory.rightLimWithin_ae_eq_iff (fun s ↦ (hX.integrable s).aestronglyMeasurable)
    (fun _ hS ↦ (hX.ae_forall_exists_tendsto hS).mono fun _ h ↦ (h t).1) hT hTt

variable [SecondCountableTopology ι]

/-- **A real quasimartingale is continuous in probability outside a countable set of times**: for
all `t` outside a countable set, `X s → X t` in probability as `s → t`, from both sides. -/
theorem countable_not_tendstoInMeasure_nhds (hX : IsQuasimartingale 𝓕 X P) :
    {t | ¬TendstoInMeasure P X (𝓝 t) (X t)}.Countable :=
  countable_not_tendstoInMeasure_nhds_of_forall_countable
    (fun s ↦ (hX.integrable s).aestronglyMeasurable)
    fun p _ hS ↦ (hX.ae_forall_exists_tendsto hS).mono fun _ h ↦ (h p).1

/-- For each time outside a countable set, the right limit of a real quasimartingale along a
countable set of times almost surely equals the process at that time. The null set may depend on the
time. -/
theorem countable_not_rightLimWithin_ae_eq (hX : IsQuasimartingale 𝓕 X P) (hT : T.Countable) :
    {t | ¬(fun ω ↦ Function.rightLimWithin (X · ω) T t) =ᵐ[P] X t}.Countable :=
  hX.countable_not_tendstoInMeasure_nhds.mono fun t ↦ mt fun hcont ↦
    have := hT.isCountablyGenerated_nhdsWithin_inter_Ioi t
    (hcont.mono nhdsWithin_le_nhds).rightLimWithin_ae_eq <|
      (hX.ae_forall_exists_tendsto hT).mono fun _ h ↦ (h t).1

/-- **Càdlàg regularization of a real quasimartingale.** Under the usual conditions, for every real
quasimartingale `X` there is a strongly adapted integrable process `Y`, all of whose paths are
càdlàg, such that `X s → Y t` in probability as `s` decreases to `t`, for every `t`. Moreover
`Y t = X t` almost surely if and only if `X` is right-continuous in probability at `t`, which holds
for all `t` outside a countable set and for all `t` isolated on the right. -/
theorem exists_isCadlag_tendstoInMeasure [𝓕.IsRightContinuous] [𝓕.IsComplete P]
    (hX : IsQuasimartingale 𝓕 X P) :
    ∃ Y : ι → Ω → ℝ, StronglyAdapted 𝓕 Y ∧ (∀ t, Integrable (Y t) P) ∧ (∀ ω, IsCadlag (Y · ω)) ∧
      (∀ t, TendstoInMeasure P X (𝓝[>] t) (Y t)) ∧
      (∀ t, Y t =ᵐ[P] X t ↔ TendstoInMeasure P X (𝓝[>] t) (X t)) ∧
      {t | ¬Y t =ᵐ[P] X t}.Countable := by
  obtain ⟨Y, hY, hcad, hlim, hiff, hcount⟩ :=
    hX.stronglyAdapted.exists_isCadlag_tendstoInMeasure fun _ hS ↦ hX.ae_forall_exists_tendsto hS
  refine ⟨Y, hY, fun t ↦ ?_, hcad, hlim, hiff, hcount⟩
  rcases eq_or_neBot (𝓝[>] t) with ht | ht
  · exact (hX.integrable t).congr ((hiff t).2 fun ε _ ↦ by simp [ht]).symm
  -- `Y t` is almost surely the right limit along a countable dense set
  obtain ⟨T, hT, hTd⟩ := TopologicalSpace.exists_countable_dense ι
  exact (hX.integrable_rightLimWithin hT t).congr <| tendstoInMeasure_ae_unique
    (hX.tendstoInMeasure_rightLimWithin hT fun _ ↦ hTd.nhdsWithin_inter_Ioi_neBot) (hlim t)

/-- **Càdlàg modification of a real quasimartingale.** Under the usual conditions, a real
quasimartingale which is right-continuous in probability at every time has a strongly adapted
modification all of whose paths are càdlàg. -/
theorem exists_isCadlag_ae_eq [𝓕.IsRightContinuous] [𝓕.IsComplete P]
    (hX : IsQuasimartingale 𝓕 X P) (hright : ∀ t, TendstoInMeasure P X (𝓝[>] t) (X t)) :
    ∃ Y : ι → Ω → ℝ, StronglyAdapted 𝓕 Y ∧ (∀ ω, IsCadlag (Y · ω)) ∧ ∀ t, Y t =ᵐ[P] X t :=
  hX.stronglyAdapted.exists_isCadlag_ae_eq (fun _ hS ↦ hX.ae_forall_exists_tendsto hS) hright

/-- **Existence of a càdlàg modification of a real quasimartingale.** Under the usual conditions, a
real quasimartingale has a modification all of whose paths are càdlàg if and only if it is
right-continuous in probability at every time. The modification is a quasimartingale. -/
theorem exists_isCadlag_ae_eq_iff [𝓕.IsRightContinuous] [𝓕.IsComplete P]
    (hX : IsQuasimartingale 𝓕 X P) :
    (∃ Y : ι → Ω → ℝ, IsQuasimartingale 𝓕 Y P ∧ (∀ ω, IsCadlag (Y · ω)) ∧ ∀ t, Y t =ᵐ[P] X t) ↔
      ∀ t, TendstoInMeasure P X (𝓝[>] t) (X t) := by
  constructor
  · rintro ⟨Y, -, hcad, hYX⟩ t
    obtain ⟨T, hT, hTd, hiso⟩ := TopologicalSpace.exists_countable_dense_forall_nhdsGT_eq_bot_mem ι
    refine (hX.rightLimWithin_ae_eq_iff hT fun _ ↦ hTd.nhdsWithin_inter_Ioi_neBot).1
      (.trans ?_ (hYX t))
    filter_upwards [ae_forall_eq_rightLimWithin hT hTd hiso
      (.of_forall fun ω ↦ (hcad ω).isRightContinuous) fun s _ ↦ hYX s] with ω hω using (hω t).symm
  · intro h
    obtain ⟨Y, hY, hcad, hYX⟩ := hX.exists_isCadlag_ae_eq h
    exact ⟨Y, .of_forall_exists_ae_eq hY fun _ ↦ ⟨X, hX, fun s _ ↦ hYX s⟩, hcad, hYX⟩

end TauCeti.IsQuasimartingale
