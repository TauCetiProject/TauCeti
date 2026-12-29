/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Quasimartingale.Basic
public import TauCeti.Probability.Process.RightLimit
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.CountableDiscontinuity
import TauCeti.Probability.Martingale.Quasimartingale
import TauCeti.Probability.Martingale.Quasimartingale.Indicator
import TauCeti.Probability.Martingale.Quasimartingale.StoppedValue
import TauCeti.Topology.Order.LeftRight

/-!
# Càdlàg regularization of real quasimartingales

Let `X` be a real quasimartingale for a finite measure, indexed by a linear order with a least
element. The paths of `X` need not have any regularity, but along a countable set `T` of times
almost every path has limits from the right and from the left at all times simultaneously. This is
the regularity of the paths of a real process whose strategies holding one unit or nothing have
bounded mean gains, a bound which every real quasimartingale satisfies.

Suppose now that `T` accumulates at `t` from the right, unless `t` is isolated on the right; this
holds for all `t` if `T` is dense. The variable `X s` tends in probability to the right limit of `X`
at `t` along `T` as `s` decreases to `t` through all times, not only those of `T`. So the right
limit at `t` does not depend on `T`, up to a null set. It is almost surely `X t` exactly when `X` is
right-continuous in probability at `t`. If the order topology is second countable, this holds for
each `t` outside a countable set. The countable set cannot be avoided: on `ℝ≥0`, the deterministic
submartingale `X t = 1_{t > 1}` has right limit `1` at time `1`, where its value is `0`.

Under the usual conditions, the right limits can be corrected on a null set into an adapted process
all of whose paths are càdlàg, the regularization of `X`. So `X` has a càdlàg modification if and
only if it is right-continuous in probability at every time.

## Main statements

* `TauCeti.IsQuasimartingale.ae_forall_exists_tendsto_nhdsGT`,
  `TauCeti.IsQuasimartingale.ae_forall_exists_tendsto_nhdsLT`: one-sided limits at all times along a
  countable set of times.
* `TauCeti.IsQuasimartingale.integrable_rightLimWithin`: integrability of the right limits.
* `TauCeti.IsQuasimartingale.countable_not_tendstoInMeasure_nhds`: continuity in probability outside
  a countable set of times.
* `TauCeti.IsQuasimartingale.tendstoInMeasure_nhdsGT_rightLimWithin`,
  `TauCeti.IsQuasimartingale.rightLimWithin_ae_eq_iff_tendstoInMeasure`,
  `TauCeti.IsQuasimartingale.countable_not_rightLimWithin_ae_eq`: comparison of the right limits
  with the process.
* `TauCeti.IsQuasimartingale.exists_isCadlag_tendstoInMeasure_nhdsGT`: the càdlàg regularization.
* `TauCeti.IsQuasimartingale.exists_isCadlag_ae_eq_iff`: existence of a càdlàg modification.

## References

* K. M. Rao, *Quasi-martingales*, Math. Scand. 24 (1969), 79–92.
* C. Dellacherie, P.-A. Meyer, *Probabilities and potential B*, North-Holland, 1982, Chapter VI.
* S. He, J. Wang, J. Yan, *Semimartingale theory and stochastic calculus*, Science Press and CRC
  Press, 1992, Chapter VIII.

A càdlàg modification of real quasimartingales is also constructed in brownian-motion
(https://github.com/RemyDegenne/brownian-motion), file
`BrownianMotion/StochasticIntegral/Quasimartingale/CadlagModification.lean`, by Kexing Ying, Rohit
Manokaran and Rémy Degenne. The statements and proofs of this file were written from the
mathematics.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

namespace IsQuasimartingale

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → ℝ} {P : Measure Ω} {T : Set ι}

variable [TopologicalSpace ι] [IsFiniteMeasure P]

section OrderClosedTopology

variable [OrderClosedTopology ι]

/-- **Right limits of a real quasimartingale.** Along a countable set of times, almost every path of
a real quasimartingale has a limit from the right at all times simultaneously. -/
theorem ae_forall_exists_tendsto_nhdsGT (hX : IsQuasimartingale 𝓕 X P) (hT : T.Countable) :
    ∀ᵐ ω ∂P, ∀ t, ∃ y, Tendsto (X · ω) (𝓝[T ∩ Ioi t] t) (𝓝 y) :=
  hX.stronglyAdapted.ae_forall_exists_tendsto_nhdsGT hX.integrable
    (fun _ t _ ↦ (hX.exists_integral_sum_indicator_sub_le t).imp
      fun _ hC n s A hs _ hst hA ↦ hC n s A hs hst hA) hT

/-- **Left limits of a real quasimartingale.** Along a countable set of times, almost every path of
a real quasimartingale has a limit from the left at all times simultaneously. -/
theorem ae_forall_exists_tendsto_nhdsLT (hX : IsQuasimartingale 𝓕 X P) (hT : T.Countable) :
    ∀ᵐ ω ∂P, ∀ t, ∃ y, Tendsto (X · ω) (𝓝[T ∩ Iio t] t) (𝓝 y) :=
  hX.stronglyAdapted.ae_forall_exists_tendsto_nhdsLT hX.integrable
    (fun _ t _ ↦ (hX.exists_integral_sum_indicator_sub_le t).imp
      fun _ hC n s A hs _ hst hA ↦ hC n s A hs hst hA) hT

end OrderClosedTopology

variable [OrderTopology ι]

/-- The right limits of a real quasimartingale along a countable set of times are integrable. -/
theorem integrable_rightLimWithin (hX : IsQuasimartingale 𝓕 X P) (hT : T.Countable) (t : ι) :
    Integrable (fun ω ↦ Function.rightLimWithin (X · ω) T t) P := by
  rcases eq_or_neBot (𝓝[T ∩ Ioi t] t) with ht | ht
  · simpa only [rightLimWithin_eq_of_eq_bot _ ht] using hX.integrable t
  -- the right limit is the limit along a sequence of times bounded by some `u`
  obtain ⟨u, -, htu⟩ := ht.nonempty_of_mem self_mem_nhdsWithin
  have := hT.isCountablyGenerated_nhdsWithin_inter_Ioi t
  have hle : ∀ᶠ s in 𝓝[T ∩ Ioi t] t, s ≤ u := mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds htu)
  obtain ⟨v, hv, hvu⟩ := exists_seq_forall_of_frequently hle.frequently
  obtain ⟨C, hC⟩ := hX.boundedVariation u
  refine (hX.stronglyAdapted.integrable_and_integral_norm_le_of_tendsto_stoppedValue
    (fun s _ ↦ hX.integrable s) hC (l := atTop) (σ := fun n _ ↦ (v n : WithTop ι))
    (fun n ↦ isStoppingTime_const 𝓕 (v n)) (fun n ↦ (Set.finite_range_const).countable)
    (fun n ↦ .of_forall fun _ ↦ WithTop.coe_le_coe.2 (hvu n)) ?_).1
  filter_upwards [hX.ae_forall_exists_tendsto_nhdsGT hT] with ω hω
  simpa [stoppedValue, Function.comp_def] using
    (tendsto_rightLimWithin_of_tendsto (hω t)).comp hv

/-- A real quasimartingale tends in probability, from the right at a time `t`, to its right limit
along any countable set of times which accumulates at `t` from the right, unless `t` is isolated on
the right. A countable dense set of times has this property at every `t`. -/
theorem tendstoInMeasure_nhdsGT_rightLimWithin (hX : IsQuasimartingale 𝓕 X P) (hT : T.Countable)
    {t : ι} (hTt : (𝓝[>] t).NeBot → (𝓝[T ∩ Ioi t] t).NeBot) :
    TendstoInMeasure P X (𝓝[>] t) fun ω ↦ Function.rightLimWithin (X · ω) T t :=
  MeasureTheory.tendstoInMeasure_nhdsGT_rightLimWithin
    (fun s ↦ (hX.integrable s).aestronglyMeasurable)
    (fun _ hS ↦ (hX.ae_forall_exists_tendsto_nhdsGT hS).mono fun _ hω ↦ hω t) hT hTt

/-- Let `T` be a countable set of times which accumulates at `t` from the right, unless `t` is
isolated on the right; a countable dense set has this property at every `t`. The right limit at `t`
of a real quasimartingale along `T` is almost surely its value at `t` if and only if it is
right-continuous in probability at `t`. -/
theorem rightLimWithin_ae_eq_iff_tendstoInMeasure (hX : IsQuasimartingale 𝓕 X P)
    (hT : T.Countable) {t : ι} (hTt : (𝓝[>] t).NeBot → (𝓝[T ∩ Ioi t] t).NeBot) :
    (fun ω ↦ Function.rightLimWithin (X · ω) T t) =ᵐ[P] X t ↔
      TendstoInMeasure P X (𝓝[>] t) (X t) :=
  MeasureTheory.rightLimWithin_ae_eq_iff_tendstoInMeasure
    (fun s ↦ (hX.integrable s).aestronglyMeasurable)
    (fun _ hS ↦ (hX.ae_forall_exists_tendsto_nhdsGT hS).mono fun _ hω ↦ hω t) hT hTt

variable [SecondCountableTopology ι]

/-- **A real quasimartingale is continuous in probability outside a countable set of times**: for
all `t` outside a countable set, `X s → X t` in measure as `s → t`, from both sides. -/
theorem countable_not_tendstoInMeasure_nhds (hX : IsQuasimartingale 𝓕 X P) :
    {t | ¬TendstoInMeasure P X (𝓝 t) (X t)}.Countable :=
  countable_not_tendstoInMeasure_nhds_of_forall_countable
    (fun t ↦ (hX.integrable t).aestronglyMeasurable)
    fun p _ hS ↦ (hX.ae_forall_exists_tendsto_nhdsGT hS).mono fun _ hω ↦ hω p

/-- For each time outside a countable set, the right limit of a real quasimartingale along a
countable set of times almost surely equals the process at that time. The null set may depend on the
time. -/
theorem countable_not_rightLimWithin_ae_eq (hX : IsQuasimartingale 𝓕 X P) (hT : T.Countable) :
    {t | ¬(fun ω ↦ Function.rightLimWithin (X · ω) T t) =ᵐ[P] X t}.Countable :=
  hX.countable_not_tendstoInMeasure_nhds.mono fun t ↦ mt fun hcont ↦
    have := hT.isCountablyGenerated_nhdsWithin_inter_Ioi t
    (hcont.mono nhdsWithin_le_nhds).rightLimWithin_ae_eq <|
      (hX.ae_forall_exists_tendsto_nhdsGT hT).mono fun _ hω ↦ hω t

variable [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- **Càdlàg regularization of a real quasimartingale.** Under the usual conditions, a real
quasimartingale `X` has a regularization `Y`: an adapted integrable process, all of whose paths are
càdlàg, such that `X s → Y t` in probability as `s` decreases to `t`, for every `t`. For all `t`
outside a countable set, `Y t = X t` almost surely; this holds exactly at the times `t` at which `X`
is right-continuous in probability, in particular at the times isolated on the right. -/
theorem exists_isCadlag_tendstoInMeasure_nhdsGT (hX : IsQuasimartingale 𝓕 X P) :
    ∃ Y : ι → Ω → ℝ, StronglyAdapted 𝓕 Y ∧ (∀ t, Integrable (Y t) P) ∧
      (∀ ω, IsCadlag (Y · ω)) ∧ (∀ t, TendstoInMeasure P X (𝓝[>] t) (Y t)) ∧
      {t | ¬Y t =ᵐ[P] X t}.Countable ∧
      ∀ t, Y t =ᵐ[P] X t ↔ TendstoInMeasure P X (𝓝[>] t) (X t) := by
  obtain ⟨T, hT, hTd, hT'⟩ := TopologicalSpace.exists_countable_dense_forall_nhdsGT_eq_bot_mem ι
  obtain ⟨Y, hY, hcad, hYX⟩ := hX.stronglyAdapted.exists_isCadlag_ae_eq_rightLimWithin hT hTd hT'
    (hX.ae_forall_exists_tendsto_nhdsGT hT) (hX.ae_forall_exists_tendsto_nhdsLT hT)
  have hYt (t : ι) : Y t =ᵐ[P] fun ω ↦ Function.rightLimWithin (X · ω) T t :=
    hYX.mono fun ω hω ↦ hω t
  have hiff (t : ι) : Y t =ᵐ[P] X t ↔
      (fun ω ↦ Function.rightLimWithin (X · ω) T t) =ᵐ[P] X t :=
    (hYt t).congr_left
  refine ⟨Y, hY, fun t ↦ (hX.integrable_rightLimWithin hT t).congr (hYt t).symm, hcad,
    fun t ↦ (hX.tendstoInMeasure_nhdsGT_rightLimWithin hT
      fun _ ↦ hTd.nhdsWithin_inter_Ioi_neBot).congr_right (hYt t).symm, ?_,
    fun t ↦ (hiff t).trans (hX.rightLimWithin_ae_eq_iff_tendstoInMeasure hT
      fun _ ↦ hTd.nhdsWithin_inter_Ioi_neBot)⟩
  simpa only [hiff] using hX.countable_not_rightLimWithin_ae_eq hT

/-- **Càdlàg modification of a real quasimartingale.** Under the usual conditions, a real
quasimartingale has a modification all of whose paths are càdlàg if and only if it is
right-continuous in probability at every time. The modification is a quasimartingale. -/
theorem exists_isCadlag_ae_eq_iff (hX : IsQuasimartingale 𝓕 X P) :
    (∃ Y : ι → Ω → ℝ, IsQuasimartingale 𝓕 Y P ∧ (∀ ω, IsCadlag (Y · ω)) ∧ ∀ t, Y t =ᵐ[P] X t) ↔
      ∀ t, TendstoInMeasure P X (𝓝[>] t) (X t) := by
  constructor
  · rintro ⟨Y, -, hcad, hYX⟩ t
    obtain ⟨T, hT, hTd, hT'⟩ := TopologicalSpace.exists_countable_dense_forall_nhdsGT_eq_bot_mem ι
    refine (hX.rightLimWithin_ae_eq_iff_tendstoInMeasure hT
      fun _ ↦ hTd.nhdsWithin_inter_Ioi_neBot).1 (.trans ?_ (hYX t))
    filter_upwards [ae_forall_eq_rightLimWithin hT hTd hT'
      (.of_forall fun ω ↦ (hcad ω).isRightContinuous) fun s _ ↦ hYX s] with ω hω using (hω t).symm
  · intro h
    obtain ⟨Y, hY, -, hcad, -, -, hYX⟩ := hX.exists_isCadlag_tendstoInMeasure_nhdsGT
    have hmod (t : ι) : Y t =ᵐ[P] X t := (hYX t).2 (h t)
    exact ⟨Y, .of_forall_exists_ae_eq hY fun _ ↦ ⟨X, hX, fun s _ ↦ hmod s⟩, hcad, hmod⟩

end IsQuasimartingale

end TauCeti
