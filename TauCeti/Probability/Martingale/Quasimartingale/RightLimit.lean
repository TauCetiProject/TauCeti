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
import TauCeti.Probability.Martingale.Quasimartingale.Rao
import TauCeti.Probability.Martingale.Quasimartingale.StoppedValue
import TauCeti.Topology.Order.LeftRight

/-!
# Càdlàg regularization of real quasimartingales

Let `X` be a real quasimartingale for a finite measure, indexed by a linear order with a least
element. The paths of `X` need not have any regularity, but along a countable set `T` of times
almost every path has limits from the right and from the left at all times simultaneously. Up to a
fixed time `d`, this is the regularity of the paths of submartingales, because `X` stopped at `d` is
a difference of two supermartingales by Rao's decomposition. Countably many times `d` are enough to
reach all times: those of `T`, and the least upper bound of `T` if there is one.

Suppose now that the order topology is second countable and that `T` is dense. The variable `X s`
tends in probability to the right limit of `X` at `t` along `T` as `s` decreases to `t` through all
times, not only those of `T`. So the right limit at `t` does not depend on `T`, up to a null set. It
is almost surely `X t` exactly when `X` is right-continuous in probability at `t`, which holds for
all `t` outside a countable set. The countable set cannot be avoided: on `ℝ≥0`, the deterministic
submartingale `X t = 1_{t > 1}` has right limit `1` at time `1`, where its value is `0`.

Under the usual conditions, the right limits can be corrected on a null set into an adapted process
all of whose paths are càdlàg, the regularization of `X`. So `X` has a càdlàg modification if and
only if it is right-continuous in probability at every time.

## Main statements

* `TauCeti.IsQuasimartingale.congr`: an adapted modification of a quasimartingale, with values in
  any real normed space, is a quasimartingale.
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

/-- One-sided limits along `T` at a time `t` are limits along the times of `T` up to a horizon `d`,
and countably many horizons are enough for all `t`: one after `t` if `T` has times after `t`, and
one at or after `t` if `T` accumulates at `t` from the left. -/
private theorem exists_countable_horizons {ι : Type*} [LinearOrder ι]
    [TopologicalSpace ι] [OrderTopology ι] {T : Set ι} (hT : T.Countable) :
    ∃ D : Set ι, D.Countable ∧ ∀ t, (𝓝[T ∩ Ioi t] t = ⊥ ∨ ∃ d ∈ D, t < d) ∧
      (𝓝[T ∩ Iio t] t = ⊥ ∨ ∃ d ∈ D, t ≤ d) := by
  -- the horizons are the times of `T`, and its least upper bound if there is one
  refine ⟨T ∪ {t | IsLUB T t},
    hT.union (Set.Subsingleton.countable fun _ ha _ hb ↦ ha.unique hb), fun t ↦ ?_⟩
  rcases (T ∩ Ioi t).eq_empty_or_nonempty with h | ⟨d, hdT, htd⟩
  · refine ⟨.inl (by simp [h]), or_iff_not_imp_left.2 fun hne ↦ ⟨t, .inr ⟨?_, ?_⟩, le_rfl⟩⟩
    · exact fun s hs ↦ not_lt.1 fun hts ↦ h.subset ⟨hs, hts⟩
    · intro b hb
      by_contra! hbt
      have : (𝓝[T ∩ Iio t] t).NeBot := ⟨hne⟩
      obtain ⟨s, hbs, hs⟩ :=
        mem_closure_iff.1 (mem_closure_iff_nhdsWithin_neBot.2 this) _ isOpen_Ioi hbt
      exact (hb hs.1).not_gt hbs
  · exact ⟨.inr ⟨d, .inl hdT, htd⟩, .inr ⟨d, .inl hdT, htd.le⟩⟩

namespace IsQuasimartingale

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → ℝ} {P : Measure Ω} {T : Set ι}

section Congr

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An adapted modification of a quasimartingale is a quasimartingale. -/
protected theorem congr {X Y : ι → Ω → F} (hX : IsQuasimartingale 𝓕 X P)
    (hY : StronglyAdapted 𝓕 Y) (h : ∀ t, X t =ᵐ[P] Y t) : IsQuasimartingale 𝓕 Y P where
  stronglyAdapted := hY
  integrable t := (hX.integrable t).congr (h t)
  boundedVariation t := by
    obtain ⟨C, hC⟩ := hX.boundedVariation t
    refine ⟨C, fun V hV ↦ (integral_congr_ae ?_).trans_le (hC V hV)⟩
    have hV' : ∀ᵐ ω ∂P, ∀ p ∈ V.value.support,
        X (min p.1 t) ω = Y (min p.1 t) ω ∧ X (min p.2 t) ω = Y (min p.2 t) ω :=
      (Finset.eventually_all _).2 fun p _ ↦ (h _).and (h _)
    filter_upwards [hV'] with ω hω
    simp only [SimpleProcess.integralEval_apply]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [(hω p hp).1, (hω p hp).2]

end Congr

variable [TopologicalSpace ι] [OrderTopology ι] [IsFiniteMeasure P]

/-- Almost every path of a real quasimartingale has limits along a countable set of times, from the
right at all times before a horizon `d` and from the left at all times up to `d`. -/
private theorem ae_exists_tendsto_of_le (hX : IsQuasimartingale 𝓕 X P) (hT : T.Countable) (d : ι) :
    ∀ᵐ ω ∂P, (∀ t < d, ∃ y, Tendsto (X · ω) (𝓝[T ∩ Ioi t] t) (𝓝 y)) ∧
      ∀ t ≤ d, ∃ y, Tendsto (X · ω) (𝓝[T ∩ Iio t] t) (𝓝 y) := by
  -- up to time `d`, `X` is a difference of supermartingales
  obtain ⟨U, V, hU, hV, -, -, hUV⟩ := hX.exists_supermartingale_sub d
  have hbot : T ⊆ Ici ⊥ := fun _ _ ↦ bot_le
  filter_upwards [hU.neg.ae_mem_regularitySet hT hbot d, hV.neg.ae_mem_regularitySet hT hbot d,
    (ae_ball_iff hT).2 fun s _ ↦ hUV s] with ω hωU hωV hω
  have hlim {S : Set ι} {t : ι} (hS : ∀ᶠ s in 𝓝[T ∩ S] t, s ≤ d)
      (hu : ∃ y, Tendsto ((-U) · ω) (𝓝[T ∩ S] t) (𝓝 y))
      (hv : ∃ y, Tendsto ((-V) · ω) (𝓝[T ∩ S] t) (𝓝 y)) :
      ∃ y, Tendsto (X · ω) (𝓝[T ∩ S] t) (𝓝 y) := by
    obtain ⟨u, hu⟩ := hu
    obtain ⟨v, hv⟩ := hv
    refine ⟨v - u, (hv.sub hu).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin, hS] with s hs hsd
    have := hω s hs.1
    rw [min_eq_left hsd] at this
    simp only [this, Pi.neg_apply, Pi.sub_apply]
    ring
  refine ⟨fun t htd ↦ hlim ?_ ?_ ?_, fun t htd ↦ hlim ?_ ?_ ?_⟩
  · exact mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds htd)
  · exact (isRegularityFamily_regularitySet T _).exists_tendsto_nhdsGT htd hωU
  · exact (isRegularityFamily_regularitySet T _).exists_tendsto_nhdsGT htd hωV
  · exact eventually_nhdsWithin_of_forall fun s hs ↦ hs.2.le.trans htd
  · exact (isRegularityFamily_regularitySet T _).exists_tendsto_nhdsLT htd hωU
  · exact (isRegularityFamily_regularitySet T _).exists_tendsto_nhdsLT htd hωV

/-- **Right limits of a real quasimartingale.** Along a countable set of times, almost every path of
a real quasimartingale has a limit from the right at all times simultaneously. -/
theorem ae_forall_exists_tendsto_nhdsGT (hX : IsQuasimartingale 𝓕 X P) (hT : T.Countable) :
    ∀ᵐ ω ∂P, ∀ t, ∃ y, Tendsto (X · ω) (𝓝[T ∩ Ioi t] t) (𝓝 y) := by
  obtain ⟨D, hD, hDt⟩ := exists_countable_horizons hT
  filter_upwards [(ae_ball_iff hD).2 fun d _ ↦ hX.ae_exists_tendsto_of_le hT d] with ω hω t
  obtain ht | ⟨d, hd, htd⟩ := (hDt t).1
  · simp [ht]
  · exact (hω d hd).1 t htd

/-- **Left limits of a real quasimartingale.** Along a countable set of times, almost every path of
a real quasimartingale has a limit from the left at all times simultaneously. -/
theorem ae_forall_exists_tendsto_nhdsLT (hX : IsQuasimartingale 𝓕 X P) (hT : T.Countable) :
    ∀ᵐ ω ∂P, ∀ t, ∃ y, Tendsto (X · ω) (𝓝[T ∩ Iio t] t) (𝓝 y) := by
  obtain ⟨D, hD, hDt⟩ := exists_countable_horizons hT
  filter_upwards [(ae_ball_iff hD).2 fun d _ ↦ hX.ae_exists_tendsto_of_le hT d] with ω hω t
  obtain ht | ⟨d, hd, htd⟩ := (hDt t).2
  · simp [ht]
  · exact (hω d hd).2 t htd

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

variable [SecondCountableTopology ι]

/-- **A real quasimartingale is continuous in probability outside a countable set of times**: for
all `t` outside a countable set, `X s → X t` in measure as `s → t`, from both sides. -/
theorem countable_not_tendstoInMeasure_nhds (hX : IsQuasimartingale 𝓕 X P) :
    {t | ¬TendstoInMeasure P X (𝓝 t) (X t)}.Countable :=
  countable_not_tendstoInMeasure_nhds_of_forall_countable
    (fun t ↦ (hX.integrable t).aestronglyMeasurable)
    fun p _ hS ↦ (hX.ae_forall_exists_tendsto_nhdsGT hS).mono fun _ hω ↦ hω p

/-- A real quasimartingale tends in probability, from the right at every time `t`, to its right
limit along any countable dense set of times. -/
theorem tendstoInMeasure_nhdsGT_rightLimWithin (hX : IsQuasimartingale 𝓕 X P) (hT : T.Countable)
    (hTd : Dense T) (t : ι) :
    TendstoInMeasure P X (𝓝[>] t) fun ω ↦ Function.rightLimWithin (X · ω) T t :=
  MeasureTheory.tendstoInMeasure_nhdsGT_rightLimWithin
    (fun s ↦ (hX.integrable s).aestronglyMeasurable)
    (fun _ hS ↦ (hX.ae_forall_exists_tendsto_nhdsGT hS).mono fun _ hω ↦ hω t) hT hTd

/-- The right limit at `t` of a real quasimartingale along a countable dense set of times is almost
surely its value at `t` if and only if it is right-continuous in probability at `t`. -/
theorem rightLimWithin_ae_eq_iff_tendstoInMeasure (hX : IsQuasimartingale 𝓕 X P)
    (hT : T.Countable) (hTd : Dense T) (t : ι) :
    (fun ω ↦ Function.rightLimWithin (X · ω) T t) =ᵐ[P] X t ↔
      TendstoInMeasure P X (𝓝[>] t) (X t) :=
  MeasureTheory.rightLimWithin_ae_eq_iff_tendstoInMeasure
    (fun s ↦ (hX.integrable s).aestronglyMeasurable)
    (fun _ hS ↦ (hX.ae_forall_exists_tendsto_nhdsGT hS).mono fun _ hω ↦ hω t) hT hTd

/-- The right limits of a real quasimartingale along a countable dense set of times are almost
surely its values, at all times outside a countable set. -/
theorem countable_not_rightLimWithin_ae_eq (hX : IsQuasimartingale 𝓕 X P) (hT : T.Countable)
    (hTd : Dense T) :
    {t | ¬(fun ω ↦ Function.rightLimWithin (X · ω) T t) =ᵐ[P] X t}.Countable :=
  hX.countable_not_tendstoInMeasure_nhds.mono fun t ↦ mt fun hcont ↦
    (hX.rightLimWithin_ae_eq_iff_tendstoInMeasure hT hTd t).2 (hcont.mono nhdsWithin_le_nhds)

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
    ⟨(hYt t).symm.trans, (hYt t).trans⟩
  refine ⟨Y, hY, fun t ↦ (hX.integrable_rightLimWithin hT t).congr (hYt t).symm, hcad,
    fun t ↦ (hX.tendstoInMeasure_nhdsGT_rightLimWithin hT hTd t).congr_right (hYt t).symm, ?_,
    fun t ↦ (hiff t).trans (hX.rightLimWithin_ae_eq_iff_tendstoInMeasure hT hTd t)⟩
  simpa only [hiff] using hX.countable_not_rightLimWithin_ae_eq hT hTd

/-- **Càdlàg modification of a real quasimartingale.** Under the usual conditions, a real
quasimartingale has a modification all of whose paths are càdlàg if and only if it is
right-continuous in probability at every time. The modification is a quasimartingale. -/
theorem exists_isCadlag_ae_eq_iff (hX : IsQuasimartingale 𝓕 X P) :
    (∃ Y : ι → Ω → ℝ, IsQuasimartingale 𝓕 Y P ∧ (∀ ω, IsCadlag (Y · ω)) ∧ ∀ t, Y t =ᵐ[P] X t) ↔
      ∀ t, TendstoInMeasure P X (𝓝[>] t) (X t) := by
  constructor
  · rintro ⟨Y, -, hcad, hYX⟩ t
    obtain ⟨T, hT, hTd, hT'⟩ := TopologicalSpace.exists_countable_dense_forall_nhdsGT_eq_bot_mem ι
    refine (hX.rightLimWithin_ae_eq_iff_tendstoInMeasure hT hTd t).1 (.trans ?_ (hYX t))
    filter_upwards [ae_forall_eq_rightLimWithin hT hTd hT'
      (.of_forall fun ω ↦ (hcad ω).isRightContinuous) fun s _ ↦ hYX s] with ω hω using (hω t).symm
  · intro h
    obtain ⟨Y, hY, -, hcad, -, -, hYX⟩ := hX.exists_isCadlag_tendstoInMeasure_nhdsGT
    exact ⟨Y, hX.congr hY fun t ↦ ((hYX t).2 (h t)).symm, hcad, fun t ↦ (hYX t).2 (h t)⟩

end IsQuasimartingale

end TauCeti
