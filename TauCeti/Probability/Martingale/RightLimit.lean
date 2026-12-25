/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Process.RightLimit
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Martingale.Convergence
import TauCeti.Probability.Martingale.MaximalInequality.Basic
import TauCeti.Probability.Martingale.Quasimartingale
import TauCeti.Probability.Martingale.TotallyBounded
import TauCeti.Probability.Process.Filtration.RightCont
import TauCeti.Topology.Order.LeftRight

/-!
# Right limits of martingales along a countable set of times

Let `X` be a martingale with values in a Banach space, for a filtration `ℱ` indexed by a linear
order and a finite measure `μ`, and let `T` be a countable set of times. For `t < u`, almost surely,
`X s` tends to the conditional expectation `μ[X u | ℱ.rightCont t]` as `s ∈ T` decreases to `t`.
This determines the right limit at `t` along `T` when `T` accumulates at `t` from the right;
otherwise there is nothing to converge along, and `Function.rightLimWithin` takes the value `X t`.
No regularity of the paths is assumed, and neither separability nor the Radon–Nikodým property of
the space.

If `ℱ` is right-continuous, the right limit is almost surely `X t` in both cases: the process of the
right limits of `X` along `T` is a modification of `X`. Under the usual conditions, if `T` is dense
and contains every time isolated on the right, and if almost every path of `X` has one-sided limits
along `T` at all times simultaneously, this gives a càdlàg modification.

The paths do have these limits. For a real submartingale this follows from the upcrossing
inequality, which has no analogue in a Banach space. But the paths of `X` along `T` are almost
surely relatively compact up to every time, so their convergence can be tested on the real
submartingales `‖X - e‖`, for `e` in a countable set. Hence every martingale on a second countable
linear order has a càdlàg modification under the usual conditions.

## Main results

* `MeasureTheory.Martingale.ae_tendsto_condExp_rightCont`: the almost sure convergence as time
  decreases to `t` along a countable set.
* `MeasureTheory.Martingale.rightLimWithin_ae_eq`: for a right-continuous filtration, the right
  limit at `t` is almost surely `X t`.
* `MeasureTheory.Martingale.exists_isCadlag_ae_eq`: the càdlàg modification, for a given set `T`
  along which the paths have one-sided limits.
* `MeasureTheory.Martingale.exists_isCadlag_modification`: the càdlàg modification of an arbitrary
  martingale with values in a Banach space.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, Springer, 1991,
  Chapter 1, §1.3 (Continuous-Time Martingales).

## Provenance

The existence of the one-sided limits, by the relative compactness of the paths and the real
submartingales `‖X - e‖`, and the statement of
`MeasureTheory.Martingale.exists_isCadlag_modification` follow brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/StochasticIntegral/Quasimartingale/CadlagModificationBanach.lean` by Rémy Degenne,
declaration `Martingale.exists_isCadlag_modification`. The proofs are not copied, and the set of
times here need not have a least element.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Martingale

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ι mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {X : ι → Ω → E} {T : Set ι} {t u : ι}

/-- Doob's maximal inequality for the oscillation on the right of `t`: if `Z` is known in the
right-continuous past of `t`, the probability that `‖X s - Z‖ ≥ ε` for times `s` of `T` arbitrarily
close to `t` on its right is at most `‖X w - Z‖₁ / ε`, for any `w > t`. -/
private theorem mul_measure_not_eventually_norm_sub_lt_le (hX : Martingale X ℱ μ)
    (hT : T.Countable) {w : ι} (htw : t < w) {Z : Ω → E}
    (hZ : StronglyMeasurable[ℱ.rightCont t] Z) (hZi : Integrable Z μ) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * μ {ω | ¬∀ᶠ s in 𝓝[T ∩ Ioi t] t, ‖X s ω - Z ω‖ < ε} ≤ eLpNorm (X w - Z) 1 μ := by
  -- The martingale `N` closed by `X w - Z` agrees with `X - Z` on `S = T ∩ (t, w]`.
  let S : Set ι := T ∩ Ioc t w
  have hScount : S.Countable := hT.mono inter_subset_left
  have hS : S ∈ 𝓝[T ∩ Ioi t] t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htw)]
      with s hs hsw using ⟨hs.1, hs.2, hsw.le⟩
  let N (s : ι) : Ω → E := μ[X w - Z | ℱ s]
  have hD : Integrable (X w - Z) μ := (hX.integrable w).sub hZi
  have hN : ∀ᵐ ω ∂μ, ∀ s ∈ S, N s ω = X s ω - Z ω := by
    refine (ae_ball_iff hScount).2 fun s hs ↦ ?_
    have hZs : μ[Z | ℱ s] = Z :=
      condExp_of_stronglyMeasurable (ℱ.le s) (hZ.mono (ℱ.rightCont_le_of_lt hs.2.1)) hZi
    filter_upwards [condExp_sub (hX.integrable w) hZi (ℱ s), hX.condExp_ae_eq hs.2.2]
      with ω h₁ h₂
    simp only [N]
    rw [h₁, Pi.sub_apply, h₂, hZs]
  have hNw : N w = X w - Z := condExp_of_stronglyMeasurable (ℱ.le w)
    ((hX.stronglyAdapted w).sub (hZ.mono (ℱ.rightCont_le_of_lt htw))) hD
  have hdoob := (martingale_condExp (X w - Z) ℱ μ).submartingale_norm
    |>.mul_measure_exists_mem_le_le_setIntegral_of_countable (fun _ _ ↦ norm_nonneg _) ε hScount
      (fun s hs ↦ hs.2.2)
  calc (ε : ℝ≥0∞) * μ {ω | ¬∀ᶠ s in 𝓝[T ∩ Ioi t] t, ‖X s ω - Z ω‖ < ε}
      ≤ ε * μ {ω | ∃ s ∈ S, (ε : ℝ) ≤ ‖N s ω‖} := by
        gcongr 1
        refine measure_mono_ae ?_
        filter_upwards [hN] with ω hω hosc
        by_contra hlt
        refine hosc ?_
        filter_upwards [hS] with s hs
        rw [← hω s hs]
        exact not_le.1 fun hle ↦ hlt ⟨s, hs, hle⟩
    _ ≤ ENNReal.ofReal (∫ ω, ‖N w ω‖ ∂μ) := hdoob.trans <| ENNReal.ofReal_le_ofReal <|
        setIntegral_le_integral integrable_condExp.norm (.of_forall fun _ ↦ norm_nonneg _)
    _ = eLpNorm (X w - Z) 1 μ := by rw [hNw, hD.eLpNorm_one_eq_ofReal_integral_norm]

/-- **Right limits of a martingale along a countable set of times.** Let `X` be a martingale with
values in a Banach space, and `T` a countable set of times. For `t < u`, almost surely, `X s`
converges to `μ[X u | ℱ.rightCont t]` as `s ∈ T` decreases to `t`. -/
theorem ae_tendsto_condExp_rightCont (hX : Martingale X ℱ μ) (hT : T.Countable) (htu : t < u) :
    ∀ᵐ ω ∂μ, Tendsto (X · ω) (𝓝[T ∩ Ioi t] t) (𝓝 (μ[X u | ℱ.rightCont t] ω)) := by
  rcases eq_or_neBot (𝓝[T ∩ Ioi t] t) with ht | ht
  · simp [ht]
  set Z : Ω → E := μ[X u | ℱ.rightCont t]
  -- It is enough that, for each `ε > 0`, almost surely `X s` is eventually `ε`-close to `Z`.
  suffices h : ∀ ε : ℝ≥0, 0 < ε → ∀ᵐ ω ∂μ, ∀ᶠ s in 𝓝[T ∩ Ioi t] t, ‖X s ω - Z ω‖ < ε by
    filter_upwards [ae_all_iff.2 fun n : ℕ ↦ h (1 / (n + 1)) (by positivity)] with ω hω
    refine Metric.nhds_basis_ball_inv_nat_succ.tendsto_right_iff.2 fun n _ ↦ ?_
    simpa [dist_eq_norm] using hω n
  intro ε hε
  -- Doob's inequality bounds the exceptional probability by `‖X (w n) - Z‖₁ / ε`, for times `w n`
  -- along which this norm tends to `0`.
  have := hT.isCountablyGenerated_nhdsWithin_inter_Ioi t
  obtain ⟨w, -, hw, -, hwlim⟩ := (memLp_one_iff_integrable.2 (hX.integrable u))
    |>.exists_seq_tendsto_eLpNorm_condExp_rightCont (T := T) (ℱ := ℱ) htu le_rfl
      ENNReal.one_ne_top
  have hzero : Tendsto (fun n ↦ eLpNorm (X (w n) - Z) 1 μ) atTop (𝓝 0) :=
    hwlim.congr fun n ↦ eLpNorm_congr_ae ((hX.condExp_ae_eq (hw n).2.2.le).sub .rfl)
  have hle := le_antisymm (ge_of_tendsto' hzero fun n ↦
    hX.mul_measure_not_eventually_norm_sub_lt_le hT (hw n).2.1 stronglyMeasurable_condExp
      integrable_condExp ε) zero_le
  exact (mul_eq_zero.1 hle).resolve_left (by simpa using hε.ne')

/-- **The right limits of a martingale form a modification.** If the filtration is right-continuous,
the right limit at `t` of a martingale along a countable set of times is almost surely its value at
`t`. -/
theorem rightLimWithin_ae_eq [ℱ.IsRightContinuous] (hX : Martingale X ℱ μ) (hT : T.Countable)
    (t : ι) : (fun ω ↦ Function.rightLimWithin (X · ω) T t) =ᵐ[μ] X t := by
  rcases eq_or_neBot (𝓝[T ∩ Ioi t] t) with ht | ht
  · exact .of_forall fun ω ↦ TauCeti.rightLimWithin_eq_of_eq_bot _ ht
  obtain ⟨u, hu⟩ := ht.nonempty_of_mem self_mem_nhdsWithin
  have hlim := hX.ae_tendsto_condExp_rightCont hT hu.2
  rw [Filtration.IsRightContinuous.eq] at hlim
  filter_upwards [hlim, hX.condExp_ae_eq hu.2.le] with ω hω h
  exact hω.rightLimWithin_eq.trans h

/-- **Càdlàg modification of a martingale.** Assume the usual conditions. Let `T` be a countable
dense set of times which contains the times isolated on the right. A martingale with values in a
Banach space, almost all of whose paths have one-sided limits along `T` at every time, has a
modification which is a martingale and all of whose paths are càdlàg. -/
theorem exists_isCadlag_ae_eq [ℱ.IsRightContinuous] [ℱ.IsComplete μ] (hX : Martingale X ℱ μ)
    (hT : T.Countable) (hTd : Dense T) (hT' : ∀ t, 𝓝[>] t = ⊥ → t ∈ T)
    (hright : ∀ᵐ ω ∂μ, ∀ t, ∃ y, Tendsto (X · ω) (𝓝[T ∩ Ioi t] t) (𝓝 y))
    (hleft : ∀ᵐ ω ∂μ, ∀ t, ∃ y, Tendsto (X · ω) (𝓝[T ∩ Iio t] t) (𝓝 y)) :
    ∃ Y : ι → Ω → E, Martingale Y ℱ μ ∧ (∀ ω, IsCadlag (Y · ω)) ∧ ∀ t, Y t =ᵐ[μ] X t := by
  obtain ⟨Y, hY, hcad, hYX⟩ :=
    hX.stronglyAdapted.exists_isCadlag_ae_eq_rightLimWithin hT hTd hT' hright hleft
  have hmod (t : ι) : Y t =ᵐ[μ] X t :=
    EventuallyEq.trans (hYX.mono fun ω hω ↦ hω t) (hX.rightLimWithin_ae_eq hT t)
  exact ⟨Y, hX.congr hY fun t ↦ (hmod t).symm, hcad, hmod⟩

/-- Along a countable dense set of times, almost every path of a Banach-valued martingale has a
limit on each side of every time. -/
private theorem ae_forall_exists_tendsto_of_dense (hX : Martingale X ℱ μ) (hT : T.Countable)
    (hTd : Dense T) :
    ∀ᵐ ω ∂μ, ∀ t, (∃ y, Tendsto (X · ω) (𝓝[T ∩ Ioi t] t) (𝓝 y)) ∧
      ∃ y, Tendsto (X · ω) (𝓝[T ∩ Iio t] t) (𝓝 y) := by
  -- it is enough to consider the intervals with endpoints in the countable set `S`
  let S : Set ι := T ∪ ({t | IsBot t} ∪ {t | IsTop t})
  have hS : S.Countable :=
    hT.union ((subsingleton_isBot ι).countable.union (subsingleton_isTop ι).countable)
  have hSd : Dense S := hTd.mono subset_union_left
  obtain ⟨D, hD, hlim⟩ := hX.exists_countable_ae_exists_tendsto_iff_forall_norm_sub hT
  have hreg : ∀ᵐ ω ∂μ, ∀ r ∈ S, ∀ d ∈ S, ∀ e ∈ D,
      ω ∈ TauCeti.regularitySet (T ∩ Ici r) (fun t ω ↦ ‖X t ω - e‖) d :=
    (ae_ball_iff hS).2 fun r _ ↦ (ae_ball_iff hS).2 fun d _ ↦ (ae_ball_iff hD).2 fun e _ ↦
      (hX.sub (martingale_const ℱ μ e)).submartingale_norm.ae_mem_regularitySet
        (hT.mono inter_subset_left) inter_subset_right d
  filter_upwards [hlim, hreg] with ω hω hR t
  have hfam (r : ι) (e : E) := TauCeti.isRegularityFamily_regularitySet (T ∩ Ici r)
    (fun t ω ↦ ‖X t ω - e‖)
  constructor
  · obtain ht | ht := (Ioi t).eq_empty_or_nonempty
    · simp [ht]
    obtain ⟨d, hdS, htd⟩ := hSd.exists_mem_open isOpen_Ioi ht
    obtain ⟨r, hrS, hrt⟩ := hSd.exists_le' (fun _ hx ↦ .inr (.inl hx)) t
    have hmem : T ∩ Iic d ∈ 𝓝[T ∩ Ioi t] t := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htd)]
        with s hs hsd using ⟨hs.1, le_of_lt hsd⟩
    refine (hω d _ hmem).2 fun e he ↦ ?_
    have h := (hfam r e).exists_tendsto_nhdsGT htd (hR r hrS d hdS e he)
    rwa [inter_assoc, inter_eq_right.2 (Ioi_subset_Ici hrt)] at h
  · obtain ht | ht := (Iio t).eq_empty_or_nonempty
    · simp [ht]
    obtain ⟨r, hrS, hrt⟩ := hSd.exists_mem_open isOpen_Iio ht
    obtain ⟨d, hdS, htd⟩ := hSd.exists_ge' (fun _ hx ↦ .inr (.inr hx)) t
    have hmem : T ∩ Iic t ∈ 𝓝[T ∩ Iio t] t :=
      mem_of_superset self_mem_nhdsWithin (inter_subset_inter_right T Iio_subset_Iic_self)
    refine (hω t _ hmem).2 fun e he ↦ ?_
    have h := (hfam r e).exists_tendsto_nhdsLT htd (hR r hrS d hdS e he)
    rwa [inter_right_comm, nhdsWithin_inter_of_mem'
      (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hrt))] at h

/-- **Càdlàg modification of a martingale.** Under the usual conditions, every martingale with
values in a Banach space, indexed by a second countable linear order, has a modification which is a
martingale and all of whose paths are càdlàg. -/
theorem exists_isCadlag_modification [SecondCountableTopology ι] [ℱ.IsRightContinuous]
    [ℱ.IsComplete μ] (hX : Martingale X ℱ μ) :
    ∃ Y : ι → Ω → E, Martingale Y ℱ μ ∧ (∀ ω, IsCadlag (Y · ω)) ∧ ∀ t, Y t =ᵐ[μ] X t := by
  obtain ⟨T, hT, hTd, hT'⟩ := TopologicalSpace.exists_countable_dense_forall_nhdsGT_eq_bot_mem ι
  have h := hX.ae_forall_exists_tendsto_of_dense hT hTd
  exact hX.exists_isCadlag_ae_eq hT hTd hT' (h.mono fun _ hω t ↦ (hω t).1)
    (h.mono fun _ hω t ↦ (hω t).2)

end MeasureTheory.Martingale
