/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Indistinguishable
public import Mathlib.Probability.Process.Predictable
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Process.Predictable.StrictPast
public import TauCeti.Probability.Process.StopIndicator
public import TauCeti.Topology.Order.Announces
public import TauCeti.Topology.Order.HasNoJumps
import Mathlib.Topology.Order.AtTopBotIxx
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.Progressive
import TauCeti.Topology.Order.Cadlag.Jumps
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Topology.Order.LeftRightLim
import TauCeti.Topology.Order.LeftStep.Basic

/-!
# The left-limit process

The left-limit process `X₋` of a process `X` indexed by a linear order records the value of each
path just before each time. At a time `t` which covers a time `s`, that is when `s` is the immediate
predecessor of `t`, it is `X s`; at any other time `t` which is not the least one it is the
topological left limit of the path; at the least time `⊥`, it is `X ⊥`. With this convention
`X₋ n = X (n - 1)` on `ℕ`, and `X₋ t = X_{t-}` on `ℝ≥0`. Mathlib's `Function.leftLim` differs from
it at a time `t` with an immediate predecessor, where its value is `X t`.

If the path has a topological left limit at `t`, then `X₋ t` is the limit of `X s` as `s` increases
to `t` in the set of times strictly before `t`, whether `t` has a predecessor or not. This describes
`X₋ t` at every time but the least one.

The left-limit process of a strongly adapted process whose paths have left limits is predictable,
for every second-countable time index. In particular this holds for càdlàg processes, and for every
adapted process in discrete time. Its value at a random time `τ`, on `{τ < ∞}`, is then known
strictly before `τ`.

The jump of `X` at `t` is `X t - X₋ t`, which is `0` at the least time. The jumps of a strongly
adapted càdlàg process form a strongly progressive process, and up to any time each path has only
finitely many jumps of norm larger than a given `c > 0`. The jumps of a strongly predictable process
whose paths have left limits form a strongly predictable process.

## Main definitions

* `MeasureTheory.leftLimProcess X`: the left-limit process `X₋`.

## Main statements

* `MeasureTheory.tendsto_coe_Iio_leftLimProcess`, `MeasureTheory.leftLimProcess_eq_of_tendsto`:
  `X₋ t` is the limit of `X s` along the times `s < t`.
* `MeasureTheory.inseparable_leftLimProcess_of_tendsto`: the same in a preregular space, up to
  inseparability.
* `MeasureTheory.leftLimProcess_eq_pred`: `X₋ t = X (Order.pred t)` in discrete time, and in
  particular `X₋ n = X (n - 1)` on `ℕ` (`MeasureTheory.leftLimProcess_nat`). In densely ordered
  time, `X₋` is given by `Function.leftLim` (`MeasureTheory.leftLimProcess_eq_leftLim`).
* `MeasureTheory.leftLimProcess_mem_of_isClosed`: if `t` is not the least time and the path has a
  left limit at `t`, then `X₋ t` belongs to every closed set which contains the path strictly before
  `t`.
* `MeasureTheory.tendsto_stoppedValue_leftLimProcess`: along times which announce `τ`, the values of
  a path converge to the value of `X₋` at `τ`.
* `MeasureTheory.StronglyAdapted.isStronglyPredictable_leftLimProcess`: the left-limit process of a
  strongly adapted process whose paths have left limits is predictable.
* `MeasureTheory.StronglyAdapted.stronglyMeasurable_indicator_stoppedValue_leftLimProcess`: the
  value of the left-limit process at a random time `τ`, on `{τ < ∞}`, is strongly measurable for
  the strict past of `τ`.
* `MeasureTheory.stopIndicator_sub_leftLimProcess`: the jumps of `1_{τ > ⊥} X^τ` are the jumps of
  `X` up to `τ`.
* `MeasureTheory.StronglyAdapted.isStronglyProgressive_jump`: the jumps of a strongly adapted càdlàg
  process form a strongly progressive process.
* `MeasureTheory.IsStronglyPredictable.isStronglyPredictable_jump`: the jumps of a strongly
  predictable process whose paths have left limits form a strongly predictable process.
* `IsCadlag.hasNoJumps_iff_leftLimProcess_eq`: a càdlàg path has no jumps
  (`TauCeti.HasNoJumps`) if and only if it is equal to its left-limit process.
* `IsCadlag.finite_setOf_lt_dist_leftLimProcess`, `IsCadlag.finite_setOf_lt_norm_jump`: up to any
  time, a càdlàg path has only finitely many jumps of size larger than `c > 0`, for values in a
  pseudometric space and in a seminormed group.

## References

* C. Dellacherie and P.-A. Meyer, *Probabilities and Potential*, Chapter IV.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter 3.

## Provenance

The statements on the values of the left-limit process and on its predictability are adapted from
the file `BrownianMotion/StochasticIntegral/LeftLimitProcess.lean` by Rémy Degenne of the
[brownian-motion](https://github.com/RemyDegenne/brownian-motion) project, Copyright (c) 2026 Rémy
Degenne, Apache 2.0, at commit `3d15729500be9c7306cd6afa050b24e05d0d98f5`. There the process has
values in a normed group and is defined by subtracting the jumps from `X`; here it has values in a
topological space.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {ι Ω E F G : Type*} [LinearOrder ι]

section Values

variable [TopologicalSpace E] {X : ι → Ω → E} {s t : ι} {ω : Ω}

open Classical in
/-- The **left-limit process** `X₋` of a process `X`. At a time `t` which covers a time `s` it is
`X s`, and at any other time it is `Function.leftLim` of the path: the topological left limit of the
path at `t` if `t` is not the least time and this limit exists, and `X t` otherwise. On `ℕ`,
`X₋ n = X (n - 1)`. -/
noncomputable def leftLimProcess (X : ι → Ω → E) : ι → Ω → E :=
  fun t ω ↦ if h : ∃ s, s ⋖ t then X h.choose ω else Function.leftLim (X · ω) t

/-- At a time `t` which covers `s`, the left-limit process is the value of the process at `s`. -/
theorem leftLimProcess_of_covBy (h : s ⋖ t) (X : ι → Ω → E) : leftLimProcess X t = X s := by
  have h' : ∃ s, s ⋖ t := ⟨s, h⟩
  ext ω
  rw [leftLimProcess, dite_eq_left h', h'.choose_spec.unique_left h]

/-- At a time without an immediate predecessor, the left-limit process is the strict left limit of
the path in the sense of Mathlib. -/
theorem leftLimProcess_of_not_covBy (h : ∀ s, ¬ s ⋖ t) (X : ι → Ω → E) (ω : Ω) :
    leftLimProcess X t ω = Function.leftLim (X · ω) t :=
  dite_eq_right (not_exists.2 h)

/-- In densely ordered time, the left-limit process is the strict left limit of the paths in the
sense of Mathlib. -/
theorem leftLimProcess_eq_leftLim [DenselyOrdered ι] (X : ι → Ω → E) :
    leftLimProcess X = fun t ω ↦ Function.leftLim (X · ω) t :=
  funext₂ fun _ ω ↦ leftLimProcess_of_not_covBy (fun _ ↦ not_covBy_of_denselyOrdered) X ω

/-- At the least time, the left-limit process is the process itself. -/
theorem leftLimProcess_of_isMin (ht : IsMin t) (X : ι → Ω → E) : leftLimProcess X t = X t := by
  ext ω
  rw [leftLimProcess_of_not_covBy (fun _ h ↦ ht.not_lt h.lt), leftLim_eq_of_isBot ht.isBot]

/-- At the bottom time, the left-limit process is the process itself. -/
@[simp]
theorem leftLimProcess_bot [OrderBot ι] (X : ι → Ω → E) : leftLimProcess X ⊥ = X ⊥ :=
  leftLimProcess_of_isMin isMin_bot X

/-- In discrete time, that is when every time but the least one has an immediate predecessor, the
left-limit process at time `t` is the process at the predecessor of `t`. -/
theorem leftLimProcess_eq_pred [PredOrder ι] (X : ι → Ω → E) (t : ι) :
    leftLimProcess X t = X (Order.pred t) := by
  by_cases ht : IsMin t
  · rw [leftLimProcess_of_isMin ht, ht.pred_eq]
  · exact leftLimProcess_of_covBy (Order.pred_covBy_of_not_isMin ht) X

/-- On `ℕ`, the left-limit process at time `n` is the process at time `n - 1`. -/
@[simp]
theorem leftLimProcess_nat (X : ℕ → Ω → E) (n : ℕ) : leftLimProcess X n = X (n - 1) := by
  rw [leftLimProcess_eq_pred, Order.pred_eq_sub_one]

/-- The value of the left-limit process at time `t` depends only on the path up to time `t`. -/
theorem leftLimProcess_congr {Y : ι → Ω → E} {ω' : Ω} (h : ∀ s ≤ t, X s ω = Y s ω') :
    leftLimProcess X t ω = leftLimProcess Y t ω' := by
  by_cases hcov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := hcov
    simpa only [leftLimProcess_of_covBy hs] using h s hs.le
  · rw [leftLimProcess_of_not_covBy (not_exists.1 hcov),
      leftLimProcess_of_not_covBy (not_exists.1 hcov), TauCeti.leftLim_congr h]

/-- A process constant in time is its own left-limit process. -/
@[simp]
theorem leftLimProcess_const [T2Space E] (Y : Ω → E) :
    leftLimProcess (fun _ : ι ↦ Y) = fun _ ↦ Y := by
  ext t ω
  by_cases hcov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := hcov
    rw [leftLimProcess_of_covBy hs]
  · let _ : TopologicalSpace ι := Preorder.topology ι
    have : OrderTopology ι := ⟨rfl⟩
    rw [leftLimProcess_of_not_covBy (not_exists.1 hcov)]
    exact (continuousWithinAt_const (b := Y ω)).leftLim_eq

/-- Indistinguishable processes have indistinguishable left-limit processes. -/
protected theorem _root_.ProbabilityTheory.Indistinguishable.leftLimProcess
    {_ : MeasurableSpace Ω} {P : Measure Ω} {Y : ι → Ω → E} (h : X ≡ᵐ[P] Y) :
    leftLimProcess X ≡ᵐ[P] leftLimProcess Y := by
  filter_upwards [h] with ω hω t using leftLimProcess_congr fun s _ ↦ hω s

end Values

section Limit

variable [TopologicalSpace ι] [OrderTopology ι] [TopologicalSpace E] {X : ι → Ω → E} {t : ι}
  {ω : Ω}

/-- If a path has a left limit at `t`, then the left-limit process at `t` is the limit of the path
along the times strictly before `t`, whether `t` has an immediate predecessor or not. -/
theorem tendsto_coe_Iio_leftLimProcess (hX : ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) :
    Tendsto (fun s : Iio t ↦ X s ω) atTop (𝓝 (leftLimProcess X t ω)) := by
  by_cases hcov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := hcov
    rw [leftLimProcess_of_covBy hs]
    exact hs.tendsto_coe_Iio_atTop (X · ω)
  · rw [leftLimProcess_of_not_covBy (not_exists.1 hcov)]
    exact (tendsto_comp_coe_Iio_atTop (not_exists.1 hcov)).2 (tendsto_leftLim_of_tendsto hX)

/-- Let `ω` be a sample point at which the times `σ n` announce `τ`. If `τ ω = t` is finite and the
path of `X` has a left limit at `t`, then the values of the path at the times `σ n` converge to the
value of the left-limit process at `τ`. -/
theorem tendsto_stoppedValue_leftLimProcess [OrderBot ι] {σ : ℕ → Ω → WithTop ι}
    {τ : Ω → WithTop ι} (h : TauCeti.Announces (σ · ω) (τ ω)) (ht : τ ω = t)
    (hX : ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) :
    Tendsto (fun n ↦ stoppedValue X (σ n) ω) atTop (𝓝 (stoppedValue (leftLimProcess X) τ ω)) := by
  rw [stoppedValue_of_eq ht]
  rw [ht] at h
  rcases eq_bot_or_bot_lt t with rfl | h0
  · have hσ (n : ℕ) : σ n ω = (⊥ : ι) := le_bot_iff.1 (h.le n)
    simp only [stoppedValue_of_eq (hσ _), leftLimProcess_bot]
    exact tendsto_const_nhds
  · have hlt := h.lt (WithTop.coe_lt_coe.2 h0)
    choose u hu using fun n ↦ WithTop.ne_top_iff_exists.1 (hlt n).ne_top
    have hut (n : ℕ) : u n < t := WithTop.coe_lt_coe.1 (hu n ▸ hlt n)
    have hlim : Tendsto (fun n ↦ (⟨u n, hut n⟩ : Iio t)) atTop atTop := by
      refine tendsto_atTop.2 fun x ↦ ?_
      filter_upwards [h.eventually_le (WithTop.coe_lt_coe.2 x.property)] with n hn
      exact Subtype.coe_le_coe.1 (WithTop.coe_le_coe.1 (hu n ▸ hn))
    simp only [stoppedValue_of_eq (hu _).symm]
    exact (tendsto_coe_Iio_leftLimProcess hX).comp hlim

omit [TopologicalSpace ι] [OrderTopology ι] in
/-- In a preregular space, if a path converges to `l` along the times strictly before `t`, and there
are such times, then the left-limit process at `t` is inseparable from `l`. In a Hausdorff space the
two are equal: `MeasureTheory.leftLimProcess_eq_of_tendsto`. -/
theorem inseparable_leftLimProcess_of_tendsto [R1Space E] {l : E} (ht : ¬ IsMin t)
    (h : Tendsto (fun s : Iio t ↦ X s ω) atTop (𝓝 l)) : Inseparable (leftLimProcess X t ω) l := by
  let _ : TopologicalSpace ι := Preorder.topology ι
  have : OrderTopology ι := ⟨rfl⟩
  have : Nonempty (Iio t) := nonempty_subtype.2 (not_isMin_iff.1 ht)
  refine tendsto_nhds_unique_inseparable (tendsto_coe_Iio_leftLimProcess ?_) h
  by_cases hcov : ∃ s, s ⋖ t
  · exact ⟨l, by simp [nhdsLT_eq_bot_iff.2 (.inr hcov)]⟩
  · exact ⟨l, (tendsto_comp_coe_Iio_atTop (not_exists.1 hcov)).1 h⟩

omit [TopologicalSpace ι] [OrderTopology ι] in
/-- If a path converges to `l` along the times strictly before `t`, and there are such times, then
the left-limit process at `t` is `l`. -/
theorem leftLimProcess_eq_of_tendsto [T2Space E] {l : E} (ht : ¬ IsMin t)
    (h : Tendsto (fun s : Iio t ↦ X s ω) atTop (𝓝 l)) : leftLimProcess X t ω = l :=
  (inseparable_leftLimProcess_of_tendsto ht h).eq

/-- At a time which is not isolated on the left, the left-limit process is the topological left
limit of the path. -/
theorem leftLimProcess_eq_of_tendsto_nhdsLT [T2Space E] [(𝓝[<] t).NeBot] {l : E}
    (h : Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) : leftLimProcess X t ω = l := by
  have hcov : ¬ ∃ s, s ⋖ t := fun hs ↦ NeBot.ne ‹_› (nhdsLT_eq_bot_iff.2 (.inr hs))
  rw [leftLimProcess_of_not_covBy (not_exists.1 hcov), leftLim_eq_of_tendsto h]

/-- If a path converges to `l` at `t` from the left, and takes the value `l` at the immediate
predecessor of `t` when there is one, then the left-limit process at `t` is `l`. The time `t` is
not the least one. -/
theorem leftLimProcess_eq_of_tendsto_of_covBy [T2Space E] {l : E} (ht : ¬ IsMin t)
    (h : Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) (hcov : ∀ s, s ⋖ t → X s ω = l) :
    leftLimProcess X t ω = l := by
  by_cases h' : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h'
    rw [leftLimProcess_of_covBy hs, hcov s hs]
  · have : (𝓝[<] t).NeBot := neBot_iff.2 fun hbot ↦
      (nhdsLT_eq_bot_iff.1 hbot).elim (fun hb ↦ ht hb.isMin) h'
    exact leftLimProcess_eq_of_tendsto_nhdsLT h

/-- If a path is left-continuous at `t`, and takes the same value at `t` and at the immediate
predecessor of `t` when there is one, then the left-limit process at `t` is the value of the
path. -/
theorem leftLimProcess_eq_self [T2Space E] (hX : ContinuousWithinAt (X · ω) (Iio t) t)
    (hcov : ∀ s, s ⋖ t → X t ω = X s ω) : leftLimProcess X t ω = X t ω := by
  by_cases h : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h
    rw [leftLimProcess_of_covBy hs, hcov s hs]
  · rw [leftLimProcess_of_not_covBy (not_exists.1 h)]
    exact (continuousWithinAt_Iio_iff_Iic.1 hX).leftLim_eq

/-- At a time `t` which is not the least one, two paths which agree strictly before `t` and have a
left limit at `t` have the same left value at `t`. -/
theorem leftLimProcess_congr_of_lt {Y : ι → Ω → E} {ω' : Ω} (ht : ¬ IsMin t)
    (hX : ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) (h : ∀ s < t, X s ω = Y s ω') :
    leftLimProcess X t ω = leftLimProcess Y t ω' := by
  by_cases hcov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := hcov
    simpa only [leftLimProcess_of_covBy hs] using h s hs.lt
  · have : (𝓝[<] t).NeBot := neBot_iff.2 fun hbot ↦
      (nhdsLT_eq_bot_iff.1 hbot).elim (fun hb ↦ ht hb.isMin) hcov
    rw [leftLimProcess_of_not_covBy (not_exists.1 hcov),
      leftLimProcess_of_not_covBy (not_exists.1 hcov), TauCeti.leftLim_congr_of_lt hX h]

/-- At a time `t` which is not the least one and where the path has a left limit, the left-limit
process belongs to every closed set containing the path strictly before `t`. -/
theorem leftLimProcess_mem_of_isClosed {A : Set E} (hA : IsClosed A) (ht : ¬ IsMin t)
    (hX : ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) (h : ∀ s < t, X s ω ∈ A) :
    leftLimProcess X t ω ∈ A := by
  have : Nonempty (Iio t) := nonempty_subtype.2 (not_isMin_iff.1 ht)
  exact hA.mem_of_tendsto (tendsto_coe_Iio_leftLimProcess hX) (.of_forall fun s ↦ h s s.property)

/-- For a path vanishing at the bottom time and with a left limit at `t`, the extended norm of the
left-limit process at `t` is at most the supremum of the extended norm of the path strictly before
`t`. -/
theorem eNorm_leftLimProcess_le_iSup {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E]
    [OrderBot ι] {X : ι → Ω → E} (hX : ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) (h0 : X ⊥ ω = 0) :
    ‖leftLimProcess X t ω‖ₑ ≤ ⨆ (s) (_ : s < t), ‖X s ω‖ₑ := by
  by_cases ht : IsMin t
  · simp [ht.eq_bot, h0]
  · exact leftLimProcess_mem_of_isClosed (A := {x | ‖x‖ₑ ≤ ⨆ (s) (_ : s < t), ‖X s ω‖ₑ})
      (isClosed_le continuous_eNorm continuous_const) ht hX
      fun s hs ↦ le_iSup₂ (f := fun s (_ : s < t) ↦ ‖X s ω‖ₑ) s hs

/-- Taking the left-limit process commutes with a continuous map, at a time where the path has a
left limit. -/
theorem leftLimProcess_comp [TopologicalSpace F] [T2Space F] {g : E → F} (hg : Continuous g)
    (hX : ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) :
    leftLimProcess (fun t ω ↦ g (X t ω)) t ω = g (leftLimProcess X t ω) := by
  by_cases ht : IsMin t
  · simp only [leftLimProcess_of_isMin ht]
  · exact leftLimProcess_eq_of_tendsto ht
      ((hg.tendsto _).comp (tendsto_coe_Iio_leftLimProcess hX))

/-- Taking the left-limit process commutes with a continuous operation, at a time where both paths
have a left limit. -/
theorem leftLimProcess_comp₂ [TopologicalSpace F] [TopologicalSpace G] [T2Space G]
    {Y : ι → Ω → F} {g : E → F → G} (hg : Continuous g.uncurry)
    (hX : ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) (hY : ∃ l, Tendsto (Y · ω) (𝓝[<] t) (𝓝 l)) :
    leftLimProcess (fun t ω ↦ g (X t ω) (Y t ω)) t ω =
      g (leftLimProcess X t ω) (leftLimProcess Y t ω) := by
  by_cases ht : IsMin t
  · simp only [leftLimProcess_of_isMin ht]
  · exact leftLimProcess_eq_of_tendsto ht ((hg.tendsto (_, _)).comp
      ((tendsto_coe_Iio_leftLimProcess hX).prodMk_nhds (tendsto_coe_Iio_leftLimProcess hY)))

/-- The left-limit process of a sum. -/
theorem leftLimProcess_add [T2Space E] [Add E] [ContinuousAdd E] {Y : ι → Ω → E}
    (hX : ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) (hY : ∃ l, Tendsto (Y · ω) (𝓝[<] t) (𝓝 l)) :
    leftLimProcess (X + Y) t ω = leftLimProcess X t ω + leftLimProcess Y t ω :=
  leftLimProcess_comp₂ continuous_add hX hY

/-- The left-limit process of a difference. -/
theorem leftLimProcess_sub [T2Space E] [Sub E] [ContinuousSub E] {Y : ι → Ω → E}
    (hX : ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) (hY : ∃ l, Tendsto (Y · ω) (𝓝[<] t) (𝓝 l)) :
    leftLimProcess (X - Y) t ω = leftLimProcess X t ω - leftLimProcess Y t ω :=
  leftLimProcess_comp₂ continuous_sub hX hY

/-- The left-limit process of a scalar multiple. -/
theorem leftLimProcess_const_smul [T2Space E] {R : Type*} [SMul R E] [ContinuousConstSMul R E]
    (c : R) (hX : ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) :
    leftLimProcess (c • X) t ω = c • leftLimProcess X t ω :=
  leftLimProcess_comp (continuous_const_smul c) hX

end Limit

section Predictable

variable [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} [TopologicalSpace E]
  [TopologicalSpace.PseudoMetrizableSpace E] {X : ι → Ω → E}

/-- **The left-limit process of a strongly adapted process whose paths have left limits is
predictable.** -/
theorem StronglyAdapted.isStronglyPredictable_leftLimProcess (hX : StronglyAdapted 𝓕 X)
    (hlim : ∀ ω t, ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) :
    IsStronglyPredictable 𝓕 (leftLimProcess X) := by
  obtain ⟨s, -, hs, hs'⟩ := TauCeti.exists_seq_finset_tendsto_leftStep ι
  refine stronglyMeasurable_of_tendsto atTop (fun n ↦ hX.isStronglyPredictable_comp_leftStep (s n))
    (tendsto_pi_nhds.2 fun ⟨t, ω⟩ ↦ ?_)
  simp only [Function.uncurry_apply_pair]
  by_cases hcov : ∃ p, p ⋖ t
  · obtain ⟨p, hp⟩ := hcov
    rw [leftLimProcess_of_covBy hp]
    exact tendsto_const_nhds.congr' ((hs p t hp).mono fun n hn ↦ congrArg (X · ω) hn.symm)
  rcases eq_or_ne t ⊥ with rfl | ht
  · simpa using tendsto_const_nhds
  · rw [leftLimProcess_of_not_covBy (not_exists.1 hcov)]
    exact (tendsto_leftLim_of_tendsto (hlim ω t)).comp (hs' t ht (not_exists.1 hcov))

/-- The left-limit process of a strongly adapted càdlàg process is predictable. -/
theorem StronglyAdapted.isStronglyPredictable_leftLimProcess_of_isCadlag
    (hX : StronglyAdapted 𝓕 X) (hc : ∀ ω, IsCadlag (X · ω)) :
    IsStronglyPredictable 𝓕 (leftLimProcess X) :=
  hX.isStronglyPredictable_leftLimProcess fun ω ↦ (hc ω).tendsto_nhdsLT

/-- The left value `X_{τ-}` of a strongly adapted process `X` whose paths have left limits, at a
random time `τ` and on `{τ < ∞}`, is strongly measurable for the strict past of `τ`. The time `τ`
need not be a stopping time. -/
theorem StronglyAdapted.stronglyMeasurable_indicator_stoppedValue_leftLimProcess [Zero E]
    (hX : StronglyAdapted 𝓕 X) (hlim : ∀ ω t, ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l))
    (τ : Ω → WithTop ι) :
    StronglyMeasurable[𝓕.leftMeasurableSpace τ]
      ({ω | τ ω < ⊤}.indicator (stoppedValue (leftLimProcess X) τ)) := by
  simp only [lt_top_iff_ne_top]
  exact (hX.isStronglyPredictable_leftLimProcess hlim)
    |>.stronglyMeasurable_indicator_stoppedValue_left τ

end Predictable

section Jump

/-- There is no jump at a time `t` if the path converges to its value at `t` along the times
strictly before `t`. -/
theorem eNorm_sub_leftLimProcess_eq_zero_of_tendsto [SeminormedAddCommGroup E] {X : ι → Ω → E}
    {t : ι} {ω : Ω} (h : Tendsto (fun s : Iio t ↦ X s ω) atTop (𝓝 (X t ω))) :
    ‖X t ω - leftLimProcess X t ω‖ₑ = 0 := by
  by_cases ht : IsMin t
  · simp [leftLimProcess_of_isMin ht]
  · rw [← eDist_eq_eNorm_sub]
    exact EMetric.inseparable_iff.1 (inseparable_leftLimProcess_of_tendsto ht h).symm

/-- **The jumps of a stopped process.** The jumps of `1_{τ > ⊥} X^τ` are those of `X` up to the time
`τ`, included, and the stopped process has no jump after `τ`. No regularity of the paths is
needed. -/
theorem stopIndicator_sub_leftLimProcess [OrderBot ι] [TopologicalSpace E] [T2Space E] [AddGroup E]
    (τ : Ω → WithTop ι) (X : ι → Ω → E) (t : ι) (ω : Ω) :
    stopIndicator τ X t ω - leftLimProcess (stopIndicator τ X) t ω =
      if (t : WithTop ι) ≤ τ ω then X t ω - leftLimProcess X t ω else 0 := by
  split_ifs with h
  · rcases eq_or_ne t ⊥ with rfl | ht
    · simp only [leftLimProcess_bot, sub_self]
    · have hle (s : ι) (hs : s ≤ t) : stopIndicator τ X s ω = X s ω :=
        stopIndicator_apply_of_le ((WithTop.coe_lt_coe.2 (bot_lt_iff_ne_bot.2 ht)).trans_le h)
          ((WithTop.coe_le_coe.2 hs).trans h)
      rw [hle t le_rfl, leftLimProcess_congr hle]
  · rw [not_le] at h
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 h.ne_top
    have hrt : r < t := WithTop.coe_lt_coe.1 (hr ▸ h)
    let _ : TopologicalSpace ι := Preorder.topology ι
    have : OrderTopology ι := ⟨rfl⟩
    -- The path is constant on `[r, t]`, where `r = τ ω < t`.
    rw [sub_eq_zero, eq_comm]
    refine leftLimProcess_eq_of_tendsto (not_isMin_iff.2 ⟨r, hrt⟩) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (⟨r, hrt⟩ : Iio t)] with s hs
    exact stopIndicator_apply_eq_of_le (hr ▸ WithTop.coe_le_coe.2 hs) s.property.le

/-- Up to any time, a càdlàg path with values in a pseudometric space has only finitely many jumps
of size `dist (X₋ s) (X s)` larger than `c > 0`. The jump at a time with an immediate predecessor is
measured from the value there. -/
theorem _root_.IsCadlag.finite_setOf_lt_dist_leftLimProcess {ι Ω E : Type*}
    [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [PseudoMetricSpace E] {X : ι → Ω → E} {ω : Ω} (hX : IsCadlag (X · ω)) {c : ℝ} (hc : 0 < c)
    (t : ι) : ({s | c < dist (leftLimProcess X s ω) (X s ω)} ∩ Iic t).Finite :=
  hX.finite_setOf_dist_gt_of_tendsto_coe_Iio
    (fun s _ ↦ tendsto_coe_Iio_leftLimProcess (hX.tendsto_nhdsLT s)) hc

/-- Up to any time, a càdlàg path has only finitely many jumps `X s - X₋ s` of norm larger than
`c > 0`. The jump at a time with an immediate predecessor is measured from the value there. -/
theorem _root_.IsCadlag.finite_setOf_lt_norm_jump {ι Ω E : Type*}
    [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [SeminormedAddCommGroup E] {X : ι → Ω → E} {ω : Ω} (hX : IsCadlag (X · ω)) {c : ℝ} (hc : 0 < c)
    (t : ι) : ({s | c < ‖X s ω - leftLimProcess X s ω‖} ∩ Iic t).Finite := by
  simpa only [dist_eq_norm_sub'] using hX.finite_setOf_lt_dist_leftLimProcess hc t

/-- A càdlàg path has no jumps if and only if it is equal to its left-limit process at every
time. -/
theorem _root_.IsCadlag.hasNoJumps_iff_leftLimProcess_eq [TopologicalSpace ι] [OrderTopology ι]
    [TopologicalSpace E] [T2Space E] {X : ι → Ω → E} {ω : Ω} (hX : IsCadlag (X · ω)) :
    TauCeti.HasNoJumps (X · ω) ↔ ∀ t, X t ω = leftLimProcess X t ω := by
  rw [hX.hasNoJumps_iff]
  refine forall_congr' fun t ↦ ?_
  by_cases hcov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := hcov
    rw [leftLimProcess_of_covBy hs,
      leftLim_eq_of_eq_bot _ (nhdsLT_eq_bot_iff.2 (.inr ⟨s, hs⟩))]
    exact ⟨fun h ↦ h.2 s hs, fun h ↦ ⟨rfl, fun r hr ↦ hr.unique_left hs ▸ h⟩⟩
  · rw [leftLimProcess_of_not_covBy (not_exists.1 hcov), eq_comm]
    exact and_iff_left fun s hs ↦ absurd ⟨s, hs⟩ hcov

/-- The jumps `X t - X₋ t` of a strongly adapted càdlàg process form a strongly progressive
process. -/
theorem StronglyAdapted.isStronglyProgressive_jump [OrderBot ι] [TopologicalSpace ι]
    [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
    {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [AddGroup E] [ContinuousSub E] {X : ι → Ω → E}
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) :
    IsStronglyProgressive 𝓕 fun t ω ↦ X t ω - leftLimProcess X t ω :=
  (hX.isStronglyProgressive_of_isRightContinuous fun ω ↦ (hXc ω).isRightContinuous).sub
    (hX.isStronglyPredictable_leftLimProcess_of_isCadlag hXc).isStronglyProgressive

/-- The jumps `X t - X₋ t` of a strongly predictable process whose paths have left limits form a
strongly predictable process. -/
theorem IsStronglyPredictable.isStronglyPredictable_jump [OrderBot ι] [TopologicalSpace ι]
    [OrderTopology ι] [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [Sub E] [ContinuousSub E]
    {X : ι → Ω → E} (hX : IsStronglyPredictable 𝓕 X)
    (hlim : ∀ ω t, ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) :
    IsStronglyPredictable 𝓕 fun t ω ↦ X t ω - leftLimProcess X t ω :=
  hX.sub (StronglyAdapted.isStronglyPredictable_leftLimProcess hX.stronglyMeasurable_apply hlim)

end Jump

end MeasureTheory
