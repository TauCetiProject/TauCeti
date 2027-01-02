/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.HittingTime
public import TauCeti.Probability.Process.LeftLimProcess
public import TauCeti.Probability.Process.SingleJump.Basic
public import TauCeti.Probability.Process.StopIndicator
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Probability.Process.StoppedValue.Basic

/-!
# Processes stopped strictly before a random time

For a process `X` and a random time `τ : Ω → WithTop ι`, the process `X^{τ-}` stopped strictly
before `τ`, denoted by `MeasureTheory.stoppedProcessBefore X τ`, is equal to `X` strictly before `τ`
and to the left value `X_{τ-}` of `X` at `τ` from `τ` on. The left value is the value at `τ` of the
left-limit process `MeasureTheory.leftLimProcess X`: at a time with an immediate predecessor it is
the value of the path there, and elsewhere the topological left limit. So in discrete time `X^{τ-}`
is the process `X` stopped at the predecessor of `τ`
(`MeasureTheory.stoppedProcessBefore_eq_stoppedProcess_pred`), which on `ℕ` is `τ - 1`
(`MeasureTheory.stoppedProcessBefore_nat`).

The difference with the stopped process `X^τ` is the jump of `X` at `τ`:
`X^τ = X^{τ-} + (X_τ - X_{τ-}) 1_{[[τ, ∞[[}`
(`MeasureTheory.stoppedProcessBefore_add_singleJump`). The point of removing it is that, for a
path with left limits, a bound of `X` at time `⊥` and strictly before `τ` is a bound of `X^{τ-}` at
all times, whereas the jump of `X` at `τ` may be arbitrarily large. For instance, if `X` has left
limits, the norm of `X ⊥` is at most `c` and `τ` is the first time at which the norm of `X` is at
least `c`, then `X^{τ-}` is bounded by `c`
(`MeasureTheory.norm_stoppedProcessBefore_hittingAfter_le`). This is how a càdlàg process is written
locally as a bounded process plus a process with a single jump, for example in the proof of the
Bichteler–Dellacherie theorem.

## Main definitions

* `MeasureTheory.stoppedProcessBefore X τ`: the process `X^{τ-}` stopped strictly before `τ`.

## Main statements

* `MeasureTheory.stoppedProcessBefore_add_singleJump`: the decomposition of `X^τ`.
* `MeasureTheory.stoppedProcessBefore_of_not_tendsto`: along a path without a left limit at `τ`,
  `X^{τ-}` is `X^τ`.
* `IsCadlag.stoppedProcessBefore`: the paths of `X^{τ-}` are càdlàg if those of `X` are.
* `MeasureTheory.leftLimProcess_stoppedProcessBefore`: for paths with left limits, the left-limit
  process of `X^{τ-}` is the left-limit process of `X`, stopped at `τ`. In particular `X^{τ-}`
  does not jump at `τ` (`MeasureTheory.leftLimProcess_stoppedProcessBefore_of_eq_coe`).
* `MeasureTheory.norm_stoppedProcessBefore_le`: for a path with left limits, a bound of `X` at time
  `⊥` and strictly before `τ` is a bound of `X^{τ-}`.
* `MeasureTheory.norm_stopIndicator_le_add_norm_jump`: hence a bound `c` of `X` strictly before `τ`
  gives the bound `c + ‖X_τ - X_{τ-}‖` of `1_{τ > ⊥} X^τ`, where the jump is zero if `τ = ⊤`.
* `MeasureTheory.StronglyAdapted.stoppedProcessBefore`: `X^{τ-}` is strongly adapted if `X` is
  strongly adapted with left limits and `τ` is a stopping time.

## References

* K. Bichteler, *Stochastic integration and `L^p`-theory of semimartingales*, Ann. Probab. 9 (1981).
* P. E. Protter, *Stochastic Integration and Differential Equations*, 2nd ed., Springer, 2005,
  Chapters II–III.

## Provenance

The statements on the values of `stoppedProcessBefore`, on its càdlàg paths, on the absence of a
jump at `τ` and on its norm are adapted from the file
`BrownianMotion/SemimartingaleIntegral/StoppedProcessBefore.lean` by Rémy Degenne of the
[brownian-motion](https://github.com/RemyDegenne/brownian-motion) project, Copyright (c) 2026 Rémy
Degenne, Apache 2.0, at commit `3d15729500be9c7306cd6afa050b24e05d0d98f5`. There the process has
values in a normed group and is defined as the difference of `X^τ` and a single-jump process; here
it has values in a topological space, and that formula is a theorem.
-/

public section

open Filter Set
open scoped Topology

namespace MeasureTheory

variable {ι Ω E F G : Type*} [LinearOrder ι]

section Values

variable [Nonempty ι] [TopologicalSpace E] {X : ι → Ω → E} {τ : Ω → WithTop ι} {t : ι} {ω : Ω}

/-- The process `X^{τ-}`: the process `X` stopped strictly before the random time `τ`. It is `X`
strictly before `τ`, and the left value `X_{τ-}` of `X` at `τ` from `τ` on. -/
noncomputable def stoppedProcessBefore (X : ι → Ω → E) (τ : Ω → WithTop ι) : ι → Ω → E :=
  fun t ω ↦ if t < τ ω then X t ω else stoppedValue (leftLimProcess X) τ ω

/-- Strictly before `τ`, the process stopped strictly before `τ` is `X`. -/
theorem stoppedProcessBefore_of_lt (h : t < τ ω) : stoppedProcessBefore X τ t ω = X t ω :=
  ite_eq_left h

/-- From `τ` on, the process stopped strictly before `τ` is the left value of `X` at `τ`. -/
theorem stoppedProcessBefore_of_le (h : τ ω ≤ t) :
    stoppedProcessBefore X τ t ω = stoppedValue (leftLimProcess X) τ ω :=
  ite_eq_right h.not_gt

/-- From `τ = r` on, the process stopped strictly before `τ` is the left value of `X` at `r`. -/
theorem stoppedProcessBefore_of_eq_coe {r : ι} (hr : τ ω = r) (h : r ≤ t) :
    stoppedProcessBefore X τ t ω = leftLimProcess X r ω :=
  (stoppedProcessBefore_of_le (hr ▸ WithTop.coe_le_coe.2 h)).trans (stoppedValue_of_eq hr)

/-- The process stopped strictly before the infinite time is the process itself. -/
@[simp]
theorem stoppedProcessBefore_const_top (X : ι → Ω → E) :
    stoppedProcessBefore X (fun _ ↦ ⊤) = X :=
  funext₂ fun t _ ↦ stoppedProcessBefore_of_lt (WithTop.coe_lt_top t)

/-- The process stopped strictly before `τ` is constant from `τ` on: stopping it at `τ` does not
change it. -/
@[simp]
theorem stoppedProcess_stoppedProcessBefore_self (X : ι → Ω → E) (τ : Ω → WithTop ι) :
    stoppedProcess (stoppedProcessBefore X τ) τ = stoppedProcessBefore X τ := by
  ext t ω
  rcases le_total (t : WithTop ι) (τ ω) with h | h
  · exact stoppedProcess_eq_of_le h
  · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h)
    rw [(stoppedProcess_eq_of_ge h).trans (stoppedValue_of_eq hr.symm),
      stoppedProcessBefore_of_eq_coe hr.symm le_rfl, stoppedProcessBefore_of_eq_coe hr.symm
      (WithTop.coe_le_coe.1 (hr ▸ h))]

/-- Indistinguishable processes stopped strictly before the same random time are
indistinguishable. -/
protected theorem _root_.ProbabilityTheory.Indistinguishable.stoppedProcessBefore
    {_ : MeasurableSpace Ω} {P : Measure Ω} {Y : ι → Ω → E} (h : X ≡ᵐ[P] Y) (τ : Ω → WithTop ι) :
    stoppedProcessBefore X τ ≡ᵐ[P] stoppedProcessBefore Y τ := by
  filter_upwards [h, h.leftLimProcess] with ω hω hω' t
  simp only [stoppedProcessBefore, stoppedValue, hω t, hω' _]

/-- **Decomposition of a stopped process.** The process stopped at `τ` is the process stopped
strictly before `τ` plus the jump `X_τ - X_{τ-}` at time `τ`. -/
theorem stoppedProcessBefore_add_singleJump [AddCommGroup E] (X : ι → Ω → E) (τ : Ω → WithTop ι) :
    stoppedProcessBefore X τ + singleJump τ (stoppedValue X τ - stoppedValue (leftLimProcess X) τ) =
      stoppedProcess X τ := by
  ext t ω
  rcases lt_or_ge (t : WithTop ι) (τ ω) with h | h
  · simp [stoppedProcessBefore_of_lt h, h, stoppedProcess_eq_of_le h.le]
  · simp [stoppedProcessBefore_of_le h, h, stoppedProcess_eq_of_ge h, stoppedValue]

/-- The process stopped strictly before `τ` is the process stopped at `τ` minus the jump
`X_τ - X_{τ-}` at time `τ`. -/
theorem stoppedProcessBefore_eq_sub_singleJump [AddCommGroup E] (X : ι → Ω → E)
    (τ : Ω → WithTop ι) :
    stoppedProcessBefore X τ =
      stoppedProcess X τ - singleJump τ (stoppedValue X τ - stoppedValue (leftLimProcess X) τ) :=
  eq_sub_of_add_eq (stoppedProcessBefore_add_singleJump X τ)

/-- In discrete time, that is when every time but the least one has an immediate predecessor,
stopping strictly before `τ` is stopping at the predecessor of `τ`. -/
theorem stoppedProcessBefore_eq_stoppedProcess_pred [PredOrder ι] (X : ι → Ω → E)
    (τ : Ω → WithTop ι) :
    stoppedProcessBefore X τ = stoppedProcess X (fun ω ↦ (τ ω).map Order.pred) := by
  ext t ω
  cases h : τ ω with
  | top =>
    rw [stoppedProcessBefore_of_lt (h ▸ WithTop.coe_lt_top t),
      stoppedProcess_eq_of_le (by rw [h, WithTop.map_top]; exact le_top)]
  | coe r =>
    have hr : (τ ω).map Order.pred = (Order.pred r : ι) := by rw [h, WithTop.map_coe]
    rcases lt_or_ge t r with htr | htr
    · rw [stoppedProcessBefore_of_lt (h ▸ WithTop.coe_lt_coe.2 htr),
        stoppedProcess_eq_of_le (hr ▸ WithTop.coe_le_coe.2 (Order.le_pred_of_lt htr))]
    · rw [stoppedProcessBefore_of_eq_coe h htr, leftLimProcess_eq_pred]
      have hle : (τ ω).map Order.pred ≤ t :=
        hr ▸ WithTop.coe_le_coe.2 ((Order.pred_le r).trans htr)
      exact ((stoppedProcess_eq_of_ge (τ := fun ω ↦ (τ ω).map Order.pred) hle).trans
        (stoppedValue_of_eq (τ := fun ω ↦ (τ ω).map Order.pred) hr)).symm

/-- On `ℕ`, stopping strictly before `τ` is stopping at `τ - 1`. -/
theorem stoppedProcessBefore_nat (X : ℕ → Ω → E) (τ : Ω → WithTop ℕ) :
    stoppedProcessBefore X τ = stoppedProcess X (fun ω ↦ τ ω - 1) := by
  have h (a : WithTop ℕ) : a.map Order.pred = a - 1 := by
    cases a with
    | top => rw [WithTop.map_top, ← WithTop.coe_one, WithTop.top_sub_coe]
    | coe r => rw [WithTop.map_coe, Order.pred_eq_sub_one, WithTop.coe_sub, WithTop.coe_one]
  simp only [stoppedProcessBefore_eq_stoppedProcess_pred, h]

end Values

section Bot

variable [OrderBot ι] [TopologicalSpace E] {τ : Ω → WithTop ι} {ω : Ω}

/-- At the bottom time, the process stopped strictly before `τ` is `X ⊥`, even where `τ = ⊥`. -/
@[simp]
theorem stoppedProcessBefore_bot (X : ι → Ω → E) (τ : Ω → WithTop ι) :
    stoppedProcessBefore X τ ⊥ = X ⊥ := by
  ext ω
  rcases eq_bot_or_bot_lt (τ ω) with h | h
  · rw [stoppedProcessBefore_of_eq_coe (h.trans WithTop.coe_bot.symm) le_rfl, leftLimProcess_bot]
  · exact stoppedProcessBefore_of_lt (WithTop.coe_bot.trans_lt h)

/-- The process stopped strictly before the bottom time is constant in time, equal to `X ⊥`. -/
@[simp]
theorem stoppedProcessBefore_const_bot (X : ι → Ω → E) :
    stoppedProcessBefore X (fun _ ↦ ⊥) = fun _ ↦ X ⊥ := by
  ext t ω
  have h := stoppedProcessBefore_of_eq_coe (X := X) (τ := fun _ ↦ ⊥) (ω := ω) (r := ⊥)
    WithTop.coe_bot.symm (bot_le (a := t))
  rw [h, leftLimProcess_bot]

end Bot

section Paths

variable [Nonempty ι] [TopologicalSpace ι] [OrderTopology ι] [TopologicalSpace E] {X : ι → Ω → E}
  {τ : Ω → WithTop ι} {t : ι} {ω : Ω}

/-- If a path of `X` has no left limit at `τ`, stopping it strictly before `τ` is stopping it at
`τ`. -/
theorem stoppedProcessBefore_of_not_tendsto {r : ι} (hr : τ ω = r)
    (hX : ¬ ∃ l, Tendsto (X · ω) (𝓝[<] r) (𝓝 l)) (t : ι) :
    stoppedProcessBefore X τ t ω = stoppedProcess X τ t ω := by
  rcases lt_or_ge (t : WithTop ι) (τ ω) with h | h
  · rw [stoppedProcessBefore_of_lt h, stoppedProcess_eq_of_le h.le]
  · rw [stoppedProcessBefore_of_le h, stoppedValue_of_eq hr, leftLimProcess_of_not_tendsto hX]
    exact ((stoppedProcess_eq_of_ge h).trans (stoppedValue_of_eq hr)).symm

/-- If a path of `X` has a left limit at `t`, so has the path of the process stopped strictly before
`τ`. -/
theorem exists_tendsto_nhdsLT_stoppedProcessBefore (hX : ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) :
    ∃ l, Tendsto (stoppedProcessBefore X τ · ω) (𝓝[<] t) (𝓝 l) := by
  rcases le_or_gt (t : WithTop ι) (τ ω) with h | h
  · refine hX.imp fun l hl ↦ hl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (stoppedProcessBefore_of_lt ((WithTop.coe_lt_coe.2 hs).trans_le h)).symm
  · lift τ ω to ι using h.ne_top with r hr
    refine ⟨leftLimProcess X r ω, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (WithTop.coe_lt_coe.1 h))] with s hs
    exact (stoppedProcessBefore_of_eq_coe hr.symm hs.le).symm

/-- If a path of `X` is càdlàg, so is the path of the process stopped strictly before `τ`. -/
protected theorem _root_.IsCadlag.stoppedProcessBefore (hX : IsCadlag (X · ω)) :
    IsCadlag (stoppedProcessBefore X τ · ω) where
  isRightContinuous t := by
    rcases lt_or_ge (t : WithTop ι) (τ ω) with h | h
    · refine (hX.isRightContinuous t).congr_of_eventuallyEq ?_ (stoppedProcessBefore_of_lt h)
      have hev : ∀ᶠ s : ι in 𝓝 t, (s : WithTop ι) < τ ω :=
        (WithTop.continuous_coe.tendsto t).eventually_lt_const h
      filter_upwards [nhdsWithin_le_nhds hev] with s hs using stoppedProcessBefore_of_lt hs
    · refine continuousWithinAt_const.congr (fun s hs ↦ ?_) (stoppedProcessBefore_of_le h)
      exact stoppedProcessBefore_of_le (h.trans (WithTop.coe_le_coe.2 (mem_Ioi.1 hs).le))
  tendsto_nhdsLT t := exists_tendsto_nhdsLT_stoppedProcessBefore (hX.tendsto_nhdsLT t)

/-- At a time where the path of `X` has a left limit, the left-limit process of the process stopped
strictly before `τ` is the left-limit process of `X` stopped at `τ`. -/
theorem leftLimProcess_stoppedProcessBefore [T2Space E]
    (hX : ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) :
    leftLimProcess (stoppedProcessBefore X τ) t ω = stoppedProcess (leftLimProcess X) τ t ω := by
  rcases le_or_gt (t : WithTop ι) (τ ω) with h | h
  · rw [stoppedProcess_eq_of_le h]
    by_cases ht : IsMin t
    · rw [leftLimProcess_of_isMin ht]
      rcases h.lt_or_eq with h | h
      · rw [stoppedProcessBefore_of_lt h, leftLimProcess_of_isMin ht]
      · exact stoppedProcessBefore_of_eq_coe h.symm le_rfl
    · exact (leftLimProcess_congr_of_lt ht hX fun s hs ↦
        (stoppedProcessBefore_of_lt ((WithTop.coe_lt_coe.2 hs).trans_le h)).symm).symm
  · -- Strictly after `τ = r`, the path is constant on `[r, t]`.
    lift τ ω to ι using h.ne_top with r hr
    have hrt : r < t := WithTop.coe_lt_coe.1 h
    rw [(stoppedProcess_eq_of_ge (τ := τ) (hr ▸ h.le)).trans (stoppedValue_of_eq hr.symm)]
    refine leftLimProcess_eq_of_tendsto (not_isMin_iff.2 ⟨r, hrt⟩) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (⟨r, hrt⟩ : Iio t)] with s hs
    exact (stoppedProcessBefore_of_eq_coe hr.symm hs).symm

/-- **The process stopped strictly before `τ` does not jump at `τ`**: if the path of `X` has a
left limit at `τ`, then the left value of `X^{τ-}` at `τ` is its value at `τ`. -/
theorem leftLimProcess_stoppedProcessBefore_of_eq_coe {r : ι} (hr : τ ω = r)
    (hX : ∃ l, Tendsto (X · ω) (𝓝[<] r) (𝓝 l)) :
    leftLimProcess (stoppedProcessBefore X τ) r ω = stoppedProcessBefore X τ r ω := by
  by_cases hmin : IsMin r
  · rw [leftLimProcess_of_isMin hmin]
  · rw [stoppedProcessBefore_of_eq_coe hr le_rfl]
    exact (leftLimProcess_congr_of_lt hmin hX fun s hs ↦
      (stoppedProcessBefore_of_lt (hr ▸ WithTop.coe_lt_coe.2 hs)).symm).symm

/-- Stopping strictly before `τ` commutes with a continuous map. -/
theorem stoppedProcessBefore_comp [TopologicalSpace F] [T2Space F] {g : E → F} (hg : Continuous g)
    (hX : ∀ r, ∃ l, Tendsto (X · ω) (𝓝[<] r) (𝓝 l)) :
    stoppedProcessBefore (fun t ω ↦ g (X t ω)) τ t ω = g (stoppedProcessBefore X τ t ω) := by
  simp only [stoppedProcessBefore, stoppedValue, leftLimProcess_comp hg (hX _), apply_ite g]

/-- Stopping strictly before `τ` commutes with a continuous operation. -/
theorem stoppedProcessBefore_comp₂ [TopologicalSpace F] [TopologicalSpace G] [T2Space G]
    {Y : ι → Ω → F} {g : E → F → G} (hg : Continuous g.uncurry)
    (hX : ∀ r, ∃ l, Tendsto (X · ω) (𝓝[<] r) (𝓝 l))
    (hY : ∀ r, ∃ l, Tendsto (Y · ω) (𝓝[<] r) (𝓝 l)) :
    stoppedProcessBefore (fun t ω ↦ g (X t ω) (Y t ω)) τ t ω =
      g (stoppedProcessBefore X τ t ω) (stoppedProcessBefore Y τ t ω) := by
  simp only [stoppedProcessBefore, stoppedValue, leftLimProcess_comp₂ hg (hX _) (hY _)]
  split_ifs <;> rfl

/-- Stopping strictly before `τ` is additive. -/
theorem stoppedProcessBefore_add [T2Space E] [Add E] [ContinuousAdd E] {Y : ι → Ω → E}
    (hX : ∀ r, ∃ l, Tendsto (X · ω) (𝓝[<] r) (𝓝 l))
    (hY : ∀ r, ∃ l, Tendsto (Y · ω) (𝓝[<] r) (𝓝 l)) :
    stoppedProcessBefore (X + Y) τ t ω =
      stoppedProcessBefore X τ t ω + stoppedProcessBefore Y τ t ω :=
  stoppedProcessBefore_comp₂ continuous_add hX hY

/-- Stopping strictly before `τ` commutes with subtraction. -/
theorem stoppedProcessBefore_sub [T2Space E] [Sub E] [ContinuousSub E] {Y : ι → Ω → E}
    (hX : ∀ r, ∃ l, Tendsto (X · ω) (𝓝[<] r) (𝓝 l))
    (hY : ∀ r, ∃ l, Tendsto (Y · ω) (𝓝[<] r) (𝓝 l)) :
    stoppedProcessBefore (X - Y) τ t ω =
      stoppedProcessBefore X τ t ω - stoppedProcessBefore Y τ t ω :=
  stoppedProcessBefore_comp₂ continuous_sub hX hY

/-- Stopping strictly before `τ` commutes with multiplication by a constant scalar. -/
theorem stoppedProcessBefore_const_smul [T2Space E] {R : Type*} [SMul R E]
    [ContinuousConstSMul R E] (c : R) (hX : ∀ r, ∃ l, Tendsto (X · ω) (𝓝[<] r) (𝓝 l)) :
    stoppedProcessBefore (c • X) τ t ω = c • stoppedProcessBefore X τ t ω :=
  stoppedProcessBefore_comp (continuous_const_smul c) hX

end Paths

section Bound

variable [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] {τ : Ω → WithTop ι} {ω : Ω}

/-- For a path of `X` with left limits, a closed set which contains the path at time `⊥` and
strictly before `τ` contains the path of the process stopped strictly before `τ` at all times. -/
theorem stoppedProcessBefore_mem_of_isClosed [TopologicalSpace E] {X : ι → Ω → E} {A : Set E}
    (hA : IsClosed A) (hX : ∀ r, ∃ l, Tendsto (X · ω) (𝓝[<] r) (𝓝 l)) (h0 : X ⊥ ω ∈ A)
    (h : ∀ s : ι, s < τ ω → X s ω ∈ A) (t : ι) : stoppedProcessBefore X τ t ω ∈ A := by
  rcases lt_or_ge (t : WithTop ι) (τ ω) with ht | ht
  · rw [stoppedProcessBefore_of_lt ht]
    exact h t ht
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top ht)
  rw [← hr] at h ht
  rw [stoppedProcessBefore_of_eq_coe hr.symm (WithTop.coe_le_coe.1 ht)]
  rcases eq_or_ne r ⊥ with rfl | hr0
  · rwa [leftLimProcess_bot]
  · exact leftLimProcess_mem_of_isClosed hA (mt isMin_iff_eq_bot.1 hr0) (hX r)
      fun s hs ↦ h s (WithTop.coe_lt_coe.2 hs)

variable [SeminormedAddGroup E] {X : ι → Ω → E} {c : ℝ}

/-- **For a path with left limits, the process stopped strictly before `τ` is bounded by any bound
of `X` at time `⊥` and strictly before `τ`**, whatever the size of the jump of `X` at `τ`. -/
theorem norm_stoppedProcessBefore_le (hX : ∀ r, ∃ l, Tendsto (X · ω) (𝓝[<] r) (𝓝 l))
    (h0 : ‖X ⊥ ω‖ ≤ c) (h : ∀ s : ι, s < τ ω → ‖X s ω‖ ≤ c) (t : ι) :
    ‖stoppedProcessBefore X τ t ω‖ ≤ c :=
  stoppedProcessBefore_mem_of_isClosed (A := {x | ‖x‖ ≤ c})
    (isClosed_le continuous_norm continuous_const) hX h0 h t

/-- If the norm of `X` is at most `c ≥ 0` strictly before `τ`, then `1_{τ > ⊥} X^τ` is bounded in
norm by `c` plus the norm of the jump of `X` at `τ`. The path needs a left limit at the time `τ`
only, where `τ` is finite. The jump is zero where `τ = ⊤`: it is evaluated at `(τ ω).untopD ⊥`, and
there is no jump at the time `⊥`. -/
theorem norm_stopIndicator_le_add_norm_jump
    (hX : ∀ r : ι, τ ω = r → ∃ l, Tendsto (X · ω) (𝓝[<] r) (𝓝 l))
    (hc : 0 ≤ c) (h : ∀ s : ι, s < τ ω → ‖X s ω‖ ≤ c) (t : ι) :
    ‖stopIndicator τ X t ω‖ ≤
      c + ‖X ((τ ω).untopD ⊥) ω - leftLimProcess X ((τ ω).untopD ⊥) ω‖ := by
  rcases eq_bot_or_bot_lt (τ ω) with h0 | h0
  · simpa [stopIndicator_apply_of_eq_bot h0] using add_nonneg hc (norm_nonneg _)
  rcases lt_or_ge (t : WithTop ι) (τ ω) with ht | ht
  · rw [stopIndicator_apply_of_lt ht]
    exact (h t ht).trans (le_add_of_nonneg_right (norm_nonneg _))
  -- From `τ = r` on, the value is `X r`, and the left value at `r` is bounded by `c`.
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top ht)
  have hr0 : ¬ IsMin r := mt isMin_iff_eq_bot.1 (WithTop.coe_lt_coe.1 (hr ▸ h0)).ne'
  have hleft : ‖leftLimProcess X r ω‖ ≤ c := leftLimProcess_mem_of_isClosed (A := {x | ‖x‖ ≤ c})
    (isClosed_le continuous_norm continuous_const) hr0 (hX r hr.symm)
    fun s hs ↦ h s (hr ▸ WithTop.coe_lt_coe.2 hs)
  rw [stopIndicator_apply_eq_of_le hr.ge (WithTop.coe_le_coe.1 (hr ▸ ht)),
    stopIndicator_apply_of_le h0 hr.le, ← hr, WithTop.untopD_coe]
  exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add_left hleft _)

end Bound

/-- A process with left limits, stopped strictly before the first time at which its norm is at least
`c`, is bounded by `c` if its initial value is. The infimum defining this time need not be
attained. -/
theorem norm_stoppedProcessBefore_hittingAfter_le {ι : Type*}
    [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [SeminormedAddGroup E] {X : ι → Ω → E} {c : ℝ} {ω : Ω}
    (hX : ∀ r, ∃ l, Tendsto (X · ω) (𝓝[<] r) (𝓝 l)) (h0 : ‖X ⊥ ω‖ ≤ c) (t : ι) :
    ‖stoppedProcessBefore X (fun ω ↦ Function.hittingAfter (X · ω) {x | c ≤ ‖x‖} ⊥) t ω‖ ≤ c :=
  norm_stoppedProcessBefore_le hX h0
    (fun _ hs ↦ (not_le.1 (Function.notMem_of_lt_hittingAfter bot_le hs)).le) t

/-- A process with a single jump at `τ > ⊥`, stopped strictly before `τ`, vanishes. -/
theorem stoppedProcessBefore_singleJump_self [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [TopologicalSpace E] [T1Space E] [Zero E] {τ : Ω → WithTop ι} {ω : Ω} (hτ : ⊥ < τ ω)
    (ξ : Ω → E) (t : ι) : stoppedProcessBefore (singleJump τ ξ) τ t ω = 0 :=
  stoppedProcessBefore_mem_of_isClosed isClosed_singleton
    (isCadlag_singleJump τ ξ ω).tendsto_nhdsLT (singleJump_of_lt (WithTop.coe_bot.trans_lt hτ))
    (fun _ hs ↦ singleJump_of_lt hs) t

/-- **A strongly adapted process with left limits, stopped strictly before a stopping time, is
strongly adapted.** No regularity of the paths from the right is needed, since the left-limit
process is predictable. -/
protected theorem StronglyAdapted.stoppedProcessBefore [OrderBot ι] [TopologicalSpace ι]
    [OrderTopology ι] [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] {X : ι → Ω → E}
    {τ : Ω → WithTop ι} (hX : StronglyAdapted 𝓕 X)
    (hlim : ∀ ω t, ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) (hτ : IsStoppingTime 𝓕 τ) :
    StronglyAdapted 𝓕 (stoppedProcessBefore X τ) := by
  classical
  borelize ι
  intro t
  have h : stoppedProcessBefore X τ t =
      {ω | τ ω ≤ t}.piecewise (MeasureTheory.stoppedProcess (leftLimProcess X) τ t) (X t) := by
    ext ω
    rcases le_or_gt (τ ω) t with h | h
    · rw [piecewise_eq_of_mem _ _ _ h, stoppedProcessBefore_of_le h, stoppedProcess_eq_of_ge h,
        stoppedValue]
    · rw [piecewise_eq_of_notMem _ _ _ h.not_ge, stoppedProcessBefore_of_lt h]
  rw [h]
  exact .piecewise (hτ.measurableSet_le t) ((hX.isStronglyPredictable_leftLimProcess
    hlim).isStronglyProgressive.stronglyAdapted_stoppedProcess hτ t) (hX t)

end MeasureTheory
