/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.StoppedValue.Basic

/-!
# Stopping times that may equal `−∞`

On a time set with no least element, such as `ℤ`, a stopping time may take the value `−∞` as well
as `+∞`. We model such a random time as `τ : Ω → WithBot (WithTop ι)` and call it a two-sided
stopping time for a filtration `ℱ` when every sublevel set `{τ ≤ i}` is `ℱ i`-measurable
(`TauCeti.IsTwoSidedStoppingTime`). Mathlib's stopping times `σ : Ω → WithTop ι` are the
two-sided stopping times that never equal `⊥` (`TauCeti.isTwoSidedStoppingTime_coe_iff`).

A process stopped at `τ` needs a value on `{τ = ⊥}`, which no time of the process supplies. The
stopped path `TauCeti.stoppedPath τ u f` takes the supplied value `u` there, intended to be the
limit of `f j` as `j → −∞`, and agrees with Mathlib's `MeasureTheory.stoppedProcess` elsewhere
(`TauCeti.stoppedPath_coe`). Stopping twice, using the same supplied value at both stops, is
stopping at the minimum (`TauCeti.stoppedPath_stoppedPath`), so stopping, starting and their
combination are all differences of stopped paths.

If `j` covers `i`, for instance `j = i + 1` in `ℤ`, the increment of the stopped path from `i` to
`j` is the increment of `f` on `{j ≤ τ}`, and that of the started path `f - f^τ` is the increment
of `f` on `{τ < j}` (`TauCeti.stoppedPath_sub_stoppedPath_of_covBy`,
`TauCeti.sub_stoppedPath_sub_sub_stoppedPath_of_covBy`); the event `{j ≤ τ}` is known at time `i`
(`TauCeti.IsTwoSidedStoppingTime.measurableSet_ge_of_covBy`).

Clamping `τ` below at a deterministic time `a` gives a Mathlib stopping time
(`TauCeti.IsTwoSidedStoppingTime.isStoppingTime_max_unbotD`). As `a → −∞` the clamped stopped
processes converge pointwise to the stopped path wherever `f j → u` on `{τ = ⊥}`
(`TauCeti.tendsto_stoppedProcess_max_unbotD`). This is how norm bounds for stopped processes
pass to stopped paths. For a two-sided stopping time with countable range on a time set without a
least element the event `{τ = ⊥}` belongs to every `ℱ i`, so the stopped path of a strongly
adapted process is strongly adapted when `u` is measurable for `⨅ i, ℱ i`
(`MeasureTheory.StronglyAdapted.stoppedPath`). With values in a pseudo-metrizable space, it is
a.e. strongly measurable whenever `f j → u` a.e. on `{τ = ⊥}`
(`MeasureTheory.StronglyAdapted.aestronglyMeasurable_stoppedPath`). Stopped paths whose supplied
values agree on `{τ = ⊥}` agree (`TauCeti.stoppedPath_congr_of_eq_bot`), so a supplied value which
is only an a.e. limit may be replaced by the backward limit `limUnder atBot (f · ω)`
(`MeasureTheory.stoppedPath_ae_eq_stoppedPath_limUnder_atBot`), which is tail measurable by
`MeasureTheory.StronglyAdapted.stronglyMeasurable_iInf_limUnder_atBot`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*,
  Volume I, §3.1, pp. 170–173.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace TauCeti

variable {Ω ι E : Type*} {m : MeasurableSpace Ω}

section Preorder

variable [Preorder ι] {ℱ : Filtration ι m} {τ : Ω → WithBot (WithTop ι)}

/-- A random time with values in `ι ∪ {−∞, +∞}`, written `WithBot (WithTop ι)`, is a two-sided
stopping time for the filtration `ℱ` if `{τ ≤ i}` is `ℱ i`-measurable for every `i : ι`. -/
def IsTwoSidedStoppingTime (ℱ : Filtration ι m) (τ : Ω → WithBot (WithTop ι)) : Prop :=
  ∀ i : ι, MeasurableSet[ℱ i] {ω | τ ω ≤ ((i : WithTop ι) : WithBot (WithTop ι))}

/-- Unfolding `TauCeti.IsTwoSidedStoppingTime`. -/
theorem isTwoSidedStoppingTime_iff :
    IsTwoSidedStoppingTime ℱ τ ↔
      ∀ i : ι, MeasurableSet[ℱ i] {ω | τ ω ≤ ((i : WithTop ι) : WithBot (WithTop ι))} :=
  Iff.rfl

/-- The sublevel sets of a two-sided stopping time are measurable at their level. -/
theorem IsTwoSidedStoppingTime.measurableSet_le (hτ : IsTwoSidedStoppingTime ℱ τ) (i : ι) :
    MeasurableSet[ℱ i] {ω | τ ω ≤ ((i : WithTop ι) : WithBot (WithTop ι))} :=
  hτ i

/-- A constant random time is a two-sided stopping time. -/
theorem isTwoSidedStoppingTime_const (ℱ : Filtration ι m) (t : WithBot (WithTop ι)) :
    IsTwoSidedStoppingTime ℱ (fun _ : Ω ↦ t) :=
  fun _ ↦ MeasurableSet.const _

/-- A random time with values in `WithTop ι`, viewed as a two-sided time that is never `⊥`, is a
two-sided stopping time if and only if it is a Mathlib stopping time. -/
@[simp]
theorem isTwoSidedStoppingTime_coe_iff {σ : Ω → WithTop ι} :
    IsTwoSidedStoppingTime ℱ (fun ω ↦ (σ ω : WithBot (WithTop ι))) ↔ IsStoppingTime ℱ σ := by
  simp only [isTwoSidedStoppingTime_iff, WithBot.coe_le_coe, IsStoppingTime]

end Preorder

section LinearOrder

variable [LinearOrder ι] {ℱ : Filtration ι m} {τ σ : Ω → WithBot (WithTop ι)}

/-- The strict superlevel sets of a two-sided stopping time are measurable at their level. -/
theorem IsTwoSidedStoppingTime.measurableSet_gt (hτ : IsTwoSidedStoppingTime ℱ τ) (i : ι) :
    MeasurableSet[ℱ i] {ω | ((i : WithTop ι) : WithBot (WithTop ι)) < τ ω} := by
  simpa only [compl_ofPred, not_le] using (hτ.measurableSet_le i).compl

/-- If `j` covers `i`, for instance `j = i + 1` in `ℤ`, the event `{j ≤ τ}` is known at time `i`:
the stopped path moves between `i` and `j` on an `ℱ i`-measurable event. -/
theorem IsTwoSidedStoppingTime.measurableSet_ge_of_covBy (hτ : IsTwoSidedStoppingTime ℱ τ)
    {i j : ι} (hij : i ⋖ j) :
    MeasurableSet[ℱ i] {ω | ((j : WithTop ι) : WithBot (WithTop ι)) ≤ τ ω} := by
  have h : ((i : WithTop ι) : WithBot (WithTop ι)) ⋖ ((j : WithTop ι) : WithBot (WithTop ι)) :=
    WithBot.coe_covBy_coe.2 (WithTop.coe_covBy_coe.2 hij)
  simpa only [h.le_iff_lt_right] using hτ.measurableSet_gt i

/-- The minimum of two two-sided stopping times is a two-sided stopping time. -/
protected theorem IsTwoSidedStoppingTime.min (hτ : IsTwoSidedStoppingTime ℱ τ)
    (hσ : IsTwoSidedStoppingTime ℱ σ) :
    IsTwoSidedStoppingTime ℱ (fun ω ↦ min (τ ω) (σ ω)) := fun i ↦ by
  simpa only [min_le_iff, ofPred_or] using (hτ.measurableSet_le i).union (hσ.measurableSet_le i)

/-- Clamping a two-sided stopping time below at a deterministic time `a` gives a stopping time
with values in `WithTop ι`: it equals `a` on `{τ ≤ a}` and `τ` elsewhere. -/
theorem IsTwoSidedStoppingTime.isStoppingTime_max_unbotD (hτ : IsTwoSidedStoppingTime ℱ τ)
    (a : ι) : IsStoppingTime ℱ (fun ω ↦ max (a : WithTop ι) ((τ ω).unbotD a)) := by
  intro i
  by_cases hai : (a : WithTop ι) ≤ i
  · simpa only [max_le_iff, hai, true_and, WithBot.unbotD_le_iff (fun _ ↦ hai)]
      using hτ.measurableSet_le i
  · simp [max_le_iff, hai]

/-- The process `f` stopped at the two-sided time `τ`, using the supplied value `u` on the event
`{τ = ⊥}`. At time `i` it is `u` where `τ = ⊥` and `f (min τ i)` elsewhere, with `min ⊤ i = i`. -/
def stoppedPath (τ : Ω → WithBot (WithTop ι)) (u : Ω → E) (f : ι → Ω → E) (i : ι) (ω : Ω) : E :=
  WithBot.recBotCoe (motive := fun _ ↦ E) (u ω) (fun t ↦ f (min (t.untopD i) i) ω) (τ ω)

variable {u : Ω → E} {f : ι → Ω → E} {i : ι} {ω : Ω}

/-- On `{τ = ⊥}` the stopped path is the supplied value. -/
@[simp]
theorem stoppedPath_of_eq_bot (h : τ ω = ⊥) : stoppedPath τ u f i ω = u ω := by
  simp [stoppedPath, h]

/-- Where `τ = t ≠ ⊥`, the stopped path at time `i` is the process at time `min t i`. -/
theorem stoppedPath_of_eq_coe {t : WithTop ι} (h : τ ω = t) :
    stoppedPath τ u f i ω = f (min (t.untopD i) i) ω := by
  simp [stoppedPath, h]

/-- Before the stopping time the stopped path follows the process. -/
theorem stoppedPath_of_le (h : ((i : WithTop ι) : WithBot (WithTop ι)) ≤ τ ω) :
    stoppedPath τ u f i ω = f i ω := by
  cases hω : τ ω using WithBot.recBotCoe with
  | bot => simp [hω] at h
  | coe t =>
    rw [stoppedPath_of_eq_coe hω]
    rw [hω, WithBot.coe_le_coe] at h
    cases t using WithTop.recTopCoe with
    | top => simp
    | coe j => simp [min_eq_right (WithTop.coe_le_coe.1 h)]

/-- After the stopping time `τ = j`, the stopped path stays at the value of the process at `j`. -/
theorem stoppedPath_of_eq_of_le {j : ι} (h : τ ω = ((j : WithTop ι) : WithBot (WithTop ι)))
    (hji : j ≤ i) : stoppedPath τ u f i ω = f j ω := by
  rw [stoppedPath_of_eq_coe h, WithTop.untopD_coe, min_eq_left hji]

/-- Away from `{τ = ⊥}` the stopped path is Mathlib's stopped process at the time obtained by
replacing `⊥` with `⊤`. -/
theorem stoppedPath_of_ne_bot [Nonempty ι] (h : τ ω ≠ ⊥) :
    stoppedPath τ u f i ω = stoppedProcess f (fun ω ↦ (τ ω).unbotD ⊤) i ω := by
  obtain ⟨t, ht⟩ := WithBot.ne_bot_iff_exists.1 h
  rw [stoppedPath_of_eq_coe ht.symm, stoppedProcess_of_eq (t := t) (by simp [← ht])]

/-- Stopping at a Mathlib stopping time with values in `WithTop ι`, viewed as a two-sided time
that is never `⊥`, is Mathlib's `stoppedProcess`; the supplied value plays no role. -/
@[simp]
theorem stoppedPath_coe [Nonempty ι] (σ : Ω → WithTop ι) :
    stoppedPath (fun ω ↦ (σ ω : WithBot (WithTop ι))) u f = stoppedProcess f σ := by
  ext i ω
  rw [stoppedPath_of_ne_bot (τ := fun ω ↦ (σ ω : WithBot (WithTop ι))) WithBot.coe_ne_bot]
  simp only [WithBot.unbotD_coe]

/-- Stopped paths whose supplied values agree where `τ = ⊥` agree. -/
theorem stoppedPath_congr_of_eq_bot {v : Ω → E} (h : τ ω = ⊥ → u ω = v ω) :
    stoppedPath τ u f i ω = stoppedPath τ v f i ω := by
  cases hτ : τ ω using WithBot.recBotCoe with
  | bot => rw [stoppedPath_of_eq_bot hτ, stoppedPath_of_eq_bot hτ, h hτ]
  | coe t => rw [stoppedPath_of_eq_coe hτ, stoppedPath_of_eq_coe hτ]

/-- Stopping a stopped path at `σ` is stopping at `min σ τ`, with the same supplied value. This
is the two-sided analogue of Mathlib's `MeasureTheory.stoppedProcess_stoppedProcess`. -/
@[simp]
theorem stoppedPath_stoppedPath :
    stoppedPath σ u (stoppedPath τ u f) = stoppedPath (fun ω ↦ min (σ ω) (τ ω)) u f := by
  ext i ω
  cases hσ : σ ω using WithBot.recBotCoe with
  | bot => rw [stoppedPath_of_eq_bot hσ, stoppedPath_of_eq_bot (by simp [hσ])]
  | coe t =>
    cases hτ : τ ω using WithBot.recBotCoe with
    | bot =>
      rw [stoppedPath_of_eq_coe hσ, stoppedPath_of_eq_bot hτ, stoppedPath_of_eq_bot (by simp [hτ])]
    | coe r =>
      rw [stoppedPath_of_eq_coe hσ, stoppedPath_of_eq_coe hτ,
        stoppedPath_of_eq_coe (t := min t r) (by simp [hσ, hτ])]
      cases t using WithTop.recTopCoe <;> cases r using WithTop.recTopCoe <;>
        simp only [WithTop.untopD_top, WithTop.untopD_coe, ← WithTop.coe_min, min_self,
          min_top_left, min_top_right]
      ac_rfl

/-- If `j` covers `i`, for instance `j = i + 1` in `ℤ`, the increment of a stopped path from `i`
to `j` is the increment of the process on `{j ≤ τ}` and zero elsewhere. -/
theorem stoppedPath_sub_stoppedPath_of_covBy [AddGroup E] {j : ι} (hij : i ⋖ j) :
    stoppedPath τ u f j - stoppedPath τ u f i =
      {ω | ((j : WithTop ι) : WithBot (WithTop ι)) ≤ τ ω}.indicator (f j - f i) := by
  ext ω
  by_cases hj : ((j : WithTop ι) : WithBot (WithTop ι)) ≤ τ ω
  · have hi : ((i : WithTop ι) : WithBot (WithTop ι)) ≤ τ ω :=
      le_trans (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 hij.le)) hj
    rw [Pi.sub_apply, indicator_of_mem hj, stoppedPath_of_le hj, stoppedPath_of_le hi,
      Pi.sub_apply]
  · rw [Pi.sub_apply, indicator_of_notMem hj, sub_eq_zero]
    have hi : τ ω ≤ ((i : WithTop ι) : WithBot (WithTop ι)) :=
      (WithBot.coe_covBy_coe.2 (WithTop.coe_covBy_coe.2 hij)).le_of_lt (not_le.1 hj)
    cases hω : τ ω using WithBot.recBotCoe with
    | bot => rw [stoppedPath_of_eq_bot hω, stoppedPath_of_eq_bot hω]
    | coe t =>
      cases t using WithTop.recTopCoe with
      | top => simp [hω] at hi
      | coe k =>
        have hki : k ≤ i := by simpa [hω] using hi
        rw [stoppedPath_of_eq_of_le hω (hki.trans hij.le), stoppedPath_of_eq_of_le hω hki]

/-- If `j` covers `i`, for instance `j = i + 1` in `ℤ`, the increment of a started path `f - f^τ`
from `i` to `j` is the increment of the process on `{τ < j}` and zero elsewhere. -/
theorem sub_stoppedPath_sub_sub_stoppedPath_of_covBy [AddGroup E] {j : ι} (hij : i ⋖ j) :
    (f j - stoppedPath τ u f j) - (f i - stoppedPath τ u f i) =
      {ω | τ ω < ((j : WithTop ι) : WithBot (WithTop ι))}.indicator (f j - f i) := by
  ext ω
  have h := congrFun (stoppedPath_sub_stoppedPath_of_covBy (τ := τ) (u := u) (f := f) hij) ω
  simp only [Pi.sub_apply] at h ⊢
  by_cases hj : ((j : WithTop ι) : WithBot (WithTop ι)) ≤ τ ω
  · have hi : ((i : WithTop ι) : WithBot (WithTop ι)) ≤ τ ω :=
      le_trans (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 hij.le)) hj
    rw [indicator_of_notMem (not_lt.2 hj), stoppedPath_of_le hj, stoppedPath_of_le hi, sub_self,
      sub_self, sub_self]
  · rw [indicator_of_notMem hj, sub_eq_zero] at h
    rw [indicator_of_mem (not_le.1 hj), h, Pi.sub_apply, sub_sub_sub_cancel_right]

/-- As the clamping time `a` tends to `−∞`, the processes stopped at `τ` clamped below at `a`
converge to the stopped path at every point where `f j → u` as `j → −∞` in case `τ = ⊥`. -/
theorem tendsto_stoppedProcess_max_unbotD [Nonempty ι] [TopologicalSpace E] (i : ι)
    (hω : τ ω = ⊥ → Tendsto (fun j ↦ f j ω) atBot (𝓝 (u ω))) :
    Tendsto (fun a : ι ↦ stoppedProcess f (fun ω ↦ max (a : WithTop ι) ((τ ω).unbotD a)) i ω)
      atBot (𝓝 (stoppedPath τ u f i ω)) := by
  cases hτ : τ ω using WithBot.recBotCoe with
  | bot =>
    rw [stoppedPath_of_eq_bot hτ]
    refine (hω hτ).congr' ?_
    filter_upwards [eventually_le_atBot i] with a ha
    rw [stoppedProcess_of_eq (t := a) (by rw [hτ, WithBot.unbotD_bot, max_self]),
      WithTop.untopD_coe, min_eq_left ha]
  | coe t =>
    rw [stoppedPath_of_eq_coe hτ]
    -- Once `a ≤ t`, clamping at `a` no longer changes `τ ω = t`.
    have ht : ∀ᶠ a : ι in atBot, max (a : WithTop ι) t = t := by
      cases t using WithTop.recTopCoe with
      | top => exact .of_forall fun _ ↦ max_eq_right le_top
      | coe j =>
        filter_upwards [eventually_le_atBot j] with a ha
        exact max_eq_right (WithTop.coe_le_coe.2 ha)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht] with a ha
    rw [stoppedProcess_of_eq (t := t) (by rw [hτ, WithBot.unbotD_coe, ha])]

section NoMinOrder

variable [NoMinOrder ι]

/-- For a two-sided stopping time with countable range on a time set without a least element,
the event `{τ = ⊥}` is measurable at every time. -/
theorem IsTwoSidedStoppingTime.measurableSet_eq_bot (hτ : IsTwoSidedStoppingTime ℱ τ)
    (hc : (range τ).Countable) (i : ι) : MeasurableSet[ℱ i] {ω | τ ω = ⊥} := by
  -- The finite values of `τ`, each of which is excluded by a sublevel set at a smaller time.
  set T := (fun k : ι ↦ ((k : WithTop ι) : WithBot (WithTop ι))) ⁻¹' range τ
  have hT : T.Countable := hc.preimage (WithBot.coe_injective.comp WithTop.coe_injective)
  choose g hg using fun k : ι ↦ exists_lt (min k i)
  have heq : {ω | τ ω = ⊥} = {ω | τ ω ≤ ((i : WithTop ι) : WithBot (WithTop ι))} ∩
      ⋂ k ∈ T, {ω | τ ω ≤ ((g k : WithTop ι) : WithBot (WithTop ι))} := by
    ext ω
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    refine ⟨fun h ↦ ⟨h ▸ bot_le, fun _ _ ↦ h ▸ bot_le⟩, fun ⟨hi, hk⟩ ↦ ?_⟩
    cases hω : τ ω using WithBot.recBotCoe with
    | bot => rfl
    | coe t =>
      exfalso
      cases t using WithTop.recTopCoe with
      | top => simp [hω] at hi
      | coe k =>
        have hkg := hk k ⟨ω, hω⟩
        simp only [hω, WithBot.coe_le_coe, WithTop.coe_le_coe] at hkg
        exact ((hg k).trans_le (min_le_left _ _)).not_ge hkg
  rw [heq]
  exact (hτ.measurableSet_le i).inter (.biInter hT fun k _ ↦
    ℱ.mono ((hg k).le.trans (min_le_right _ _)) _ (hτ.measurableSet_le (g k)))

/-- For a two-sided stopping time with countable range on a time set without a least element,
forgetting the value `−∞` (replacing it by `+∞`) gives a stopping time with values in
`WithTop ι`. -/
theorem IsTwoSidedStoppingTime.isStoppingTime_unbotD_top (hτ : IsTwoSidedStoppingTime ℱ τ)
    (hc : (range τ).Countable) : IsStoppingTime ℱ (fun ω ↦ (τ ω).unbotD ⊤) := by
  intro i
  have heq : {ω | (τ ω).unbotD ⊤ ≤ (i : WithTop ι)} =
      {ω | τ ω ≤ ((i : WithTop ι) : WithBot (WithTop ι))} \ {ω | τ ω = ⊥} := by
    ext ω
    cases h : τ ω using WithBot.recBotCoe <;> simp [h]
  rw [heq]
  exact (hτ.measurableSet_le i).diff (hτ.measurableSet_eq_bot hc i)

end NoMinOrder

end LinearOrder

end TauCeti

namespace MeasureTheory

open TauCeti

variable {Ω ι E : Type*} {m : MeasurableSpace Ω} [LinearOrder ι] {ℱ : Filtration ι m}
  {τ : Ω → WithBot (WithTop ι)} {u : Ω → E} {f : ι → Ω → E} [TopologicalSpace E]

/-- For a two-sided stopping time with countable range on a time set without a least element, the
path of a strongly adapted process stopped at it is strongly adapted, provided the value used on
`{τ = ⊥}` is measurable for the tail σ-algebra `⨅ i, ℱ i`. -/
theorem StronglyAdapted.stoppedPath [NoMinOrder ι] (hf : StronglyAdapted ℱ f)
    (hτ : IsTwoSidedStoppingTime ℱ τ) (hc : (range τ).Countable)
    (hu : StronglyMeasurable[⨅ i, ℱ i] u) : StronglyAdapted ℱ (TauCeti.stoppedPath τ u f) := by
  intro i
  have : Nonempty ι := ⟨i⟩
  classical
  have heq : TauCeti.stoppedPath τ u f i =
      {ω | τ ω = ⊥}.piecewise u (MeasureTheory.stoppedProcess f (fun ω ↦ (τ ω).unbotD ⊤) i) := by
    ext ω
    by_cases h : τ ω = ⊥
    · rw [piecewise_eq_of_mem _ _ _ h, stoppedPath_of_eq_bot h]
    · rw [piecewise_eq_of_notMem _ _ _ h, stoppedPath_of_ne_bot h]
  rw [heq]
  exact (hu.mono (iInf_le _ i)).piecewise (hτ.measurableSet_eq_bot hc i)
    (hf.stoppedProcess_of_countable_range (hτ.isStoppingTime_unbotD_top hc)
      (by rw [range_comp']; exact hc.image _) i)

/-- For a two-sided stopping time with countable range, the process stopped at `τ` clamped below
at a deterministic time `a` (`TauCeti.IsTwoSidedStoppingTime.isStoppingTime_max_unbotD`) is
strongly adapted whenever the original process is. -/
theorem StronglyAdapted.stoppedProcess_max_unbotD [Nonempty ι] (hf : StronglyAdapted ℱ f)
    (hτ : IsTwoSidedStoppingTime ℱ τ) (hc : (range τ).Countable) (a : ι) :
    StronglyAdapted ℱ
      (MeasureTheory.stoppedProcess f (fun ω ↦ max (a : WithTop ι) ((τ ω).unbotD a))) :=
  hf.stoppedProcess_of_countable_range (hτ.isStoppingTime_max_unbotD a)
    ((range_comp' (fun t ↦ max (a : WithTop ι) (t.unbotD a)) τ).symm ▸ hc.image _)

/-- A stopped path whose supplied value is, almost everywhere on `{τ = ⊥}`, the limit of `f` as
time tends to `−∞` agrees a.e. with the stopped path that uses the backward limit
`limUnder atBot (f · ω)` instead. -/
theorem stoppedPath_ae_eq_stoppedPath_limUnder_atBot [Nonempty ι] [Nonempty E] [T2Space E]
    {μ : Measure Ω}
    (hu : ∀ᵐ ω ∂μ, τ ω = ⊥ → Tendsto (fun j ↦ f j ω) atBot (𝓝 (u ω))) (i : ι) :
    TauCeti.stoppedPath τ u f i =ᵐ[μ] TauCeti.stoppedPath τ (fun ω ↦ limUnder atBot (f · ω)) f i :=
  hu.mono fun _ h ↦ stoppedPath_congr_of_eq_bot fun h' ↦ (h h').limUnder_eq.symm

/-- For a two-sided stopping time with countable range, on a time set whose filter `atBot` is
countably generated, the path of a strongly adapted process with values in a pseudo-metrizable
space stopped at it is a.e. strongly measurable at every time if, almost everywhere on `{τ = ⊥}`,
the process converges to the supplied value as time tends to `−∞`. -/
theorem StronglyAdapted.aestronglyMeasurable_stoppedPath [TopologicalSpace.PseudoMetrizableSpace E]
    [(atBot : Filter ι).IsCountablyGenerated] {μ : Measure Ω} (hf : StronglyAdapted ℱ f)
    (hτ : IsTwoSidedStoppingTime ℱ τ) (hc : (range τ).Countable)
    (hu : ∀ᵐ ω ∂μ, τ ω = ⊥ → Tendsto (fun j ↦ f j ω) atBot (𝓝 (u ω))) (i : ι) :
    AEStronglyMeasurable (TauCeti.stoppedPath τ u f i) μ := by
  have : Nonempty ι := ⟨i⟩
  exact aestronglyMeasurable_of_tendsto_ae atBot
    (fun a ↦ ((hf.stoppedProcess_max_unbotD hτ hc a i).mono (ℱ.le i)).aestronglyMeasurable)
    (hu.mono fun ω hω ↦ tendsto_stoppedProcess_max_unbotD i hω)

end MeasureTheory
