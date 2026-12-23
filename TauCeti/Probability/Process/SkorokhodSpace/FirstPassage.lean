/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.HittingTime
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.Process.SkorokhodSpace.RunningSup
public import TauCeti.Probability.Process.SkorokhodSpace.Topology

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Process.SkorokhodSpace.Continuous
import TauCeti.Probability.Process.SkorokhodSpace.Evaluation
import TauCeti.Probability.Process.SkorokhodSpace.Extrema
import TauCeti.Probability.Process.SkorokhodSpace.Separable

/-!
# First-passage times of real càdlàg paths

The first-passage time `TauCeti.Cadlag.firstPassage a x` of a real càdlàg path `x` above the level
`a` is the infimum of the times `t` with `a < x t`, and `∞` when the path never exceeds `a`. This
module studies it as a functional of the path, for the J1 topology.

It is upper semicontinuous at every path, hence Borel measurable. It is continuous at `x` exactly
when, at every time before the passage, the running supremum of `x` is strictly below `a`. This
condition excludes the paths that reach the level `a`, or approach it from below at a jump, and
only exceed it at a later time, or never: raising such a path by an arbitrarily small positive
constant makes it pass `a` at a time that stays away from the original passage time. By the mapping
theorem, convergence in law of random paths gives convergence in law of their first-passage times
when the limit almost surely satisfies the condition.

The strict inequality in `a < x t` matters. The first time at which `a ≤ x t` is not upper
semicontinuous: the path `x t = min t 1` reaches `1` at time `1`, but the paths `x - 1 / (n + 1)`
never do.

## Main declarations

* `TauCeti.Cadlag.firstPassage`: the first-passage time above a level, in `[0, ∞]`.
* `TauCeti.Cadlag.le_firstPassage_iff`, `TauCeti.Cadlag.firstPassage_lt_iff`: its
  characterizations.
* `TauCeti.Cadlag.upperSemicontinuous_firstPassage`, `TauCeti.Cadlag.measurable_firstPassage`.
* `TauCeti.Cadlag.continuousAt_firstPassage_iff`: the paths at which it is J1-continuous.
* `MeasureTheory.TendstoInDistribution.firstPassage`: convergence in law of first-passage times.

## References

* P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999, §16, for the J1
  topology on the half-line.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Cadlag

variable {a b : ℝ} {x : Cadlag ℝ} {t : ℝ≥0} {τ : ℝ≥0∞}

/-- The first-passage time of a real càdlàg path above the level `a`: the infimum of the times `t`
with `a < x t`, and `∞` when there are none. It is the hitting time `Function.hittingAfter` of the
open half-line above `a` from time `0`, read in `ℝ≥0∞ = WithTop ℝ≥0`. -/
noncomputable def firstPassage (a : ℝ) (x : Cadlag ℝ) : ℝ≥0∞ :=
  Function.hittingAfter x (Ioi a) 0

/-- The first-passage time above `a` is the hitting time of the open half-line above `a` from
time `0`. -/
theorem firstPassage_def (a : ℝ) (x : Cadlag ℝ) :
    firstPassage a x = Function.hittingAfter x (Ioi a) 0 := (rfl)

/-- A time is at most the first-passage time above `a` exactly when it is at most every time at
which the path exceeds `a`. -/
theorem le_firstPassage_iff : τ ≤ firstPassage a x ↔ ∀ t : ℝ≥0, a < x t → τ ≤ t :=
  Function.le_hittingAfter_iff.trans <| forall_congr' fun _ ↦ ⟨fun h ↦ h zero_le, fun h _ ↦ h⟩

/-- The first-passage time above `a` is before `τ` exactly when the path exceeds `a` at some time
before `τ`. -/
theorem firstPassage_lt_iff :
    firstPassage a x < τ ↔ ∃ t : ℝ≥0, (t : ℝ≥0∞) < τ ∧ a < x t := by
  simp only [lt_iff_not_ge, le_firstPassage_iff, not_forall, exists_prop]
  exact exists_congr fun _ ↦ and_comm

/-- The first-passage time above `a` is the infimum of the times at which the path exceeds `a`. -/
theorem firstPassage_eq_iInf (a : ℝ) (x : Cadlag ℝ) :
    firstPassage a x = ⨅ (t : ℝ≥0) (_ : a < x t), (t : ℝ≥0∞) :=
  eq_of_forall_le_iff fun _ ↦ by rw [le_firstPassage_iff, le_iInf₂_iff]

/-- The first-passage time above `a` is infinite exactly when the path never exceeds `a`. -/
@[simp] theorem firstPassage_eq_top_iff : firstPassage a x = ⊤ ↔ ∀ t, x t ≤ a := by
  rw [← top_le_iff, le_firstPassage_iff]
  simp

/-- The first-passage time above `a` is at most any time at which the path exceeds `a`. -/
theorem firstPassage_le_of_lt_apply (h : a < x t) : firstPassage a x ≤ t :=
  le_firstPassage_iff.1 le_rfl t h

/-- Before its first-passage time above `a`, a path is at most `a`. -/
theorem apply_le_of_lt_firstPassage (h : (t : ℝ≥0∞) < firstPassage a x) : x t ≤ a :=
  not_lt.1 fun hlt ↦ (firstPassage_le_of_lt_apply hlt).not_gt h

/-- A path that exceeds `a` exactly at the times after `t` has first-passage time `t`. -/
theorem firstPassage_eq_coe_of_forall_lt_apply_iff (h : ∀ s, a < x s ↔ t < s) :
    firstPassage a x = t := by
  refine le_antisymm (le_of_forall_gt fun r hr ↦ ?_)
    (le_firstPassage_iff.2 fun s hs ↦ ENNReal.coe_le_coe.2 ((h s).1 hs).le)
  obtain ⟨s, hts, hsr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr
  exact firstPassage_lt_iff.2 ⟨s, hsr, (h s).2 (ENNReal.coe_lt_coe.1 hts)⟩

/-- First-passage times increase with the level. -/
theorem monotone_firstPassage (x : Cadlag ℝ) : Monotone fun a ↦ firstPassage a x :=
  fun _ _ hab ↦ Function.hittingAfter_set_antitone _ _ (Ioi_subset_Ioi hab)

/-- A path that starts above `a` passes `a` at time `0`. -/
theorem firstPassage_eq_zero_of_lt_apply_zero (h : a < x 0) : firstPassage a x = 0 :=
  nonpos_iff_eq_zero.1 (by simpa using firstPassage_le_of_lt_apply h)

/-- A constant path above the level passes it at time `0`. -/
@[simp] theorem firstPassage_const_of_lt (h : a < b) : firstPassage a (const b) = 0 :=
  firstPassage_eq_zero_of_lt_apply_zero (by simpa)

/-- A constant path at most the level never passes it. -/
@[simp] theorem firstPassage_const_of_le (h : b ≤ a) : firstPassage a (const b) = ⊤ := by
  simpa using h

/-! ### Relation with the running supremum -/

/-- A path passes a level at the same time as its running supremum. -/
@[simp] theorem firstPassage_runningSup (a : ℝ) (x : Cadlag ℝ) :
    firstPassage a x.runningSup = firstPassage a x := by
  refine eq_of_forall_le_iff fun τ ↦ ?_
  simp only [le_firstPassage_iff, lt_runningSup_iff]
  exact ⟨fun h t ht ↦ h t ⟨t, le_rfl, ht⟩, fun h t ⟨s, hst, hs⟩ ↦
    (h s hs).trans (ENNReal.coe_le_coe.2 hst)⟩

/-- If a path is at most `a` up to time `t`, then it does not pass `a` before `t`. -/
theorem le_firstPassage_of_runningSup_le (h : x.runningSup t ≤ a) : t ≤ firstPassage a x := by
  rw [← firstPassage_runningSup, le_firstPassage_iff]
  exact fun s hs ↦ ENNReal.coe_le_coe.2 (x.monotone_runningSup.reflect_lt (h.trans_lt hs)).le

/-- Before its first-passage time above `a`, the running supremum of a path is at most `a`. -/
theorem runningSup_le_of_lt_firstPassage (h : (t : ℝ≥0∞) < firstPassage a x) :
    x.runningSup t ≤ a :=
  apply_le_of_lt_firstPassage (by rwa [firstPassage_runningSup])

/-! ### Semicontinuity, measurability and continuity -/

/-- The first-passage time above a level is upper semicontinuous for the J1 topology, at every
path. -/
theorem upperSemicontinuous_firstPassage (a : ℝ) : UpperSemicontinuous (firstPassage a) := by
  intro x r hr
  obtain ⟨t, htr, ht⟩ := firstPassage_lt_iff.1 hr
  -- By right continuity, the path exceeds `a` at a continuity time after `t` and before `r`.
  have hev : ∀ᶠ s : ℝ≥0 in 𝓝[>] t, a < x s ∧ (s : ℝ≥0∞) < r :=
    ((x.isCadlag.isRightContinuous t).eventually_const_lt ht).and
      (ENNReal.continuous_coe.continuousWithinAt.tendsto.eventually_lt_const htr)
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  obtain ⟨s, hs, hsb⟩ := x.dense_setOf_continuousAt.exists_between hb
  obtain ⟨hxs, hsr⟩ := hsub hsb
  filter_upwards [(continuousAt_eval_iff.2 hs).tendsto.eventually_const_lt hxs] with y hy
  exact (firstPassage_le_of_lt_apply hy).trans_lt hsr

/-- The first-passage time above a level is a Borel function on the Skorokhod space. -/
theorem measurable_firstPassage (a : ℝ) : Measurable (firstPassage a) :=
  (upperSemicontinuous_firstPassage a).measurable

/-- The first-passage time above `a` is J1-continuous at every path whose supremum over `[0, s]` is
strictly below `a` for every `s` before the passage. -/
theorem continuousAt_firstPassage
    (hx : ∀ s : ℝ≥0, (s : ℝ≥0∞) < firstPassage a x → x.runningSup s < a) :
    ContinuousAt (firstPassage a) x := by
  refine continuousAt_iff_lower_upperSemicontinuousAt.2
    ⟨fun r hr ↦ ?_, (upperSemicontinuous_firstPassage a).upperSemicontinuousAt x⟩
  obtain ⟨c, hrc, hc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr
  obtain ⟨d, hcd, hd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
  obtain ⟨s, hs, hcs, hsd⟩ := x.dense_setOf_continuousAt.exists_between (ENNReal.coe_lt_coe.1 hcd)
  have hsup : x.runningSup s < a := hx s ((ENNReal.coe_lt_coe.2 hsd).trans hd)
  filter_upwards [(continuousAt_runningSup_apply hs).tendsto.eventually_lt_const hsup] with y hy
  exact (hrc.trans (ENNReal.coe_lt_coe.2 hcs)).trans_le
    (le_firstPassage_of_runningSup_le hy.le)

/-- **Continuity of the first-passage time.** The first-passage time above `a` is J1-continuous at a
path exactly when the supremum of the path over `[0, s]` is strictly below `a` for every `s` before
the passage. -/
theorem continuousAt_firstPassage_iff :
    ContinuousAt (firstPassage a) x ↔
      ∀ s : ℝ≥0, (s : ℝ≥0∞) < firstPassage a x → x.runningSup s < a := by
  refine ⟨fun h s hs ↦ (runningSup_le_of_lt_firstPassage hs).lt_of_ne fun heq ↦ ?_,
    continuousAt_firstPassage⟩
  -- The paths `x + c` with `c > 0` pass `a` by time `s` and converge to `x` as `c → 0`.
  let y (c : ℝ) : Cadlag ℝ := ⟨fun t ↦ x t + c, x.isCadlag.continuous_comp (continuous_add_const c)⟩
  have hy : Tendsto y (𝓝[>] 0) (𝓝 x) := by
    refine tendsto_of_tendstoLocallyUniformly (TendstoUniformly.tendstoLocallyUniformly ?_)
    refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
    filter_upwards [Ioo_mem_nhdsGT hε] with c hc t
    simpa [y, abs_of_pos hc.1] using hc.2
  refine hs.not_ge (le_of_tendsto (h.tendsto.comp hy) ?_)
  filter_upwards [self_mem_nhdsWithin] with c hc
  obtain ⟨u, hus, hu⟩ := x.lt_runningSup_iff.1 ((sub_lt_self a hc).trans_eq heq.symm)
  have hpass : firstPassage a (y c) ≤ u := firstPassage_le_of_lt_apply (sub_lt_iff_lt_add.1 hu)
  exact hpass.trans (ENNReal.coe_le_coe.2 hus)

end TauCeti.Cadlag

namespace MeasureTheory

open TauCeti

/-- If random càdlàg paths converge in law for the J1 topology, their first-passage times above `a`
converge in law, provided that almost surely the limit stays strictly below `a`, in the sense of
its running supremum, at every time before its passage. -/
theorem TendstoInDistribution.firstPassage {ι Ω' : Type*} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {l : Filter ι} {X : ∀ i, Ω i → Cadlag ℝ} {Z : Ω' → Cadlag ℝ}
    (h : TendstoInDistribution X l Z μ μ') {a : ℝ}
    (hZ : ∀ᵐ ω ∂μ', ∀ s : ℝ≥0, (s : ℝ≥0∞) < (Z ω).firstPassage a → (Z ω).runningSup s < a) :
    TendstoInDistribution (fun i ω ↦ (X i ω).firstPassage a) l (fun ω ↦ (Z ω).firstPassage a)
      μ μ' := by
  have hmeas := Cadlag.measurable_firstPassage a
  -- The space of laws on `Cadlag ℝ` is metrizable, so its neighbourhood filters are countably
  -- generated. The mapping theorem thus applies to all laws near that of `Z`, for any `l`.
  let Q : ProbabilityMeasure (Cadlag ℝ) := (μ'.map Z).toProbabilityMeasure
  have hid : TendstoInDistribution (fun (_ : ProbabilityMeasure (Cadlag ℝ)) (x : Cadlag ℝ) ↦ x)
      (𝓝 Q) (fun x ↦ x) (fun P ↦ (P : Measure (Cadlag ℝ))) (Q : Measure (Cadlag ℝ)) :=
    ⟨fun _ ↦ aemeasurable_id', aemeasurable_id', by simpa [Function.id_def] using tendsto_id⟩
  have hcont : ∀ᵐ x ∂(Q : Measure (Cadlag ℝ)).map (fun x ↦ x),
      ContinuousAt (Cadlag.firstPassage a) x := by
    let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric ℝ≥0∞
    rw [Measure.map_id', Measure.coe_toProbabilityMeasure,
      ae_map_iff h.aemeasurable_limit (measurableSet_of_continuousAt _)]
    exact hZ.mono fun ω hω ↦ Cadlag.continuousAt_firstPassage hω
  exact ((hid.comp_of_ae_continuousAt (fun _ ↦ hmeas.aemeasurable) hcont).comp_tendsto
    h.tendsto).congr_map (fun i ↦ hmeas.comp_aemeasurable (h.forall_aemeasurable i))
    (hmeas.comp_aemeasurable h.aemeasurable_limit)
    (.of_forall fun i ↦ AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable
      (h.forall_aemeasurable i))
    (AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable h.aemeasurable_limit)

end MeasureTheory
