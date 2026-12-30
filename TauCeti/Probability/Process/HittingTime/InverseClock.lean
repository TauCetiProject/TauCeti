/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.HittingTime
public import TauCeti.Probability.Process.Filtration.StoppingTimes

import TauCeti.Probability.Process.HittingTime

/-!
# The inverse of a clock

A *clock* is a nondecreasing function `A` of time. Its inverse at the level `s` is the first time
`T s = inf {t ≥ t₀ | s < A t}` at which it exceeds `s`, with `T s = ⊤` if this never happens. It is
the hitting time `Function.hittingAfter A (Ioi s) t₀` of the open half-line `(s, ∞)`. Time changes
of stochastic processes, such as the one that turns a continuous local martingale into a Brownian
motion, evaluate a process at the inverse of its quadratic variation.

The strict inequality makes `T` right-continuous. For example, let the clock `A t = min t 1` stop at
time `1`. Then `T s = s` for `s < 1` and `T s = ⊤` for `1 ≤ s`, while `inf {t | s ≤ A t}` would give
the value `1` at `s = 1`. If the clock is constant on a time interval and increases after it, then
`T` jumps over that interval.

On every time axis `T` is nondecreasing and right-continuous, `s ≤ A (T s)` for right-continuous
`A`, and `t ≤ T (A t)` for nondecreasing `A`. The converse bounds, such as `A (T s) ≤ s` for
continuous `A`, need a densely ordered time axis: on `ℕ` a clock can jump over the level `s`. That
`T` inverts a strictly increasing clock, and is continuous for it, needs in addition that there is
no greatest time.

Let `A` be a random clock with left-continuous paths on a densely ordered time axis, whose inverses
`T s` are stopping times and whose initial level `A t₀` is known at the time `t₀`. Then for `t ≥ t₀`
the level `A t` is a stopping time of the filtration of the events known at the times `T s`. The
inverses of an adapted right-continuous clock are stopping times of a right-continuous filtration by
`MeasureTheory.Adapted.isStoppingTime_hittingAfter_of_isOpen_of_isRightContinuous`.

## Main results

* `Function.monotone_hittingAfter_Ioi`, `Function.isRightContinuous_hittingAfter_Ioi`: the inverse
  is nondecreasing and right-continuous.
* `Function.measurable_untopA_hittingAfter_Ioi`: the inverse is measurable.
* `IsRightContinuous.le_apply_of_hittingAfter_Ioi_eq`, `Monotone.le_apply_of_hittingAfter_Ioi_le`:
  `s ≤ A (T s)` for right-continuous `A` and `T s ≠ ⊤`, and `s ≤ A t` for every `t ≥ T s` if `A` is
  a right-continuous clock.
* `Filter.Tendsto.hittingAfter_Ioi_ne_top`: `T s ≠ ⊤` for every `s` if `A` tends to infinity.

On a densely ordered time axis:

* `Monotone.coe_le_hittingAfter_Ioi_iff`: `t ≤ T s ↔ A t ≤ s` for left-continuous clocks and levels
  `s ≥ A t₀`.
* `IsCadlag.apply_eq_of_hittingAfter_Ioi_eq`, `Continuous.apply_eq_of_hittingAfter_Ioi_eq`:
  `A (T s) = s` for levels `s ≥ A t₀` with `T s ≠ ⊤`, if `A` is continuous, or if `A` is càdlàg and
  does not jump upwards at the time `T s`. The function `A` need not be monotone.
* `Continuous.apply_untopA_min_hittingAfter_Ioi_eq`: a continuous function has the value `s` at the
  time `min T' (T s)`, if it exceeds the level `s ≥ A t₀` at some time in `[t₀, T']`.
* `Monotone.coe_le_hittingAfter_Ioi_apply_iff`: for left-continuous clocks and `t ≥ t₀`, `T (A t)`
  is the end of the interval on which the clock keeps the value `A t`.
* `Monotone.apply_untopA_hittingAfter_Ioi_apply`, `Continuous.apply_untopA_hittingAfter_Ioi`: let
  `f` have equal values at times at which `A` has equal values. Then `f (T (A t)) = f t` for a
  left-continuous clock `A` and `t ≥ t₀` with `T (A t) ≠ ⊤`. If `A` and `f` are continuous and all
  times `T s` are finite, then `s ↦ f (T s)` is continuous.
* `StrictMono.hittingAfter_Ioi_apply`, `StrictMono.continuous_hittingAfter_Ioi`: if there is no
  greatest time, then `T (A t) = t` for strictly increasing clocks and `t ≥ t₀`, and `T` is
  continuous.
* `MeasureTheory.isStoppingTime_apply_ofStoppingTimes_hittingAfter_Ioi`: for a clock with
  left-continuous paths whose inverses are stopping times and whose level `A t₀` is known at the
  time `t₀`, the level `A t` is, for `t ≥ t₀`, a stopping time of the time-changed filtration.

## References

* D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter V, §1.
-/

public section

open Filter Function Set
open scoped Topology

variable {ι α : Type*} [ConditionallyCompleteLinearOrder ι] {A : ι → α} {s : α} {t t₀ u : ι}

/-- For every function `A` the inverse `s ↦ inf {t ≥ t₀ | s < A t}` is nondecreasing. -/
theorem Function.monotone_hittingAfter_Ioi {ι α : Type*} [ConditionallyCompleteLattice ι]
    [Preorder α] (A : ι → α) (t₀ : ι) : Monotone fun s ↦ hittingAfter A (Ioi s) t₀ :=
  fun _ _ hs ↦ hittingAfter_set_antitone A t₀ (Ioi_subset_Ioi hs)

/-- For every function `A` the inverse `s ↦ inf {t ≥ t₀ | s < A t}` is right-continuous, also where
it becomes infinite. -/
theorem Function.isRightContinuous_hittingAfter_Ioi [TopologicalSpace ι] [OrderTopology ι]
    [LinearOrder α] [TopologicalSpace α] [ClosedIciTopology α] (A : ι → α) (t₀ : ι) :
    IsRightContinuous fun s ↦ hittingAfter A (Ioi s) t₀ := by
  refine fun s ↦ tendsto_order.2 ⟨fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact hτ.trans_le (monotone_hittingAfter_Ioi A t₀ (le_of_lt hr))
  · obtain ⟨t, ht₀, htτ, hst⟩ := hittingAfter_lt_iff_exists.1 hτ
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hst)] with r hr
    exact (hittingAfter_le_of_mem ht₀ hr).trans_lt htτ

/-- For every function `A` the inverse `s ↦ inf {t ≥ t₀ | s < A t}` is measurable. Where it is
infinite it is given an arbitrary value. -/
theorem Function.measurable_untopA_hittingAfter_Ioi [Nonempty ι] [TopologicalSpace ι]
    [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
    [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (A : ι → α) (t₀ : ι) :
    Measurable fun s ↦ (hittingAfter A (Ioi s) t₀).untopA :=
  (monotone_hittingAfter_Ioi A t₀).measurable.untopA

section FirstPassage

variable [TopologicalSpace ι] [OrderTopology ι] [TopologicalSpace α]

/-- A right-continuous function `A` is at least `s` at the time `inf {t ≥ t₀ | s < A t}`. -/
theorem IsRightContinuous.le_apply_of_hittingAfter_Ioi_eq [Preorder α] [ClosedIciTopology α]
    (hc : IsRightContinuous A) (h : hittingAfter A (Ioi s) t₀ = t) : s ≤ A t := by
  obtain ⟨u, hu, -, hmem⟩ :=
    hc.exists_hittingAfter_eq_and_mem_closure (h.trans_ne (WithTop.coe_ne_top (a := t)))
  obtain rfl : u = t := WithTop.coe_injective (hu.symm.trans h)
  exact closure_minimal Ioi_subset_Ici_self isClosed_Ici hmem

/-- **A càdlàg function `A` has the value `s` at the time `t = inf {t ≥ t₀ | s < A t}`** if it does
not jump upwards at `t`, for every level `s ≥ A t₀` at which this time is finite, on a densely
ordered time axis. -/
theorem IsCadlag.apply_eq_of_hittingAfter_Ioi_eq [DenselyOrdered ι] [LinearOrder α]
    [OrderClosedTopology α] (hc : IsCadlag A) (hA : A t ≤ leftLim A t) (h0 : A t₀ ≤ s)
    (h : hittingAfter A (Ioi s) t₀ = t) : A t = s := by
  refine le_antisymm ?_ (hc.isRightContinuous.le_apply_of_hittingAfter_Ioi_eq h)
  rcases (WithTop.coe_le_coe.1 (h ▸ start_le_hittingAfter A _ t₀) : t₀ ≤ t).eq_or_lt with rfl | ht
  · exact h0
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨t₀, ht⟩
  -- Before the time `t` the function is at most `s`, so its left limit at `t` is too.
  refine hA.trans (le_of_tendsto (hc.tendsto_nhdsLT_leftLim t) ?_)
  filter_upwards [Ioo_mem_nhdsLT ht] with u hu
  exact notMem_Ioi.1 (notMem_of_lt_hittingAfter hu.1.le (h ▸ WithTop.coe_lt_coe.2 hu.2))

/-- **A continuous function `A` has the value `s` at the time `inf {t ≥ t₀ | s < A t}`**, for every
level `s ≥ A t₀` at which this time is finite, on a densely ordered time axis. For a clock `A` with
inverse `T` this is the identity `A (T s) = s`. -/
theorem Continuous.apply_eq_of_hittingAfter_Ioi_eq [DenselyOrdered ι] [LinearOrder α]
    [OrderClosedTopology α] (hc : Continuous A) (h0 : A t₀ ≤ s)
    (h : hittingAfter A (Ioi s) t₀ = t) : A t = s :=
  hc.isCadlag.apply_eq_of_hittingAfter_Ioi_eq hc.continuousWithinAt.leftLim_eq.ge h0 h

/-- On a densely ordered, conditionally complete time axis, a continuous function `A` which is at
most `s` at time `t₀` and exceeds `s` at some time in `[t₀, T]` has the value `s` at its first
passage above `s` after `t₀`, cut off at `T`. -/
theorem Continuous.apply_untopA_min_hittingAfter_Ioi_eq [Nonempty ι] [DenselyOrdered ι]
    [LinearOrder α] [OrderClosedTopology α] {T : ι} (hc : Continuous A) (h0 : A t₀ ≤ s)
    (hex : ∃ u ∈ Icc t₀ T, s < A u) :
    A (min (T : WithTop ι) (hittingAfter A (Ioi s) t₀)).untopA = s := by
  obtain ⟨u, hu, hsu⟩ := hex
  have hT := (hittingAfter_le_of_mem (f := A) (A := Ioi s) hu.1 hsu).trans
    (WithTop.coe_le_coe.2 hu.2)
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hT)
  rw [min_eq_right hT, ← hv, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  exact hc.apply_eq_of_hittingAfter_Ioi_eq h0 hv.symm

end FirstPassage

namespace Monotone

/-- A time `t` is never after the inverse of a clock at the level `A t`. -/
theorem coe_le_hittingAfter_Ioi_apply [Preorder α] (hA : Monotone A) (t₀ t : ι) :
    t ≤ hittingAfter A (Ioi (A t)) t₀ :=
  le_hittingAfter fun _ _ hu ↦ WithTop.coe_le_coe.2 (hA.reflect_lt hu).le

variable [TopologicalSpace ι] [OrderTopology ι] [TopologicalSpace α]

/-- A right-continuous clock `A` is at least `s` from the time `inf {t ≥ t₀ | s < A t}` on. -/
theorem le_apply_of_hittingAfter_Ioi_le [Preorder α] [ClosedIciTopology α] (hA : Monotone A)
    (hc : IsRightContinuous A) (h : hittingAfter A (Ioi s) t₀ ≤ t) : s ≤ A t := by
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 (h.trans_lt (WithTop.coe_lt_top t)).ne
  exact (hc.le_apply_of_hittingAfter_Ioi_eq hu.symm).trans (hA (WithTop.coe_le_coe.1 (hu ▸ h)))

variable [DenselyOrdered ι] [LinearOrder α]

/-- On a densely ordered time axis, for a left-continuous clock `A` and a level `s ≥ A t₀`, the time
`t` is at most the inverse `inf {u ≥ t₀ | s < A u}` exactly when `A t ≤ s`. -/
theorem coe_le_hittingAfter_Ioi_iff [ClosedIicTopology α] (hA : Monotone A)
    (hc : IsLeftContinuous A) (h0 : A t₀ ≤ s) : t ≤ hittingAfter A (Ioi s) t₀ ↔ A t ≤ s := by
  refine ⟨fun h ↦ ?_, fun h ↦ le_hittingAfter fun u _ hu ↦
    WithTop.coe_le_coe.2 (hA.reflect_lt (h.trans_lt hu)).le⟩
  rcases le_total t t₀ with ht | ht
  · exact (hA ht).trans h0
  · exact hc.apply_le_of_le_hittingAfter_Ioi h0 ht h

/-- **The plateau identity.** For a left-continuous clock on a densely ordered time axis and
`t₀ ≤ t ≤ u`, the time `u` is at most `inf {v ≥ t₀ | A t < A v}` exactly when `A u = A t`. -/
theorem coe_le_hittingAfter_Ioi_apply_iff [ClosedIicTopology α] (hA : Monotone A)
    (hc : IsLeftContinuous A) (ht : t₀ ≤ t) (htu : t ≤ u) :
    u ≤ hittingAfter A (Ioi (A t)) t₀ ↔ A u = A t :=
  (hA.coe_le_hittingAfter_Ioi_iff hc (hA ht)).trans (hA htu).ge_iff_eq'

end Monotone

namespace StrictMono

variable [DenselyOrdered ι] [NoMaxOrder ι]

/-- On a densely ordered time axis without a greatest element, the inverse of a strictly increasing
clock at the level `A t`, for `t ≥ t₀`, is `t`. -/
theorem hittingAfter_Ioi_apply [Preorder α] (hA : StrictMono A) (ht : t₀ ≤ t) :
    hittingAfter A (Ioi (A t)) t₀ = t :=
  hittingAfter_eq_coe_of_forall_mem_iff ht fun _ _ ↦ hA.lt_iff_lt

/-- **The inverse of a strictly increasing clock is continuous**, also where it becomes infinite, on
a densely ordered time axis without a greatest element. The clock need not be continuous. -/
theorem continuous_hittingAfter_Ioi [TopologicalSpace ι] [OrderTopology ι] [LinearOrder α]
    [TopologicalSpace α] [OrderClosedTopology α] (hA : StrictMono A) (t₀ : ι) :
    Continuous fun s ↦ hittingAfter A (Ioi s) t₀ := by
  refine continuous_iff_continuousAt.2 fun s ↦ continuousAt_iff_continuous_left'_right'.2
    ⟨tendsto_order.2 ⟨fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩, isRightContinuous_hittingAfter_Ioi A t₀ s⟩
  · obtain ⟨v, hτv, hv⟩ := WithTop.lt_iff_exists_coe_btwn.1 hτ
    obtain ⟨w, hvw, hw⟩ := WithTop.lt_iff_exists_coe_btwn.1 hv
    rcases lt_or_ge v t₀ with hv₀ | hv₀
    · exact .of_forall fun r ↦
        hτv.trans ((WithTop.coe_lt_coe.2 hv₀).trans_le (start_le_hittingAfter A _ t₀))
    have hvw := WithTop.coe_lt_coe.1 hvw
    have hvs : A v < s :=
      (hA hvw).trans_le (notMem_Ioi.1 (notMem_of_lt_hittingAfter (hv₀.trans hvw.le) hw))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hvs)] with r hr
    exact hτv.trans_le (le_hittingAfter fun u _ hu ↦
      WithTop.coe_le_coe.2 (hA.lt_iff_lt.1 (hr.trans hu)).le)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (monotone_hittingAfter_Ioi A t₀ (le_of_lt hr)).trans_lt hτ

end StrictMono

/-- If a function `A` tends to infinity, then the time `inf {t ≥ t₀ | s < A t}` is finite for every
level `s`. -/
theorem Filter.Tendsto.hittingAfter_Ioi_ne_top {ι α : Type*} [Preorder ι] [InfSet ι]
    [IsDirectedOrder ι] [Preorder α] [NoMaxOrder α] {A : ι → α} (h : Tendsto A atTop atTop)
    (s : α) (t₀ : ι) : hittingAfter A (Ioi s) t₀ ≠ ⊤ := by
  have : Nonempty ι := ⟨t₀⟩
  obtain ⟨t, h1, h2⟩ := ((eventually_ge_atTop t₀).and (h.eventually_gt_atTop s)).exists
  exact fun h3 ↦ hittingAfter_eq_top_iff.1 h3 t h1 h2

namespace Monotone

variable [Nonempty ι] [TopologicalSpace ι] [OrderTopology ι] [DenselyOrdered ι] [LinearOrder α]
  [TopologicalSpace α] {β : Type*} {f : ι → β}

/-- **Following the time change by the clock recovers the function.** On a densely ordered time axis
let the clock `A` be left-continuous, and let `f` have equal values at any two times at which `A`
has equal values. For `t ≥ t₀`, if the time `inf {u ≥ t₀ | A t < A u}` is finite, then the value of
`f` at this time is `f t`, also where `A` is constant on an interval after `t`. -/
theorem apply_untopA_hittingAfter_Ioi_apply [ClosedIicTopology α] (hA : Monotone A)
    (hc : IsLeftContinuous A) (hfin : hittingAfter A (Ioi (A t)) t₀ ≠ ⊤)
    (hf : f.FactorsThrough A) (ht : t₀ ≤ t) :
    f (hittingAfter A (Ioi (A t)) t₀).untopA = f t := by
  have h := (WithTop.le_untopA_iff hfin).2 (hA.coe_le_hittingAfter_Ioi_apply t₀ t)
  exact hf ((hA.coe_le_hittingAfter_Ioi_apply_iff hc ht h).1 (WithTop.coe_untopD_le _ _))

end Monotone

namespace Continuous

variable [Nonempty ι] [TopologicalSpace ι] [OrderTopology ι] [DenselyOrdered ι] [LinearOrder α]
  [TopologicalSpace α] {β : Type*} {f : ι → β}

/-- **The time change of a continuous function is continuous.** On a densely ordered time axis let
`A` be a continuous function for which the time `inf {t ≥ t₀ | s < A t}` is finite for every level
`s`, and let the continuous function `f` have equal values at any two times at which `A` has equal
values. Then the value of `f` at the time `inf {t ≥ t₀ | s < A t}` is a continuous function of the
level `s`, although this time can jump across intervals on which `A` is constant. The function `A`
need neither be monotone nor tend to infinity. -/
theorem apply_untopA_hittingAfter_Ioi [OrderClosedTopology α] [TopologicalSpace β]
    (hc : Continuous A) (hfin : ∀ s, hittingAfter A (Ioi s) t₀ ≠ ⊤)
    (hfc : Continuous f) (hf : f.FactorsThrough A) :
    Continuous fun s ↦ f (hittingAfter A (Ioi s) t₀).untopA := by
  -- the order topology of the levels is coarser than the given one, so it is enough to consider it
  have hle : ‹TopologicalSpace α› ≤ Preorder.topology α := by
    refine le_generateFrom ?_
    rintro _ ⟨a, rfl | rfl⟩
    exacts [isOpen_Ioi, isOpen_Iio]
  refine continuous_le_dom hle ?_
  replace hc := continuous_le_rng hle hc
  let : TopologicalSpace α := Preorder.topology α
  have : OrderTopology α := ⟨rfl⟩
  let T (s : α) : ι := (hittingAfter A (Ioi s) t₀).untopA
  have hTA (s : α) : A (T s) = max s (A t₀) := by
    rcases le_or_gt (A t₀) s with hs | hs
    · have h : hittingAfter A (Ioi s) t₀ = T s := by
        simp only [T, WithTop.untopA_eq_untop (hfin s), WithTop.coe_untop]
      rw [hc.apply_eq_of_hittingAfter_Ioi_eq hs h, max_eq_left hs]
    · have h : T s = t₀ := by
        simp only [T, hittingAfter_eq_start (f := A) (mem_Ioi.2 hs),
          WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
      rw [h, max_eq_right hs.le]
  have hTm : Monotone T := fun _ s hrs ↦
    WithTop.untopA_mono (hfin s) (monotone_hittingAfter_Ioi A t₀ hrs)
  refine continuous_iff_continuousAt.2 fun s ↦
    continuousAt_iff_continuous_left'_right'.2 ⟨?_, ?_⟩
  · rcases eq_or_neBot (𝓝[<] s) with hs | hs
    · simp [ContinuousWithinAt, hs]
    -- the limit of `T` from the left and the value of `T` are in the same plateau of `A`
    have hlim := hTm.tendsto_nhdsLT s
    have hl : A (sSup (T '' Iio s)) = A (T s) := by
      refine tendsto_nhds_unique ((hc.tendsto _).comp hlim) ?_
      simp only [comp_def, hTA]
      exact ((continuous_id.max continuous_const).tendsto s).mono_left nhdsWithin_le_nhds
    rw [ContinuousWithinAt, ← hf hl]
    exact (hfc.tendsto _).comp hlim
  · exact (hfc.tendsto _).comp ((WithTop.tendsto_untopA (hfin s)).comp
      (isRightContinuous_hittingAfter_Ioi A t₀ s))

end Continuous

namespace MeasureTheory

/-- **The time shown by a clock is a stopping time of the time-changed filtration.** Let `A` be a
random clock with left-continuous paths on a densely ordered time axis, whose inverses
`T s = inf {t ≥ t₀ | s < A t}` are stopping times and whose initial level `A t₀` is known at the
time `t₀`. Then for every `t ≥ t₀` the level `A t` is a stopping time of the filtration of the
events known at the times `T s`. -/
theorem isStoppingTime_apply_ofStoppingTimes_hittingAfter_Ioi {Ω : Type*} {m : MeasurableSpace Ω}
    [TopologicalSpace ι] [OrderTopology ι] [FirstCountableTopology ι] [DenselyOrdered ι]
    [LinearOrder α] [TopologicalSpace α] [ClosedIicTopology α] {ℱ : Filtration ι m} {A : ι → Ω → α}
    (hT : ∀ s, IsStoppingTime ℱ fun ω ↦ Function.hittingAfter (A · ω) (Ioi s) t₀)
    (hA : ∀ ω, Monotone (A · ω)) (hc : ∀ ω, IsLeftContinuous (A · ω))
    (h0 : ∀ s, MeasurableSet[ℱ t₀] {ω | A t₀ ω ≤ s}) (ht : t₀ ≤ t) :
    IsStoppingTime (ℱ.ofStoppingTimes (fun s ω ↦ Function.hittingAfter (A · ω) (Ioi s) t₀) hT
      fun _ _ hs ω ↦ monotone_hittingAfter_Ioi (A · ω) t₀ hs)
      fun ω ↦ (A t ω : WithTop α) := by
  intro s
  refine (Filtration.measurableSet_ofStoppingTimes_iff ..).2 ?_
  have hstart : ℱ t₀ ≤ (hT s).measurableSpace :=
    (hT s).le_measurableSpace_of_const_le fun ω ↦ start_le_hittingAfter _ _ _
  convert (hstart _ (h0 s)).inter ((hT s).measurableSet_ge' t) using 1
  ext ω
  simp only [mem_ofPred_eq, mem_inter_iff, WithTop.coe_le_coe]
  exact ⟨fun h ↦ ⟨(hA ω ht).trans h, ((hA ω).coe_le_hittingAfter_Ioi_iff (hc ω)
    ((hA ω ht).trans h)).2 h⟩, fun h ↦ ((hA ω).coe_le_hittingAfter_Ioi_iff (hc ω) h.1).1 h.2⟩

end MeasureTheory
