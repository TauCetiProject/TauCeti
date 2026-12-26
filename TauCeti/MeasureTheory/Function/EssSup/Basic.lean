/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Essential suprema on the support of a measure

For a lower semicontinuous function with values in a complete linear order with a first-countable
order topology, such as `ℝ≥0∞` or `EReal`, its essential supremum is its pointwise supremum on the
support, provided that support is conull. In particular this holds on hereditarily Lindelöf
spaces, without a finiteness assumption on the measure.

This identifies essential bounds on continuous observables, such as distance from a fixed
point, with geometric bounds on the support. Lower semicontinuity is important: an upward
change at a single null point need not affect the essential supremum. Without any assumption on
the support, a function lower semicontinuous at a point of the support is at most its essential
supremum there (`TauCeti.le_essSup_of_lowerSemicontinuousAt`).

An almost everywhere bound on the absolute value of a real function, with respect to a measure
whose almost-everywhere filter is nontrivial, is nonnegative (`TauCeti.nonneg_of_ae_abs_le`), and
so is one on a set of nonzero measure (`TauCeti.nonneg_of_ae_restrict_abs_le`). The same holds
for an almost everywhere bound on the norm of a function into a seminormed group
(`TauCeti.nonneg_of_ae_restrict_norm_le`). An essentially bounded real function is almost
everywhere bounded above and below (`MeasureTheory.MemLp.isBoundedUnder_le` and
`MeasureTheory.MemLp.isBoundedUnder_ge`), as Mathlib's `ae_le_essSup` and `ae_essInf_le` require.

The file also records two facts about the essential oscillation `essSup f μ - essInf f μ` of a
real function: a function with values in an interval of length `L` has essential oscillation at
most `L` (`TauCeti.essSup_sub_essInf_le`), and the essential oscillation of an essentially
bounded function does not increase when the measure is replaced by an absolutely continuous one,
for example its restriction to a smaller set (`TauCeti.essSup_sub_essInf_mono_measure`). These
make the essential oscillation on a ball the smallest length of an interval containing the
function there, monotone in the radius, which is how oscillation decay estimates are iterated.
Finally, a function with values in a densely ordered conditionally complete linear order is almost
everywhere at most the supremum of the levels that it exceeds on a set of positive measure, when
these levels are bounded above (`TauCeti.ae_le_csSup_of_bddAbove`). In particular, it is almost
everywhere at most every bound on these levels (`TauCeti.ae_le_of_forall_measure_setOf_lt_ne_zero`);
for an `ℝ≥0∞`-valued function it suffices to test the finite levels
(`TauCeti.ae_le_of_forall_nnreal_measure_setOf_lt_ne_zero`).
-/

public section

open MeasureTheory

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}

/-- The essential supremum of a lower semicontinuous function with values in a complete linear
order with a first-countable order topology, such as `ℝ≥0∞`, is its supremum on the support,
whenever the support is conull. -/
theorem essSup_eq_iSup_support {β : Type*} [CompleteLinearOrder β] [TopologicalSpace β]
    [FirstCountableTopology β] [OrderTopology β] (f : X → β)
    (hf : LowerSemicontinuous f) (hμ : μ.support ∈ ae μ) :
    essSup f μ = ⨆ x ∈ μ.support, f x := by
  refine le_antisymm (essSup_le_of_ae_le _ ?_) (iSup₂_le fun x hx ↦ ?_)
  · filter_upwards [hμ] with x hx using le_iSup₂_of_le x hx le_rfl
  · exact μ.support_subset_of_isClosed (hf.isClosed_preimage (essSup f μ)) ae_le_essSup hx

/-- A function with values in a complete linear order with a first-countable order topology, such
as `ℝ≥0∞`, that is lower semicontinuous at a point of the support of `μ` is at most its essential
supremum there. -/
theorem le_essSup_of_lowerSemicontinuousAt {β : Type*} [CompleteLinearOrder β]
    [TopologicalSpace β] [FirstCountableTopology β] [OrderTopology β] {f : X → β} {x : X}
    (hf : LowerSemicontinuousAt f x) (hx : x ∈ μ.support) : f x ≤ essSup f μ := by
  by_contra h
  -- Near `x`, `f` exceeds its essential supremum, on a set that has positive measure.
  have hpos := (μ.mem_support_iff_forall x).1 hx _ (hf _ (not_le.1 h))
  have hnull : μ {y | essSup f μ < f y} = 0 := by
    simpa only [ae_iff, not_le] using ae_le_essSup (f := f) (μ := μ)
  exact hpos.ne' hnull

section Oscillation

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

/-- An almost everywhere bound on the absolute value of a real function is nonnegative, as long as
the measure is nonzero. -/
theorem nonneg_of_ae_abs_le [(ae ν).NeBot] {g : α → ℝ} {W : ℝ} (h : ∀ᵐ x ∂ν, |g x| ≤ W) :
    0 ≤ W := by
  obtain ⟨x, hx⟩ := h.exists
  exact (abs_nonneg _).trans hx

/-- An almost everywhere bound on the absolute value of a real function on a set of nonzero
measure is nonnegative. -/
theorem nonneg_of_ae_restrict_abs_le {s : Set α} (hs : ν s ≠ 0) {g : α → ℝ} {W : ℝ}
    (h : ∀ᵐ x ∂ν.restrict s, |g x| ≤ W) : 0 ≤ W :=
  have : (ae (ν.restrict s)).NeBot := ae_restrict_neBot.2 hs
  nonneg_of_ae_abs_le h

/-- An almost everywhere bound on the norm of a function on a set of nonzero measure is
nonnegative. -/
theorem nonneg_of_ae_restrict_norm_le {E : Type*} [SeminormedAddGroup E] {s : Set α}
    (hs : ν s ≠ 0) {g : α → E} {W : ℝ} (h : ∀ᵐ x ∂ν.restrict s, ‖g x‖ ≤ W) : 0 ≤ W :=
  nonneg_of_ae_restrict_abs_le hs (g := fun x ↦ ‖g x‖)
    (h.mono fun _ hx ↦ (abs_norm _).trans_le hx)

open scoped ENNReal in
/-- An essentially bounded real function is almost everywhere bounded above. -/
theorem _root_.MeasureTheory.MemLp.isBoundedUnder_le {f : α → ℝ} (hf : MemLp f ∞ ν) :
    Filter.IsBoundedUnder (· ≤ ·) (ae ν) f := by
  obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.1
    (eLpNorm_exponent_top hf.aestronglyMeasurable ▸ hf.eLpNorm_lt_top)
  exact Filter.isBoundedUnder_of_eventually_le (a := (C : ℝ))
    ((Filter.eventually_map.1 hC).mono fun x hx ↦ (Real.le_norm_self _).trans hx)

open scoped ENNReal in
/-- An essentially bounded real function is almost everywhere bounded below. -/
theorem _root_.MeasureTheory.MemLp.isBoundedUnder_ge {f : α → ℝ} (hf : MemLp f ∞ ν) :
    Filter.IsBoundedUnder (· ≥ ·) (ae ν) f :=
  Filter.isBoundedUnder_le_neg.1 hf.neg.isBoundedUnder_le

/-- A real function taking values almost everywhere in an interval of length `L` has essential
oscillation at most `L`. -/
theorem essSup_sub_essInf_le [(ae ν).NeBot] {f : α → ℝ} {m L : ℝ}
    (hf : ∀ᵐ x ∂ν, f x ∈ Set.Icc m (m + L)) : essSup f ν - essInf f ν ≤ L := by
  have hsup : essSup f ν ≤ m + L := essSup_le_of_ae_le _ (hf.mono fun _ hx => hx.2)
    (Filter.isCoboundedUnder_le_of_eventually_le _ (hf.mono fun _ hx => hx.1))
  have hinf : m ≤ essInf f ν := le_essInf_of_ae_le _ (hf.mono fun _ hx => hx.1)
    (Filter.isCoboundedUnder_ge_of_eventually_le _ (hf.mono fun _ hx => hx.2))
  linarith

/-- Over a measure with `ae ν = ⊥`, the essential oscillation of a real function is `0`. -/
theorem essSup_sub_essInf_of_ae_eq_bot {f : α → ℝ} (h : ae ν = ⊥) :
    essSup f ν - essInf f ν = 0 := by
  simp [essSup, essInf, h, Filter.limsup_eq, Filter.liminf_eq]

/-- The essential oscillation of a real function that is essentially bounded with respect to `ν'`
does not increase when `ν'` is replaced by a measure `ν ≪ ν'`, for example by its restriction to
a smaller set. -/
theorem essSup_sub_essInf_mono_measure {ν' : Measure α} {f : α → ℝ} (hν : ν ≪ ν')
    (hf₁ : Filter.IsBoundedUnder (· ≤ ·) (ae ν') f)
    (hf₂ : Filter.IsBoundedUnder (· ≥ ·) (ae ν') f) :
    essSup f ν - essInf f ν ≤ essSup f ν' - essInf f ν' := by
  by_cases hne : (ae ν).NeBot
  · refine essSup_sub_essInf_le (m := essInf f ν') (hν.ae_le ?_)
    filter_upwards [ae_le_essSup hf₁, ae_essInf_le hf₂] with x hx₁ hx₂
    exact ⟨hx₂, by linarith⟩
  · rw [Filter.not_neBot] at hne
    rw [essSup_sub_essInf_of_ae_eq_bot hne, sub_nonneg]
    by_cases hne' : (ae ν').NeBot
    · exact Filter.liminf_le_limsup hf₁ hf₂
    · rw [Filter.not_neBot] at hne'
      exact (sub_eq_zero.1 (essSup_sub_essInf_of_ae_eq_bot (f := f) hne')).ge

/-- Let `f` be a function with values in a densely ordered linear order with a first-countable
order topology, such as `ℝ≥0∞`. If every level `c` that `f` exceeds on a set of positive measure is
at most `k`, then `f ≤ k` almost everywhere. -/
theorem ae_le_of_forall_measure_setOf_lt_ne_zero {β : Type*} [LinearOrder β] [DenselyOrdered β]
    [TopologicalSpace β] [OrderTopology β] [FirstCountableTopology β] {f : α → β} {k : β}
    (h : ∀ c, ν {x | c < f x} ≠ 0 → c ≤ k) : ∀ᵐ x ∂ν, f x ≤ k := by
  refine eventually_le_const_iff_forall_gt_eventually_lt_const.2 fun b hb ↦ ?_
  obtain ⟨c, hkc, hcb⟩ := exists_between hb
  have hc : ν {x | c < f x} = 0 := by_contra fun hc ↦ (h c hc).not_gt hkc
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hc] with x hx
  exact (not_lt.1 hx).trans_lt hcb

open scoped ENNReal in
/-- An `ℝ≥0∞`-valued function is at most `k` almost everywhere if every finite level `c` that it
exceeds on a set of positive measure is at most `k`. -/
theorem ae_le_of_forall_nnreal_measure_setOf_lt_ne_zero {g : α → ℝ≥0∞} {k : ℝ≥0∞}
    (h : ∀ c : NNReal, ν {x | (c : ℝ≥0∞) < g x} ≠ 0 → (c : ℝ≥0∞) ≤ k) :
    ∀ᵐ x ∂ν, g x ≤ k :=
  ae_le_of_forall_measure_setOf_lt_ne_zero fun c hc ↦ by
    lift c to NNReal using fun hc' ↦ by simp [hc'] at hc
    exact h c hc

/-- Let `f` be a function with values in a densely ordered conditionally complete linear order
with a first-countable order topology, such as `ℝ`. If `f` is not almost everywhere at most `k`
and the levels `l ≥ k` that it exceeds on a set of positive measure are bounded above, with
supremum `M`, then `f ≤ M` almost everywhere and `k < M`. -/
theorem ae_le_csSup_of_bddAbove {β : Type*} [ConditionallyCompleteLinearOrder β] [DenselyOrdered β]
    [TopologicalSpace β] [OrderTopology β] [FirstCountableTopology β] (f : α → β) {k : β}
    (hk : ¬ ∀ᵐ x ∂ν, f x ≤ k) (hbdd : BddAbove {l : β | k ≤ l ∧ ¬ ∀ᵐ x ∂ν, f x ≤ l}) :
    (∀ᵐ x ∂ν, f x ≤ sSup {l : β | k ≤ l ∧ ¬ ∀ᵐ x ∂ν, f x ≤ l}) ∧
    k < sSup {l : β | k ≤ l ∧ ¬ ∀ᵐ x ∂ν, f x ≤ l} := by
  set L : Set β := {l | k ≤ l ∧ ¬ ∀ᵐ x ∂ν, f x ≤ l}
  have hkL : k ∈ L := ⟨le_rfl, hk⟩
  set M := sSup L
  have hle : ∀ᵐ x ∂ν, f x ≤ M := ae_le_of_forall_measure_setOf_lt_ne_zero fun c hc ↦ by
    rcases lt_or_ge c k with hck | hkc
    · exact hck.le.trans (le_csSup hbdd hkL)
    · exact le_csSup hbdd ⟨hkc, fun h ↦ hc (by simpa only [not_le] using ae_iff.1 h)⟩
  exact ⟨hle, lt_of_not_ge fun hMk ↦ hk (hle.mono fun x hx ↦ hx.trans hMk)⟩

/-- The essential oscillation `φ ρ` of a function `v` on a ball `B(x₀, ρ)` for an open-positive
measure is nonnegative and monotone in `ρ ∈ (0, R₁]`, and at most `2 M` at `R₁`, if `|v| ≤ M`
almost everywhere on `B(x₀, R₁)`. -/
theorem essSup_sub_essInf_nonneg_monotoneOn_ball {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {mu : Measure X} [mu.IsOpenPosMeasure] (x₀ : X) {R₁ M : ℝ}
    {v : X → ℝ} {φ : ℝ → ℝ}
    (hφ : ∀ ρ, φ ρ = essSup v (mu.restrict (Metric.ball x₀ ρ)) -
      essInf v (mu.restrict (Metric.ball x₀ ρ)))
    (hR₁ : 0 < R₁) (hM : ∀ᵐ x ∂mu.restrict (Metric.ball x₀ R₁), |v x| ≤ M) :
    (∀ ρ ∈ Set.Ioc 0 R₁, 0 ≤ φ ρ) ∧ MonotoneOn φ (Set.Ioc 0 R₁) ∧ φ R₁ ≤ 2 * M := by
  have hbdd : ∀ ρ ≤ R₁, _ ∧ _ := fun ρ hρ =>
    Filter.isBoundedUnder_le_abs.mp (Filter.isBoundedUnder_of_eventually_le
      (ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hρ) hM))
  have hne : ∀ ρ, 0 < ρ → (ae (mu.restrict (Metric.ball x₀ ρ))).NeBot := fun ρ hρ =>
    ae_restrict_neBot.2 (Metric.measure_ball_pos mu x₀ hρ).ne'
  refine ⟨fun ρ hρ => ?_, fun ρ hρ ρ' hρ' hρρ' => ?_, ?_⟩
  · have := hne ρ hρ.1
    rw [hφ]
    exact sub_nonneg.2 (Filter.liminf_le_limsup (hbdd ρ hρ.2).1 (hbdd ρ hρ.2).2)
  · have := hne ρ hρ.1
    rw [hφ, hφ]
    exact essSup_sub_essInf_mono_measure (Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono (Metric.ball_subset_ball hρρ') le_rfl)) (hbdd ρ' hρ'.2).1
      (hbdd ρ' hρ'.2).2
  · have := hne R₁ hR₁
    rw [hφ]
    refine essSup_sub_essInf_le (m := -M) ?_
    filter_upwards [hM] with x hx
    rw [abs_le] at hx
    exact ⟨hx.1, by linarith only [hx.2]⟩

end Oscillation

end TauCeti

namespace MeasureTheory

/-- For a measure `μ` on `ℝ` and `h ≥ 0`, the essential supremum of `ENNReal.ofReal` is at most
`ENNReal.ofReal h` if and only if `μ` gives zero mass to `(h, ∞)`. -/
theorem essSup_ofReal_le_ofReal_iff (μ : Measure ℝ) {h : ℝ} (hh : 0 ≤ h) :
    essSup ENNReal.ofReal μ ≤ ENNReal.ofReal h ↔ μ (Set.Ioi h) = 0 := by
  have h1 : essSup ENNReal.ofReal μ ≤ ENNReal.ofReal h ↔
      ∀ᵐ x ∂μ, ENNReal.ofReal x ≤ ENNReal.ofReal h :=
    ⟨fun hle ↦ (ae_le_essSup (μ := μ) (f := ENNReal.ofReal)).mono fun _ hx ↦ hx.trans hle,
      essSup_le_of_ae_le _⟩
  rw [h1, ae_iff]
  have hset : {x : ℝ | ¬ ENNReal.ofReal x ≤ ENNReal.ofReal h} = Set.Ioi h := by
    ext x
    simp only [Set.mem_ofPred_eq, not_le, Set.mem_Ioi, ENNReal.ofReal_le_ofReal_iff hh]
  rw [hset]

/-- If a measure `μ` on `ℝ` has a null upper tail, then `essSup ENNReal.ofReal μ` is finite. -/
theorem essSup_ofReal_ne_top {μ : Measure ℝ} (hμ : ∃ h, μ (Set.Ioi h) = 0) :
    essSup ENNReal.ofReal μ ≠ ⊤ := by
  obtain ⟨h, hh⟩ := hμ
  have hle : essSup ENNReal.ofReal μ ≤ ENNReal.ofReal (max h 0) :=
    (essSup_ofReal_le_ofReal_iff μ (le_max_right h 0)).2
      (measure_mono_null (Set.Ioi_subset_Ioi (le_max_left h 0)) hh)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

end MeasureTheory
