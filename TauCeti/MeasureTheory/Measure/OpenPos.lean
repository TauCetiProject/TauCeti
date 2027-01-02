/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Consequences of positivity on open sets

Mathlib's `Metric.measure_ball_pos` says that a measure positive on nonempty open sets gives
positive measure to every ball of positive radius. In a proper space, where balls are bounded and
so have finite measure under a measure finite on compact sets, the same holds for the real-valued
measure `μ.real`, and likewise for closed balls; so a set `S` with density at least `c` in a ball,
`c μ(ball x R) ≤ μ(ball x R ∩ S)`, has `c ≤ 1`. For a locally finite measure, closed balls of
small positive radius around a point have positive finite measure, so proportions of sets in
shrinking balls are well behaved. Since a property holding almost everywhere holds on a dense
set, an almost everywhere inequality between continuous functions holds everywhere. On a linear
order without extremal elements, the same density shows that such a property holds frequently at
`±∞`.

An almost-everywhere inclusion of an open set in another set implies inclusion in its closure.
In particular, two almost-everywhere equal open sets have the same closure. Taking interiors
then shows that regular open sets are determined by their almost-everywhere classes. Likewise a
continuous function on the closure of an open set is determined by its values almost everywhere on
the set, and more generally so is one on the closure of any set that every open set meeting it
meets in positive measure; two functions continuous on `closure U ∩ V`, for open `U` and `V`,
which agree almost everywhere on `U ∩ V` agree on `closure U ∩ V`.

Every nonempty separable space carries a probability measure that is positive on nonempty open
sets, whatever its σ-algebra: put positive masses on a dense sequence.

On a discrete space, such a measure charges every point, so the only null set is empty and
almost everywhere means everywhere. If such a measure gives every point measure zero, on the other
hand, it charges every punctured neighbourhood of a point, so a function tending to `∞` at a point
agrees almost everywhere near it with no function continuous there. The same holds within an open
set whose closure contains the point, for any measure positive on nonempty open sets.

## Main results

* `MeasureTheory.Measure.exists_isProbabilityMeasure_isOpenPosMeasure`: a nonempty separable space
  carries a probability measure positive on nonempty open sets.
* `MeasureTheory.Measure.isOpenPosMeasure_of_measure_singleton_ne_zero`: a measure charging every
  point is positive on nonempty open sets.
* `IsOpen.subset_closure_of_ae_le`: an open set lies in the closure of any set containing it a.e.
* `IsOpen.closure_eq_of_ae_eq`: a.e. equal open sets have equal closures.
* `IsOpen.inter_nonempty_of_measure_sdiff_eq_zero`: a nonempty open set meets every set containing
  almost all of its points.
* `TauCeti.Icc_subset_closure_of_ae_restrict_Ioo`: a set containing almost every point of `(a, b)`
  is dense in `[a, b]`.
* `IsOpen.neBot_nhdsWithin_inf_ae`: the essential limit filter `𝓝[s] x ⊓ ae μ` at a point of the
  closure of an open set `s` is nontrivial.
* `IsOpen.frequently_ae_restrict_of_eventually_nhdsWithin`: a property of the points of an open set
  `s` near a point of its closure holds on a non-null part of `s`.
* `MeasureTheory.ext_closure_of_forall_measure_inter_ne_zero`: a continuous function on the
  closure of a set `s` is determined by its values at almost every point of `s`, when every open
  set meeting `s` meets it in a set of positive measure.
* `IsOpen.ext_closure_of_ae_eq`: a continuous function on the closure of an open set is determined
  by its values at almost every point of the set.
* `MeasureTheory.NullMeasurableSet.ext_closure_of_ae_eq`: a continuous function on the closure of
  a null-measurable set `s` is determined by its values at almost every point of `s`, when every
  neighbourhood of a point of `s` charges `μ.restrict s`.
* `IsOpen.eqOn_closure_inter_of_ae_eq`: two functions continuous on `closure U ∩ V` that agree
  almost everywhere on `U ∩ V` agree on `closure U ∩ V`.
* `IsOpen.eqOn_diag_of_forall_ae_eq`: local continuous representatives of one function on balls
  around the points of `closure U` glue along the diagonal.
* `TauCeti.eq_of_ae_eq_of_interior_closure_eq`: a.e. equal regular open sets are equal.
* `Metric.measureReal_ball_pos`: a ball of positive radius has positive real measure.
* `Metric.measureReal_closedBall_pos`: a closed ball of positive radius has positive real
  measure.
* `Metric.eventually_measure_closedBall_ne_zero_ne_top`: closed balls of small positive radius
  have positive finite measure.
* `MeasureTheory.Measure.restrict_closedBall_ne_zero_of_mul_le`: a closed ball of positive radius
  in which a set has positive density charges the restriction of the measure to that set.
* `MeasureTheory.Measure.pos_of_lt_mul_measure_ball`: a quantity below `ε μ(ball x R)` forces
  `R > 0`, since the ball is empty otherwise.
* `MeasureTheory.Measure.le_one_of_mul_measure_ball_le`: in a proper space, a lower density
  bound `c μ(ball x R) ≤ μ(ball x R ∩ S)` at a positive radius forces `c ≤ 1`.
* `Continuous.ae_le_iff_le`: continuous functions satisfy `f ≤ᵐ[μ] g` if and only if `f ≤ g`.
* `ContinuousOn.le_of_ae_restrict_Ioo`: an almost everywhere upper bound on `(a, b)` for a function
  continuous on `[a, b]` holds on `[a, b]`.
* `ContinuousOn.mapsTo_of_ae_mem`: a function continuous on an open set `U` with values almost
  everywhere on `U` in a closed set has all its values on `U` there. So the continuous
  representative of a function keeps constraints such as having values in a compact group.
* `ContinuousOn.le_of_ae_le`: an almost everywhere inequality on an open set `U` between functions
  continuous on `U` holds at every point of `U`.
* `MeasureTheory.ae_eq_top_of_discreteTopology`: on a discrete space, for a measure positive on
  open sets, almost everywhere means everywhere.
* `MeasureTheory.frequently_atTop_of_ae`, `MeasureTheory.frequently_atBot_of_ae`: on a linear
  order without a maximum (minimum), a property of almost every point holds frequently at `+∞`
  (`-∞`).
* `TauCeti.not_continuousAt_of_tendsto_of_ae_eq`,
  `TauCeti.not_continuousWithinAt_of_tendsto_of_ae_eq`: a function tending at a point to a filter
  disjoint from the neighbourhoods of a value, such as `atTop`, has no almost everywhere
  representative continuous there.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- A nonempty separable space, with any σ-algebra, carries a probability measure that is positive
on nonempty open sets. -/
theorem MeasureTheory.Measure.exists_isProbabilityMeasure_isOpenPosMeasure (X : Type*)
    [TopologicalSpace X] [TopologicalSpace.SeparableSpace X] [Nonempty X] [MeasurableSpace X] :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ.IsOpenPosMeasure := by
  -- Put mass `2⁻¹ ^ (n + 1)` on the `n`-th point of a dense sequence.
  let m (n : ℕ) : Measure X := (2⁻¹ : ℝ≥0∞) ^ (n + 1) • dirac (TopologicalSpace.denseSeq X n)
  refine ⟨sum m, ⟨?_⟩, ⟨fun U hU hne h ↦ ?_⟩⟩
  · simp [m, ENNReal.tsum_geometric_add_one, ENNReal.inv_mul_cancel]
  · obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq X).exists_mem_open hU hne
    have hmn : m n U = 0 := nonpos_iff_eq_zero.1 ((le_sum m n U).trans h.le)
    simp [m, dirac_apply_of_mem hn] at hmn

namespace IsOpen

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
  [μ.IsOpenPosMeasure] {s t : Set X}

/-- An open set contained almost everywhere in another set is contained in its closure.
No measurability assumption on either set is needed. -/
theorem subset_closure_of_ae_le (hs : IsOpen s) (hst : s ≤ᵐ[μ] t) : s ⊆ closure t :=
  ((Measure.dense_of_ae hst).open_subset_closure_inter hs).trans <|
    closure_mono fun _ hx => hx.2 hx.1

/-- **A nonempty open set meets every set containing almost all of its points**, for a measure
positive on nonempty open sets: if `O \ Ω` is null, then `O ∩ Ω` is nonempty. For instance, a
nonempty open subset of `U` meets every subset of `U` of full measure in `U`, such as the
complement of finitely many points in the plane. -/
theorem inter_nonempty_of_measure_sdiff_eq_zero {O Ω : Set X} (hO : IsOpen O) (hOne : O.Nonempty)
    (hOΩ : μ (O \ Ω) = 0) : (O ∩ Ω).Nonempty := by
  rw [← not_disjoint_iff_nonempty_inter]
  exact fun hd ↦ hOne.ne_empty (hO.eq_empty_of_measure_zero (by rwa [hd.sdiff_eq_left] at hOΩ))

/-- **Essential limits within an open set are nontrivial.** If `x` lies in the closure of an open
set `s` and `μ` is positive on nonempty open sets, then the filter `𝓝[s] x ⊓ ae μ` of points of `s`
near `x` outside a null set is nontrivial. For `s = Ioi a` on `ℝ` this is the filter of essential
right limits. -/
theorem neBot_nhdsWithin_inf_ae (hs : IsOpen s) {x : X} (hx : x ∈ closure s) :
    (𝓝[s] x ⊓ ae μ).NeBot := by
  refine inf_neBot_iff.2 fun o ho o' ho' ↦ ?_
  obtain ⟨v, hv, hxv, hvo⟩ := mem_nhdsWithin.1 ho
  by_contra hempty
  have hsub : v ∩ s ⊆ o'ᶜ := fun y hy hy' ↦ hempty ⟨y, hvo hy, hy'⟩
  -- Every neighbourhood of `x` meets `s` in a nonempty open set, which is not null.
  exact ((hv.inter hs).measure_pos μ (mem_closure_iff.1 hx v hv hxv)).ne'
    (measure_mono_null hsub (mem_ae_iff.1 ho'))

/-- If `x` lies in the closure of an open set `s`, a property of the points of `s` near `x` holds
on a non-null part of `s`, for a measure positive on nonempty open sets. -/
theorem frequently_ae_restrict_of_eventually_nhdsWithin (hs : IsOpen s) {x : X}
    (hx : x ∈ closure s) {p : X → Prop} (h : ∀ᶠ y in 𝓝[s] x, p y) :
    ∃ᵐ y ∂μ.restrict s, p y := by
  have := hs.neBot_nhdsWithin_inf_ae (μ := μ) hx
  have h' : ∀ᶠ y in 𝓝[s] x ⊓ ae μ, p y := h.filter_mono inf_le_left
  refine h'.frequently.filter_mono ((le_inf inf_le_right ?_).trans le_ae_restrict)
  exact inf_le_left.trans (le_principal_iff.2 self_mem_nhdsWithin)

/-- Almost-everywhere equal open sets have the same closure for a measure positive on nonempty
open sets. The open sets themselves need not be equal. -/
theorem closure_eq_of_ae_eq (hs : IsOpen s) (ht : IsOpen t) (hst : s =ᵐ[μ] t) :
    closure s = closure t :=
  Subset.antisymm
    (closure_minimal (hs.subset_closure_of_ae_le (hst.mono fun _ h ↦ h.1)) isClosed_closure)
    (closure_minimal (ht.subset_closure_of_ae_le (hst.mono fun _ h ↦ h.2)) isClosed_closure)

omit [μ.IsOpenPosMeasure] in
/-- A continuous function on the closure of a set `s` is determined by its values at almost every
point of `s`, when every open set meeting `s` meets it in a set of positive measure. No
measurability of `s` is needed. `IsOpen.ext_closure_of_ae_eq` and
`MeasureTheory.NullMeasurableSet.ext_closure_of_ae_eq` are the special cases of an open set and of
a null-measurable set. -/
theorem _root_.MeasureTheory.ext_closure_of_forall_measure_inter_ne_zero {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] {s : Set X}
    (hpos : ∀ x ∈ s, ∀ V, IsOpen V → x ∈ V → μ (V ∩ s) ≠ 0) {f g : closure s → Y}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ᵐ x ∂μ, ∀ hx : x ∈ s, f ⟨x, subset_closure hx⟩ = g ⟨x, subset_closure hx⟩) :
    f = g := by
  by_contra hne
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hne
  -- `V` is an open set of `X` whose trace on `closure s` is the set where `f ≠ g`.
  obtain ⟨V, hV, hVS⟩ := isOpen_induced_iff.1 (isOpen_ne_fun hf hg)
  have hyV : (y : X) ∈ V := mem_preimage.1 ((Set.ext_iff.1 hVS y).2 hy)
  obtain ⟨x, hxV, hxs⟩ := mem_closure_iff.1 y.property V hV hyV
  refine hpos x hxs V hV hxV (measure_mono_null (fun z hz ↦ ?_) (ae_iff.1 h))
  simp only [mem_ofPred_eq, not_forall]
  exact ⟨hz.2, (Set.ext_iff.1 hVS _).1 (mem_preimage.2 hz.1)⟩

/-- A continuous function on the closure of an open set `U` is determined by its values at almost
every point of `U`, for a measure which charges every nonempty open set. -/
theorem ext_closure_of_ae_eq {Y : Type*} [TopologicalSpace Y] [T2Space Y] {U : Set X}
    (hU : IsOpen U) {f g : closure U → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ᵐ x ∂μ, ∀ hx : x ∈ U, f ⟨x, subset_closure hx⟩ = g ⟨x, subset_closure hx⟩) :
    f = g :=
  ext_closure_of_forall_measure_inter_ne_zero
    (fun x hx _ hV hxV ↦ ((hV.inter hU).measure_pos μ ⟨x, hxV, hx⟩).ne') hf hg h

omit [μ.IsOpenPosMeasure] in
/-- A continuous function on the closure of a null-measurable set `s` is determined by its values
at almost every point of `s`, when every neighbourhood of a point of `s` charges `μ.restrict s`.
This holds for instance for a set with the measure density property for a measure charging every
ball, such as an additive Haar measure, and for an open set when `μ` charges every nonempty open
set (`IsOpen.ext_closure_of_ae_eq`). -/
theorem _root_.MeasureTheory.NullMeasurableSet.ext_closure_of_ae_eq {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] {s : Set X} (hs : NullMeasurableSet s μ)
    (hpos : ∀ x ∈ s, ∀ U ∈ 𝓝 x, μ.restrict s U ≠ 0) {f g : closure s → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ᵐ x ∂μ.restrict s, ∀ hx : x ∈ closure s, f ⟨x, hx⟩ = g ⟨x, hx⟩) :
    f = g :=
  ext_closure_of_forall_measure_inter_ne_zero
    (fun x hx V hV hxV ↦ Measure.restrict_apply₀' (t := V) hs ▸ hpos x hx V (hV.mem_nhds hxV))
    hf hg (((ae_restrict_iff'₀ hs).1 h).mono fun _ hx hxs ↦ hx hxs (subset_closure hxs))

/-- Two functions continuous on `closure U ∩ V`, for open sets `U` and `V`, that agree almost
everywhere on `U ∩ V` agree on `closure U ∩ V`, for a measure which charges every nonempty open
set. -/
theorem eqOn_closure_inter_of_ae_eq {Y : Type*} [TopologicalSpace Y] [T2Space Y] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) {f g : X → Y} (hf : ContinuousOn f (closure U ∩ V))
    (hg : ContinuousOn g (closure U ∩ V)) (h : f =ᵐ[μ.restrict (U ∩ V)] g) :
    EqOn f g (closure U ∩ V) := by
  have hUV : U ∩ V ⊆ closure U ∩ V := inter_subset_inter_left _ subset_closure
  refine (Measure.eqOn_open_of_ae_eq h (hU.inter hV) (hf.mono hUV) (hg.mono hUV)).of_subset_closure
    hf hg hUV fun x hx => ?_
  rw [inter_comm]
  exact hV.inter_closure ⟨hx.2, hx.1⟩

end IsOpen

/-- **Gluing local continuous representatives.** Let `U` be an open set in a metric space and, for
each `x ∈ closure U`, let `g x` be continuous on `closure U ∩ B(x, ρ x)` and agree with a fixed
function `w` almost everywhere on `U ∩ B(x, ρ x)`. Then the diagonal `y ↦ g y y` agrees with
`g x` on `closure U ∩ B(x, ρ x)`: two such representatives agree almost everywhere on `U` where
their balls meet, so by continuity they agree on `closure U` there. -/
theorem IsOpen.eqOn_diag_of_forall_ae_eq {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] [TopologicalSpace Y] [T2Space Y] {U : Set X}
    (hU : IsOpen U) {ρ : X → ℝ} (hρ : ∀ x ∈ closure U, 0 < ρ x) {w : X → Y} {g : X → X → Y}
    (hae : ∀ x ∈ closure U, w =ᵐ[μ.restrict (U ∩ Metric.ball x (ρ x))] g x)
    (hc : ∀ x ∈ closure U, ContinuousOn (g x) (closure U ∩ Metric.ball x (ρ x))) :
    ∀ x ∈ closure U, EqOn (fun y => g y y) (g x) (closure U ∩ Metric.ball x (ρ x)) := by
  intro x hx y hy
  -- Both representatives live on `closure U ∩ V`, where `V` is the intersection of the balls.
  have hsub : ∀ z ∈ closure U, ∀ {V : Set X}, V ⊆ Metric.ball z (ρ z) →
      ContinuousOn (g z) (closure U ∩ V) ∧ w =ᵐ[μ.restrict (U ∩ V)] g z := fun z hz V hV =>
    ⟨(hc z hz).mono (inter_subset_inter_right _ hV),
      ae_restrict_of_ae_restrict_of_subset (inter_subset_inter_right _ hV) (hae z hz)⟩
  obtain ⟨hcy, hay⟩ := hsub y hy.1 (V := Metric.ball x (ρ x) ∩ Metric.ball y (ρ y))
    inter_subset_right
  obtain ⟨hcx, hax⟩ := hsub x hx (V := Metric.ball x (ρ x) ∩ Metric.ball y (ρ y))
    inter_subset_left
  exact hU.eqOn_closure_inter_of_ae_eq (Metric.isOpen_ball.inter Metric.isOpen_ball) hcy hcx
    (hay.symm.trans hax) ⟨hy.1, hy.2, Metric.mem_ball_self (hρ y hy.1)⟩

namespace TauCeti

/-- A set containing almost every point of a nonempty open interval `(a, b)` is dense in `[a, b]`,
for a measure positive on nonempty open sets. -/
theorem Icc_subset_closure_of_ae_restrict_Ioo {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderTopology α] [DenselyOrdered α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} [μ.IsOpenPosMeasure] {a b : α} {S : Set α} (hab : a < b)
    (hS : ∀ᵐ t ∂μ.restrict (Ioo a b), t ∈ S) : Icc a b ⊆ closure S := by
  rw [← closure_Ioo hab.ne]
  exact closure_minimal (isOpen_Ioo.subset_closure_of_ae_le
    ((ae_restrict_iff' isOpen_Ioo.measurableSet).1 hS)) isClosed_closure

/-- An almost everywhere upper bound on a nonempty open interval `(a, b)` for a function continuous
on `[a, b]` holds on all of `[a, b]`, for a measure positive on nonempty open sets. -/
theorem _root_.ContinuousOn.le_of_ae_restrict_Ioo {α Y : Type*} [TopologicalSpace α]
    [LinearOrder α] [OrderTopology α] [DenselyOrdered α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} [μ.IsOpenPosMeasure] [TopologicalSpace Y] [Preorder Y]
    [ClosedIicTopology Y] {a b : α} {F : α → Y} {c : Y} (hab : a < b)
    (hF : ContinuousOn F (Icc a b)) (h : ∀ᵐ t ∂μ.restrict (Ioo a b), F t ≤ c) :
    ∀ t ∈ Icc a b, F t ≤ c := by
  have hS : ∀ᵐ t ∂μ.restrict (Ioo a b), t ∈ Icc a b ∩ F ⁻¹' Iic c := by
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet, h] with t ht htc
    exact ⟨Ioo_subset_Icc_self ht, htc⟩
  exact fun t ht ↦ (closure_minimal subset_rfl
    (hF.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    (Icc_subset_closure_of_ae_restrict_Ioo hab hS ht)).2

/-- Regular open sets are determined by their almost-everywhere classes for a measure positive
on nonempty open sets. Regular openness is expressed by `interior (closure s) = s`; ordinary
openness alone does not suffice. -/
theorem eq_of_ae_eq_of_interior_closure_eq {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] {s t : Set X}
    (hs : interior (closure s) = s) (ht : interior (closure t) = t) (hst : s =ᵐ[μ] t) :
    s = t := by
  have hsopen : IsOpen s := hs ▸ isOpen_interior
  rw [← hs, ← ht, hsopen.closure_eq_of_ae_eq (ht ▸ isOpen_interior) hst]

/-- In a proper space, a measure that is positive on nonempty open sets and finite on compact sets
gives every ball of positive radius positive real measure. -/
theorem _root_.Metric.measureReal_ball_pos {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [MeasurableSpace X] (μ : Measure X) [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    (x : X) {r : ℝ} (hr : 0 < r) : 0 < μ.real (Metric.ball x r) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos μ x hr).ne' measure_ball_lt_top.ne

/-- In a proper space, a measure that is positive on nonempty open sets and finite on compact sets
gives every closed ball of positive radius positive real measure. -/
theorem _root_.Metric.measureReal_closedBall_pos {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [MeasurableSpace X] (μ : Measure X) [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    (x : X) {r : ℝ} (hr : 0 < r) : 0 < μ.real (Metric.closedBall x r) :=
  ENNReal.toReal_pos (Metric.measure_closedBall_pos μ x hr).ne' measure_closedBall_lt_top.ne

/-- For a locally finite measure that is positive on nonempty open sets, closed balls of small
positive radius around a point have positive finite measure. -/
theorem _root_.Metric.eventually_measure_closedBall_ne_zero_ne_top {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] (μ : Measure X) [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (x : X) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (Metric.closedBall x r) ≠ 0 ∧ μ (Metric.closedBall x r) ≠ ∞ := by
  obtain ⟨U, hU, hUμ⟩ := μ.finiteAt_nhds x
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  exact ⟨(Metric.measure_closedBall_pos μ x hr.1).ne',
    ((measure_mono ((Metric.closedBall_subset_ball hr.2).trans hεU)).trans_lt hUμ).ne⟩

/-- A closed ball in which a set `s` has density at least `c > 0`, in the sense that
`c μ(closedBall y ε) ≤ μ(closedBall y ε ∩ s)`, charges `μ.restrict s`. -/
theorem _root_.MeasureTheory.Measure.restrict_closedBall_ne_zero_of_mul_le
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] {s : Set X} {c : NNReal} {y : X} {ε : ℝ} (hc : 0 < c)
    (hε : 0 < ε) (hd : (c : ENNReal) * μ (Metric.closedBall y ε) ≤ μ (Metric.closedBall y ε ∩ s)) :
    μ.restrict s (Metric.closedBall y ε) ≠ 0 := by
  rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet]
  exact ((ENNReal.mul_pos (by exact_mod_cast hc.ne')
    (Metric.measure_closedBall_pos μ y hε).ne').trans_le hd).ne'

/-- A quantity below `ε μ(ball x R)` forces `R > 0`, since the ball is empty otherwise. -/
theorem _root_.MeasureTheory.Measure.pos_of_lt_mul_measure_ball {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) {a ε : ℝ≥0∞} {x : X} {R : ℝ}
    (h : a < ε * μ (Metric.ball x R)) : 0 < R := by
  by_contra! hR
  simp [Metric.ball_eq_empty.2 hR] at h

/-- A density constant is at most `1`: if `c μ(ball x R) ≤ μ(ball x R ∩ S)` at a positive radius,
for a measure positive on nonempty open sets and finite on compact sets of a proper space, then
`c ≤ 1`, since the ball has positive finite measure. -/
theorem _root_.MeasureTheory.Measure.le_one_of_mul_measure_ball_le {X : Type*}
    [PseudoMetricSpace X] [ProperSpace X] [MeasurableSpace X] (μ : Measure X) [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {S : Set X} {x : X} {R : ℝ} {c : ℝ≥0∞} (hR : 0 < R)
    (h : c * μ (Metric.ball x R) ≤ μ (Metric.ball x R ∩ S)) : c ≤ 1 := by
  have h0 := (Metric.measure_ball_pos μ x hR).ne'
  have ht := (measure_ball_lt_top (μ := μ) (x := x) (r := R)).ne
  simpa [ENNReal.div_self h0 ht] using (ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl ht)).2
    (h.trans (measure_mono Set.inter_subset_left))

/-- **Closed constraints hold everywhere for continuous functions.** Let `g` be continuous on the
open set `U`. Under a measure positive on nonempty open sets, if `g x` lies in the closed set `K`
for almost every `x ∈ U`, then it does for every `x ∈ U`. -/
theorem _root_.ContinuousOn.mapsTo_of_ae_mem {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] [TopologicalSpace Y] {g : X → Y} {U : Set X} {K : Set Y}
    (hU : IsOpen U) (hg : ContinuousOn g U) (hK : IsClosed K)
    (h : ∀ᵐ x ∂μ.restrict U, g x ∈ K) : MapsTo g U K := by
  -- The points of `U` with values outside `K` form an open null set, hence an empty one.
  have hnull : μ (U ∩ g ⁻¹' Kᶜ) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 (ae_imp_of_ae_restrict h))
    exact fun y hy hyK ↦ hy.2 (hyK hy.1)
  intro x hx
  by_contra hxK
  exact ((hg.isOpen_inter_preimage hU hK.isOpen_compl).eq_empty_of_measure_zero hnull).subset
    ⟨hx, hxK⟩

/-- Under a measure positive on nonempty open sets, an almost everywhere inequality on an open set
`U` between functions continuous on `U` into an order-closed space holds at every point of `U`. -/
theorem _root_.ContinuousOn.le_of_ae_le {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] [TopologicalSpace Y] [Preorder Y]
    [OrderClosedTopology Y] {f g : X → Y} {U : Set X} (hU : IsOpen U) (hf : ContinuousOn f U)
    (hg : ContinuousOn g U) (h : f ≤ᵐ[μ.restrict U] g) : ∀ x ∈ U, f x ≤ g x :=
  ContinuousOn.mapsTo_of_ae_mem hU (hf.prodMk hg) OrderClosedTopology.isClosed_le' h

/-- An almost-everywhere pairwise comparison for a representative of a continuous real-valued
function on an open set holds at every pair of points of that set, for a measure positive on
nonempty open sets. -/
theorem _root_.ContinuousOn.forall_le_mul_of_ae_ae {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure] {B : Set X}
    {f g : X → ℝ} {C : ℝ} (hg : ContinuousOn g B) (hB : IsOpen B)
    (hval : f =ᵐ[μ.restrict B] g)
    (hae : ∀ᵐ x ∂μ.restrict B, ∀ᵐ y ∂μ.restrict B, f y ≤ C * f x) :
    ∀ y ∈ B, ∀ x ∈ B, g y ≤ C * g x := by
  have hall : ∀ᵐ x ∂μ.restrict B, ∀ y ∈ B, g y ≤ C * g x := by
    filter_upwards [hae, hval] with x hx hx'
    refine ContinuousOn.le_of_ae_le (μ := μ) hB hg continuousOn_const ?_
    filter_upwards [hx, hval] with y hy hy'
    simpa only [hy', hx'] using hy
  intro y hy
  exact ContinuousOn.le_of_ae_le (μ := μ) hB continuousOn_const (continuousOn_const.mul hg)
    (hall.mono fun _ hx ↦ hx y hy)

/-- Under a measure positive on nonempty open sets, an almost everywhere inequality between
continuous functions into an order-closed space holds everywhere. -/
theorem _root_.Continuous.ae_le_iff_le {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] [TopologicalSpace Y] [Preorder Y]
    [OrderClosedTopology Y] {f g : X → Y} (hf : Continuous f) (hg : Continuous g) :
    f ≤ᵐ[μ] g ↔ f ≤ g :=
  ⟨fun h x => ContinuousOn.le_of_ae_le isOpen_univ hf.continuousOn hg.continuousOn
    (by rwa [Measure.restrict_univ]) x trivial, Eventually.of_forall⟩

/-- A measure charging every point is positive on nonempty open sets. The points need not be
measurable. -/
theorem _root_.MeasureTheory.Measure.isOpenPosMeasure_of_measure_singleton_ne_zero {α : Type*}
    [TopologicalSpace α] [MeasurableSpace α] {μ : Measure α} (h : ∀ x, μ {x} ≠ 0) :
    μ.IsOpenPosMeasure :=
  ⟨fun _ _ ⟨x, hx⟩ hU ↦ h x (measure_mono_null (singleton_subset_iff.2 hx) hU)⟩

/-- On a discrete space, a measure positive on nonempty open sets charges every point, so
almost everywhere means everywhere. -/
theorem _root_.MeasureTheory.ae_eq_top_of_discreteTopology {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] [MeasurableSpace α] (μ : Measure α) [μ.IsOpenPosMeasure] :
    ae μ = ⊤ :=
  ae_eq_top.2 fun x => (isOpen_discrete {x}).measure_ne_zero μ (Set.singleton_nonempty x)

/-- On a linear order without a maximum, a property of almost every point, for a measure positive
on nonempty open sets, holds frequently at `+∞`: every ray `(a, ∞)` is a nonempty open set. -/
theorem _root_.MeasureTheory.frequently_atTop_of_ae {α : Type*} [TopologicalSpace α]
    [LinearOrder α] [Nonempty α] [ClosedIicTopology α] [NoMaxOrder α] [MeasurableSpace α]
    {μ : Measure α} [μ.IsOpenPosMeasure] {p : α → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∃ᶠ x in atTop, p x :=
  frequently_atTop.2 fun a ↦ ((Measure.dense_of_ae h).exists_ge a).imp fun _ hx ↦ ⟨hx.2, hx.1⟩

/-- On a linear order without a minimum, a property of almost every point, for a measure positive
on nonempty open sets, holds frequently at `-∞`: every ray `(-∞, a)` is a nonempty open set. -/
theorem _root_.MeasureTheory.frequently_atBot_of_ae {α : Type*} [TopologicalSpace α]
    [LinearOrder α] [Nonempty α] [ClosedIciTopology α] [NoMinOrder α] [MeasurableSpace α]
    {μ : Measure α} [μ.IsOpenPosMeasure] {p : α → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∃ᶠ x in atBot, p x :=
  frequently_atBot.2 fun a ↦ ((Measure.dense_of_ae h).exists_le a).imp fun _ hx ↦ ⟨hx.2, hx.1⟩

/-- **No continuous representative across a jump to a disjoint filter.** Let `u` be an open set
with `x` in its closure and `u ⊆ t`. If `f` tends along `𝓝[u] x` to a filter `l` disjoint from the
neighbourhoods of `g x`, and `g = f` almost everywhere on `u` for a measure positive on nonempty
open sets, then `g` is not continuous at `x` within `t`: near `x` the open set `u` has positive
measure on which `g` stays near `g x` while `f` lies in `l`. -/
theorem not_continuousWithinAt_of_tendsto_of_ae_eq {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure] [TopologicalSpace Y] {f g : X → Y}
    {x : X} {u t : Set X} {l : Filter Y} (hu : IsOpen u) (hx : x ∈ closure u) (hut : u ⊆ t)
    (hf : Tendsto f (𝓝[u] x) l) (hl : Disjoint (𝓝 (g x)) l) (hg : g =ᵐ[μ.restrict u] f) :
    ¬ ContinuousWithinAt g t x := by
  intro hc
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.disjoint_iff.1 hl
  have hgA : ∀ᶠ y in 𝓝[u] x, g y ∈ A := nhdsWithin_mono x hut (hc hA)
  obtain ⟨o, ho, hxo, hos⟩ := mem_nhdsWithin.1 (hgA.and (hf hB))
  -- The open set `o ∩ u` is nonempty, so it has positive measure, but `g ≠ f` on it.
  have hpos : 0 < μ (o ∩ u) := (ho.inter hu).measure_pos μ (mem_closure_iff.1 hx o ho hxo)
  have hsub : o ∩ u ⊆ {y | ¬ g y = f y} ∩ u := fun y hy => by
    obtain ⟨h1, h2⟩ := hos hy
    exact ⟨fun h => Set.disjoint_left.1 hAB h1 (h ▸ h2), hy.2⟩
  exact hpos.ne' (le_antisymm ((measure_mono hsub).trans
    ((Measure.le_restrict_apply _ _).trans (ae_iff.1 hg).le)) zero_le)

/-- **No continuous representative at a jump to a disjoint filter.** If `f` tends along the
punctured neighbourhoods of `x` to a filter `l` disjoint from the neighbourhoods of `g x`, and
`g = f` almost everywhere on a neighbourhood `s` of `x`, for a measure positive on nonempty open
sets that gives every point measure zero, then `g` is not continuous at `x`. For instance `l` is
`atTop` when `f` tends to `∞` at `x`. -/
theorem not_continuousAt_of_tendsto_of_ae_eq {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure] [NullSingletonClass μ]
    [TopologicalSpace Y] {f g : X → Y} {x : X} {s : Set X} {l : Filter Y}
    (hf : Tendsto f (𝓝[≠] x) l) (hl : Disjoint (𝓝 (g x)) l) (hs : s ∈ 𝓝 x)
    (hg : g =ᵐ[μ.restrict s] f) : ¬ ContinuousAt g x := by
  intro hc
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.disjoint_iff.1 hl
  have hgA : ∀ᶠ y in 𝓝[≠] x, g y ∈ A := nhdsWithin_le_nhds (hc hA)
  obtain ⟨o, ho, hxo, hos⟩ := mem_nhdsWithin.1 ((hgA.and (hf hB)).and (nhdsWithin_le_nhds hs))
  -- The punctured neighbourhood `o \ {x}` has positive measure and lies in `{g ≠ f} ∩ s`.
  have hpos : 0 < μ (o \ {x}) := by
    rw [measure_sdiff_null (measure_singleton _)]
    exact ho.measure_pos μ ⟨x, hxo⟩
  have hsub : o \ {x} ⊆ {y | ¬ g y = f y} ∩ s := fun y hy => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hos ⟨hy.1, hy.2⟩
    exact ⟨fun h => Set.disjoint_left.1 hAB h1 (h ▸ h2), h3⟩
  exact hpos.ne' (le_antisymm ((measure_mono hsub).trans
    ((Measure.le_restrict_apply _ _).trans (ae_iff.1 hg).le)) zero_le)

end TauCeti

end
