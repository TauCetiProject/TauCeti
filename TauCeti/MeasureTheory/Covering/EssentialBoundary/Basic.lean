/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Covering.Besicovitch
public import TauCeti.MeasureTheory.Measure.OpenPos
public import TauCeti.MeasureTheory.OuterMeasure.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.InterBall
import TauCeti.Topology.Order.IntermediateValue
import Mathlib.Analysis.Convex.Measure
import TauCeti.Analysis.Normed.Module.Convex

/-!
# Densities, essential interior and essential boundary

Let `μ` be a measure on a metric space. A set `s` has **density** `d` at `x`
(`TauCeti.HasDensityAt μ s x d`) when the proportion `μ (s ∩ closedBall x r) / μ (closedBall x r)`
of `s` in closed balls around `x` tends to `d` as `r → 0⁺`. The points of density one form the
**essential interior** `TauCeti.essentialInterior μ s`, those of density zero the
**essential exterior** `TauCeti.essentialExterior μ s`, and the points of neither kind the
**essential boundary** `TauCeti.essentialBoundary μ s`. For Lebesgue measure these are the sets
`E⁽¹⁾`, `E⁽⁰⁾` and `∂ᵉE` of the theory of sets of finite perimeter.

All three sets depend only on the `μ`-a.e. class of `s`, unlike the topological interior and
frontier. They are nevertheless comparable to them: for a locally finite measure that charges
every open set, `interior s ⊆ essentialInterior μ s ⊆ closure s`, while
`essentialBoundary μ s ⊆ frontier s` holds for any measure. For a locally finite measure that
charges every open set and a null-measurable set `s`, complements exchange the essential interior
and exterior; for any measure, a null-measurable set and its complement have the same essential
boundary. The essential boundary of a union of any two sets lies in the union of their
essential boundaries; the same holds for an intersection of two sets one of which is
null-measurable, for any measure.

For a locally finite measure on a second-countable metric space with its Borel σ-algebra and the
Besicovitch covering property, such as a finite-dimensional real normed space, Lebesgue's density
theorem shows that the essential interior of a null-measurable set `s` agrees with `s` almost
everywhere and the essential boundary is null. The essential interior is
thus a canonical representative of the a.e. class of `s`. Since densities, taken with outer
measure, do not distinguish an arbitrary set from its measurable hull, the essential interior,
exterior and boundary of every set are null-measurable, and a set is null-measurable exactly
when almost every one of its points is a point of density zero of its complement.

For an additive Haar measure on a finite-dimensional real normed space of dimension `n`, a set
filling a proportion `r ^ n ≤ c μ(s ∩ ball x r)` of every small ball around `x` does not have
density zero at `x`; in particular, neither does a set containing a ball of radius `r / 2` inside
every small ball `ball x r`. Conversely, at a point of the essential boundary, both `s` and its
complement fill a fixed positive proportion of arbitrarily small closed balls: the proportion of
`s` depends continuously on the radius, so as it tends neither to `0` nor to `1` it takes
intermediate values at arbitrarily small radii.

For a convex set `s` with nonempty interior, every frontier point is a point of the essential
boundary, so the essential boundary is exactly the topological frontier. Near a frontier point
`x`, a ball in the interior of `s` shrinks homothetically towards `x`, so `s` fills a fixed
proportion of every small ball around `x`; reflecting that ball through `x` gives a ball of the
same size in the complement, since the midpoint of an interior point and a point of `s` is
interior.

## Main declarations

* `TauCeti.HasDensityAt μ s x d`: the set `s` has density `d` at `x` with respect to `μ`.
* `TauCeti.HasDensityAt.eventually_measure_inter_le`: if `s` has density `d < c` at `x`, then `s`
  takes at most `c` times the measure of every small closed ball around `x`.
* `TauCeti.essentialInterior`, `TauCeti.essentialExterior`, `TauCeti.essentialBoundary`.
* `TauCeti.essentialInterior_congr_ae` and its companions: invariance under null modification.
* `TauCeti.hasDensityAt_congr_of_eventuallyEq` and its companions: densities and the essential
  interior, exterior and boundary at `x` only depend on the set near `x`.
* `TauCeti.HasDensityZeroAt` and `TauCeti.IsDensityPoint`: `s` has density `0` at `x`, and `x`
  is a density point of `s` (`sᶜ` has density `0` at `x`).
* `TauCeti.isDensityPoint_inter_iff`: density points of an intersection.
* `TauCeti.essentialInterior_compl` and `TauCeti.essentialBoundary_compl`: complements.
* `TauCeti.essentialBoundary_union_subset` and `TauCeti.essentialBoundary_inter_subset`.
* `TauCeti.essentialInterior_preimage_add_right` and its companions: for a translation-invariant
  measure, the three sets commute with translations.
* `TauCeti.interior_subset_essentialInterior`, `TauCeti.essentialInterior_subset_closure` and
  `TauCeti.essentialBoundary_subset_frontier`: comparison with the topological notions.
* `TauCeti.subset_essentialInterior_of_measure_sdiff_eq_zero` and
  `TauCeti.subset_essentialExterior_of_measure_inter_eq_zero`: an open set on which `s` is conull
  (null) lies in the essential interior (exterior) of `s`.
* `TauCeti.sum_eq_one_of_hasDensityAt`: for a locally finite measure that charges every open set,
  the densities at a point of the cells of a finite almost disjoint partition add up to `1`.
* `TauCeti.essentialInterior_ae_eq` and `TauCeti.measure_essentialBoundary`: Lebesgue's density
  theorem.
* `TauCeti.nullMeasurableSet_essentialExterior` and
  `TauCeti.nullMeasurableSet_iff_ae_le_essentialExterior_compl`: the essential interior, exterior
  and boundary of an arbitrary set are null-measurable, and a set is null-measurable exactly when
  almost every one of its points is a point of density zero of its complement.
* `TauCeti.not_hasDensityAt_zero_of_eventually_ofReal_pow_le_mul_measure_inter_ball`: a lower
  volume density bound against a Haar measure rules out density zero.
* `TauCeti.not_hasDensityAt_zero_of_eventually_exists_ball_subset`: so does containing a ball of
  a fixed proportion `δ > 0` of the radius inside every small ball around `x`.
* `TauCeti.exists_pos_frequently_ofReal_mul_measure_closedBall_le`: at a point of the essential
  boundary, `s` and its complement both fill a proportion at least `a > 0` of arbitrarily small
  closed balls.
* `Convex.frontier_subset_essentialBoundary` and `Convex.essentialBoundary_eq_frontier`: for a
  convex set with nonempty interior, the essential boundary is the frontier.

## References

* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, §5.4 and §16.1.
* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, §1.7 and
  §5.8.
* B. Braams, `lean-CKMA` (<https://github.com/bjbraams/lean-CKMA>), file
  `CKMA/Analysis/Real/ApproximateContinuity.lean`: the density points `TauCeti.IsDensityPoint`
  are adapted from there.
-/

public section

open Filter Metric MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace TauCeti

section PseudoMetricSpace

variable {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α] {μ : Measure α} {s t : Set α}
  {x : α} {d d' : ℝ≥0∞}

/-- The set `s` has **density** `d` at `x` with respect to `μ`: the proportion
`μ (s ∩ closedBall x r) / μ (closedBall x r)` of `s` in the closed ball of radius `r` around `x`
tends to `d` as `r → 0⁺`. The quotient is taken in `ℝ≥0∞`, so where the small closed balls around
`x` are null or of infinite measure (for instance at every point outside the support of `μ`) it is
the junk value `0`, and every set, `univ` included, has density `0` at `x`. -/
def HasDensityAt (μ : Measure α) (s : Set α) (x : α) (d : ℝ≥0∞) : Prop :=
  Tendsto (fun r => μ (s ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 d)

theorem hasDensityAt_iff : HasDensityAt μ s x d ↔
    Tendsto (fun r => μ (s ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 d) :=
  Iff.rfl

namespace HasDensityAt

/-- A density is unique. -/
theorem unique (h : HasDensityAt μ s x d) (h' : HasDensityAt μ s x d') : d = d' :=
  tendsto_nhds_unique h h'

/-- A density is at most one. -/
theorem le_one (h : HasDensityAt μ s x d) : d ≤ 1 :=
  le_of_tendsto' h fun r => measure_inter_div_le_one s (closedBall x r)

/-- Densities only depend on the set up to `μ`-null sets. -/
theorem congr_ae (h : HasDensityAt μ s x d) (hst : s =ᵐ[μ] t) : HasDensityAt μ t x d := by
  have hm (r : ℝ) : μ (s ∩ closedBall x r) = μ (t ∩ closedBall x r) :=
    measure_congr (hst.inter Filter.EventuallyEqSet.rfl)
  simpa only [HasDensityAt, hm] using h

/-- **Densities are local.** If `s` and `t` agree near `x`, they have the same densities at
`x`. -/
theorem congr_of_eventuallyEq (h : HasDensityAt μ s x d) (hst : s =ᶠ[𝓝 x] t) :
    HasDensityAt μ t x d := by
  obtain ⟨ε, hε, hεst⟩ := Metric.eventually_nhds_iff.mp hst.mem_iff
  refine hasDensityAt_iff.mpr ((hasDensityAt_iff.mp h).congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have heq : s ∩ closedBall x r = t ∩ closedBall x r := by
    ext y
    exact and_congr_left fun hy ↦ hεst ((mem_closedBall.mp hy).trans_lt (mem_Ioo.mp hr).2)
  rw [heq]

/-- A positive density forces closed balls of small positive radius around the point to have
positive finite measure: otherwise the proportions vanish. -/
theorem eventually_measure_closedBall_ne_zero_ne_top (h : HasDensityAt μ s x d) (hd : d ≠ 0) :
    ∀ᶠ r in 𝓝[>] 0, μ (closedBall x r) ≠ 0 ∧ μ (closedBall x r) ≠ ∞ := by
  filter_upwards [h.eventually_ne hd] with r hr
  refine ⟨fun h0 => hr ?_, fun htop => hr ?_⟩
  · rw [measure_mono_null inter_subset_right h0, ENNReal.zero_div]
  · rw [htop, ENNReal.div_top]

/-- If `s` has density `d < c` at `x`, then in small closed balls around `x` the measure of `s` is
at most `c` times the measure of the ball. -/
theorem eventually_measure_inter_le {c : ℝ≥0∞} (h : HasDensityAt μ s x d) (hdc : d < c) :
    ∀ᶠ r in 𝓝[>] 0, μ (s ∩ closedBall x r) ≤ c * μ (closedBall x r) := by
  filter_upwards [(hasDensityAt_iff.1 h).eventually (gt_mem_nhds hdc)] with r hr
  rcases eq_or_ne (μ (closedBall x r)) 0 with h0 | h0
  · exact (measure_mono_null inter_subset_right h0).trans_le zero_le
  · exact (ENNReal.div_le_iff_le_mul (.inl h0) (.inr (pos_of_gt hdc).ne')).1 hr.le

/-- **Complements.** If a null-measurable set `s` has density `d` at `x`, then `sᶜ` has density
`1 - d` there, provided closed balls of small positive radius around `x` have positive finite
measure. This holds at every point for a locally finite measure that charges every open set
(`Metric.eventually_measure_closedBall_ne_zero_ne_top`). -/
theorem compl (hs : NullMeasurableSet s μ)
    (hx : ∀ᶠ r in 𝓝[>] 0, μ (closedBall x r) ≠ 0 ∧ μ (closedBall x r) ≠ ∞)
    (h : HasDensityAt μ s x d) : HasDensityAt μ sᶜ x (1 - d) :=
  hs.tendsto_measure_compl_inter_div hx h

/-- **Densities of almost disjoint sets add.** If `s` and `t` have densities `a` and `b` at `x`,
are almost disjoint and `t` is null-measurable, then `s ∪ t` has density `a + b` at `x`. -/
theorem union {a b : ℝ≥0∞} (hs : HasDensityAt μ s x a)
    (ht : HasDensityAt μ t x b) (hst : AEDisjoint μ s t) (htm : NullMeasurableSet t μ) :
    HasDensityAt μ (s ∪ t) x (a + b) := by
  have hm (r : ℝ) : μ ((s ∪ t) ∩ closedBall x r) =
      μ (s ∩ closedBall x r) + μ (t ∩ closedBall x r) := by
    have h₁ : (s ∪ t) ∩ closedBall x r ∩ t = t ∩ closedBall x r := by
      ext y
      simp only [mem_inter_iff, mem_union]
      tauto
    have h₂ : ((s ∪ t) ∩ closedBall x r) \ t = (s ∩ closedBall x r) \ t := by
      ext y
      simp only [Set.mem_sdiff, mem_inter_iff, mem_union]
      tauto
    rw [← measure_inter_add_sdiff₀ ((s ∪ t) ∩ closedBall x r) htm, h₁, h₂, add_comm,
      measure_sdiff_null' (measure_mono_null (inter_subset_inter_left t inter_subset_left) hst)]
  simpa only [hasDensityAt_iff, hm, ENNReal.add_div] using
    (hasDensityAt_iff.1 hs).add (hasDensityAt_iff.1 ht)

/-- **Densities of finitely many almost disjoint sets add.** -/
theorem biUnion_finset {ι : Type*} {s : ι → Set α} {d : ι → ℝ≥0∞}
    {S : Finset ι} (hs : ∀ i ∈ S, HasDensityAt μ (s i) x (d i))
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → AEDisjoint μ (s i) (s j))
    (hm : ∀ i ∈ S, NullMeasurableSet (s i) μ) :
    HasDensityAt μ (⋃ i ∈ S, s i) x (∑ i ∈ S, d i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hasDensityAt_iff]
  | insert j S hj ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hj, union_comm, add_comm]
    refine (ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
      (fun i hi k hk => hd i (Finset.mem_insert_of_mem hi) k (Finset.mem_insert_of_mem hk))
      fun i hi => hm i (Finset.mem_insert_of_mem hi)).union
      (hs j (Finset.mem_insert_self j S)) ?_ (hm j (Finset.mem_insert_self j S))
    -- `AEDisjoint` asks for a null intersection, which splits over the finite union.
    rw [AEDisjoint, iUnion₂_inter]
    exact (measure_biUnion_null_iff S.countable_toSet).2 fun i hi =>
      hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_self j S) (ne_of_mem_of_not_mem hi hj)

end HasDensityAt

/-- For a null-measurable set `s`, if closed balls of small positive radius around `x` have
positive finite measure, then `sᶜ` has density zero at `x` exactly when `s` has density one. -/
theorem hasDensityAt_compl_zero_iff (hs : NullMeasurableSet s μ)
    (hx : ∀ᶠ r in 𝓝[>] 0, μ (closedBall x r) ≠ 0 ∧ μ (closedBall x r) ≠ ∞) :
    HasDensityAt μ sᶜ x 0 ↔ HasDensityAt μ s x 1 :=
  hs.tendsto_measure_compl_inter_div_iff hx

/-- For a null-measurable set `s`, if closed balls of small positive radius around `x` have
positive finite measure, then `sᶜ` has density one at `x` exactly when `s` has density zero. -/
theorem hasDensityAt_compl_one_iff (hs : NullMeasurableSet s μ)
    (hx : ∀ᶠ r in 𝓝[>] 0, μ (closedBall x r) ≠ 0 ∧ μ (closedBall x r) ≠ ∞) :
    HasDensityAt μ sᶜ x 1 ↔ HasDensityAt μ s x 0 := by
  simpa only [compl_compl] using (hasDensityAt_compl_zero_iff hs.compl hx).symm

/-- Densities only depend on the set up to `μ`-null sets. -/
theorem hasDensityAt_congr_ae (hst : s =ᵐ[μ] t) : HasDensityAt μ s x d ↔ HasDensityAt μ t x d :=
  ⟨fun h => h.congr_ae hst, fun h => h.congr_ae hst.symm⟩

/-- **Densities are local.** If `s` and `t` agree near `x`, they have the same densities at
`x`. -/
theorem hasDensityAt_congr_of_eventuallyEq (hst : s =ᶠ[𝓝 x] t) :
    HasDensityAt μ s x d ↔ HasDensityAt μ t x d :=
  ⟨fun h => h.congr_of_eventuallyEq hst, fun h => h.congr_of_eventuallyEq hst.symm⟩

/-- Small closed balls around a point either all have positive finite measure, or every set has
density zero at the point: the measures of the closed balls increase with the radius, so either
some small ball is null, or every ball is infinite, or the small balls have positive finite
measure. -/
theorem eventually_measure_closedBall_ne_zero_ne_top_or_forall_hasDensityAt_zero (μ : Measure α)
    (x : α) : (∀ᶠ r in 𝓝[>] 0, μ (closedBall x r) ≠ 0 ∧ μ (closedBall x r) ≠ ∞) ∨
      ∀ s : Set α, HasDensityAt μ s x 0 := by
  by_cases hnull : ∃ r > 0, μ (closedBall x r) = 0
  · obtain ⟨r₀, hr₀, h₀⟩ := hnull
    refine Or.inr fun s => hasDensityAt_iff.2 <| tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
    rw [measure_mono_null inter_subset_right
      (measure_mono_null (closedBall_subset_closedBall hr.2.le) h₀), ENNReal.zero_div]
  by_cases htop : ∀ r > 0, μ (closedBall x r) = ∞
  · refine Or.inr fun s => hasDensityAt_iff.2 <| tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [htop r hr, ENNReal.div_top]
  push Not at hnull htop
  obtain ⟨r₁, hr₁, h₁⟩ := htop
  refine Or.inl ?_
  filter_upwards [Ioo_mem_nhdsGT hr₁] with r hr
  exact ⟨hnull r hr.1, ne_top_of_le_ne_top h₁ (measure_mono (closedBall_subset_closedBall hr.2.le))⟩

/-! ### Essential interior, exterior and boundary -/

/-- The **essential interior** of `s` with respect to `μ`: the points at which `s` has density
one. For Lebesgue measure this is the set `E⁽¹⁾` of points of density one of `E`. -/
def essentialInterior (μ : Measure α) (s : Set α) : Set α :=
  {x | HasDensityAt μ s x 1}

/-- The **essential exterior** of `s` with respect to `μ`: the points at which `s` has density
zero. For Lebesgue measure this is the set `E⁽⁰⁾` of points of density zero of `E`. Where small
closed balls are null or of infinite measure every set has density zero (see `HasDensityAt`), so
`essentialExterior μ s` contains the complement of the support of `μ`. -/
def essentialExterior (μ : Measure α) (s : Set α) : Set α :=
  {x | HasDensityAt μ s x 0}

/-- The **essential boundary** of `s` with respect to `μ`: the points at which `s` has neither
density one nor density zero. This is the measure-theoretic boundary `∂ᵉE`, which ignores
modifications of `E` by null sets. Since the complement of the support of `μ` lies in
`essentialExterior μ s` (see `HasDensityAt`), the essential boundary lies inside the support. -/
def essentialBoundary (μ : Measure α) (s : Set α) : Set α :=
  (essentialInterior μ s ∪ essentialExterior μ s)ᶜ

@[simp]
theorem mem_essentialInterior : x ∈ essentialInterior μ s ↔ HasDensityAt μ s x 1 :=
  Iff.rfl

@[simp]
theorem mem_essentialExterior : x ∈ essentialExterior μ s ↔ HasDensityAt μ s x 0 :=
  Iff.rfl

@[simp]
theorem mem_essentialBoundary :
    x ∈ essentialBoundary μ s ↔ x ∉ essentialInterior μ s ∧ x ∉ essentialExterior μ s := by
  simp [essentialBoundary]

theorem essentialBoundary_def :
    essentialBoundary μ s = (essentialInterior μ s ∪ essentialExterior μ s)ᶜ :=
  (rfl)

/-- The essential interior and the essential exterior are disjoint. -/
theorem disjoint_essentialInterior_essentialExterior :
    Disjoint (essentialInterior μ s) (essentialExterior μ s) :=
  disjoint_left.2 fun _ h₁ h₀ =>
    one_ne_zero ((mem_essentialInterior.1 h₁).unique (mem_essentialExterior.1 h₀))

/-- The essential interior is invariant under modification of the set by null sets. -/
theorem essentialInterior_congr_ae (h : s =ᵐ[μ] t) :
    essentialInterior μ s = essentialInterior μ t :=
  ext fun _ => hasDensityAt_congr_ae h

/-- The essential exterior is invariant under modification of the set by null sets. -/
theorem essentialExterior_congr_ae (h : s =ᵐ[μ] t) :
    essentialExterior μ s = essentialExterior μ t :=
  ext fun _ => hasDensityAt_congr_ae h

/-- The essential boundary is invariant under modification of the set by null sets. -/
theorem essentialBoundary_congr_ae (h : s =ᵐ[μ] t) :
    essentialBoundary μ s = essentialBoundary μ t := by
  rw [essentialBoundary_def, essentialBoundary_def, essentialInterior_congr_ae h,
    essentialExterior_congr_ae h]

/-- Densities do not distinguish a set from its measurable hull `toMeasurable μ s`, since for an
s-finite measure the two have the same measure in every closed ball. -/
@[simp]
theorem hasDensityAt_toMeasurable [OpensMeasurableSpace α] [SFinite μ] :
    HasDensityAt μ (toMeasurable μ s) x d ↔ HasDensityAt μ s x d := by
  simp only [hasDensityAt_iff,
    Measure.measure_toMeasurable_inter_of_sfinite measurableSet_closedBall]

/-- The essential interior of the measurable hull `toMeasurable μ s` is that of `s`. -/
@[simp]
theorem essentialInterior_toMeasurable [OpensMeasurableSpace α] [SFinite μ] :
    essentialInterior μ (toMeasurable μ s) = essentialInterior μ s :=
  ext fun _ => hasDensityAt_toMeasurable

/-- The essential exterior of the measurable hull `toMeasurable μ s` is that of `s`. -/
@[simp]
theorem essentialExterior_toMeasurable [OpensMeasurableSpace α] [SFinite μ] :
    essentialExterior μ (toMeasurable μ s) = essentialExterior μ s :=
  ext fun _ => hasDensityAt_toMeasurable

/-- The essential boundary of the measurable hull `toMeasurable μ s` is that of `s`. -/
@[simp]
theorem essentialBoundary_toMeasurable [OpensMeasurableSpace α] [SFinite μ] :
    essentialBoundary μ (toMeasurable μ s) = essentialBoundary μ s := by
  rw [essentialBoundary_def, essentialBoundary_def, essentialInterior_toMeasurable,
    essentialExterior_toMeasurable]

/-- **The essential interior is local.** If `s` and `t` agree near `x`, then `x` is in the
essential interior of `s` exactly when it is in that of `t`. -/
theorem mem_essentialInterior_congr_of_eventuallyEq (hst : s =ᶠ[𝓝 x] t) :
    x ∈ essentialInterior μ s ↔ x ∈ essentialInterior μ t :=
  hasDensityAt_congr_of_eventuallyEq hst

/-- **The essential exterior is local.** If `s` and `t` agree near `x`, then `x` is in the
essential exterior of `s` exactly when it is in that of `t`. -/
theorem mem_essentialExterior_congr_of_eventuallyEq (hst : s =ᶠ[𝓝 x] t) :
    x ∈ essentialExterior μ s ↔ x ∈ essentialExterior μ t :=
  hasDensityAt_congr_of_eventuallyEq hst

/-- **The essential boundary is local.** If `s` and `t` agree near `x`, then `x` is an essential
boundary point of `s` exactly when it is one of `t`. -/
theorem mem_essentialBoundary_congr_of_eventuallyEq (hst : s =ᶠ[𝓝 x] t) :
    x ∈ essentialBoundary μ s ↔ x ∈ essentialBoundary μ t := by
  rw [mem_essentialBoundary, mem_essentialBoundary,
    mem_essentialInterior_congr_of_eventuallyEq hst,
    mem_essentialExterior_congr_of_eventuallyEq hst]

/-- For a neighbourhood `U` of `x`, the set `s ∩ U` has `x` as an essential boundary point exactly
when `s` does. -/
theorem mem_essentialBoundary_inter_iff_of_mem_nhds {U : Set α} (hU : U ∈ 𝓝 x) :
    x ∈ essentialBoundary μ (s ∩ U) ↔ x ∈ essentialBoundary μ s := by
  refine mem_essentialBoundary_congr_of_eventuallyEq (inter_eventuallyEqSet_left.mpr ?_)
  filter_upwards [hU] with y hy _ using hy

/-! ### Monotonicity, unions and intersections -/

/-- The essential interior is monotone, up to null sets. -/
theorem essentialInterior_mono_ae (h : s ≤ᵐ[μ] t) :
    essentialInterior μ s ⊆ essentialInterior μ t := fun x hx => by
  rw [mem_essentialInterior, hasDensityAt_iff] at hx ⊢
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hx tendsto_const_nhds
    (fun _ => ENNReal.div_le_div_right (measure_mono_ae (h.inter Filter.EventuallySubset.rfl)) _)
    fun r => measure_inter_div_le_one t (closedBall x r)

/-- The essential interior is monotone. -/
theorem essentialInterior_mono (h : s ⊆ t) : essentialInterior μ s ⊆ essentialInterior μ t :=
  essentialInterior_mono_ae h.eventuallySubset

/-- The essential exterior is antitone, up to null sets. -/
theorem essentialExterior_anti_ae (h : s ≤ᵐ[μ] t) :
    essentialExterior μ t ⊆ essentialExterior μ s := fun _ hx => by
  rw [mem_essentialExterior, hasDensityAt_iff] at hx ⊢
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx (fun _ => zero_le)
    fun _ => ENNReal.div_le_div_right (measure_mono_ae (h.inter Filter.EventuallySubset.rfl)) _

/-- The essential exterior is antitone. -/
theorem essentialExterior_anti (h : s ⊆ t) : essentialExterior μ t ⊆ essentialExterior μ s :=
  essentialExterior_anti_ae h.eventuallySubset

/-- A point is in the essential exterior of a union exactly when it is in the essential exterior
of both sets. -/
@[simp]
theorem essentialExterior_union :
    essentialExterior μ (s ∪ t) = essentialExterior μ s ∩ essentialExterior μ t := by
  refine Subset.antisymm (subset_inter (essentialExterior_anti subset_union_left)
    (essentialExterior_anti subset_union_right)) fun x ⟨hs, ht⟩ => ?_
  rw [mem_essentialExterior, hasDensityAt_iff] at hs ht ⊢
  have hsum : Tendsto (fun r => μ (s ∩ closedBall x r) / μ (closedBall x r) +
      μ (t ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hs.add ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun r => ?_
  rw [← ENNReal.add_div, union_inter_distrib_right]
  exact ENNReal.div_le_div_right (measure_union_le _ _) _

/-- The essential boundary of a union lies in the union of the essential boundaries. -/
theorem essentialBoundary_union_subset :
    essentialBoundary μ (s ∪ t) ⊆ essentialBoundary μ s ∪ essentialBoundary μ t := by
  intro x hx
  by_contra hst
  simp only [mem_union, mem_essentialBoundary, not_or, not_and_or, not_not] at hx hst
  obtain ⟨hs | hs, ht | ht⟩ := hst
  · exact hx.1 (essentialInterior_mono subset_union_left hs)
  · exact hx.1 (essentialInterior_mono subset_union_left hs)
  · exact hx.1 (essentialInterior_mono subset_union_right ht)
  · exact hx.2 (essentialExterior_union (μ := μ) ▸ ⟨hs, ht⟩)

/-- A point is in the essential interior of an intersection with a null-measurable set exactly
when it is in the essential interior of both sets. -/
@[simp]
theorem essentialInterior_inter (hs : NullMeasurableSet s μ) :
    essentialInterior μ (s ∩ t) = essentialInterior μ s ∩ essentialInterior μ t := by
  refine Subset.antisymm (subset_inter (essentialInterior_mono inter_subset_left)
    (essentialInterior_mono inter_subset_right)) fun x ⟨hxs, hxt⟩ => ?_
  have hc : HasDensityAt μ sᶜ x 0 := by
    simpa using (mem_essentialInterior.1 hxs).compl hs
      ((mem_essentialInterior.1 hxs).eventually_measure_closedBall_ne_zero_ne_top one_ne_zero)
  rw [mem_essentialInterior, hasDensityAt_iff] at hxt ⊢
  -- `t ∩ B ⊆ (s ∩ t ∩ B) ∪ (sᶜ ∩ B)` bounds the proportion of `s ∩ t` below by that of `t`
  -- minus that of `sᶜ`, which tends to `1 - 0`.
  have hlow := ENNReal.Tendsto.sub hxt hc (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun r => ?_)
    fun r => measure_inter_div_le_one _ _
  rw [tsub_le_iff_right, ← ENNReal.add_div]
  have hsub : t ∩ closedBall x r ⊆ s ∩ t ∩ closedBall x r ∪ sᶜ ∩ closedBall x r :=
    fun y ⟨hyt, hyB⟩ => (em (y ∈ s)).imp (fun hys => ⟨⟨hys, hyt⟩, hyB⟩) fun hys => ⟨hys, hyB⟩
  exact ENNReal.div_le_div_right ((measure_mono hsub).trans (measure_union_le _ _)) _

/-- The essential boundary of an intersection with a null-measurable set lies in the union of the
essential boundaries. -/
theorem essentialBoundary_inter_subset (hs : NullMeasurableSet s μ) :
    essentialBoundary μ (s ∩ t) ⊆ essentialBoundary μ s ∪ essentialBoundary μ t := by
  intro x hx
  by_contra hst
  simp only [mem_union, mem_essentialBoundary, not_or, not_and_or, not_not] at hx hst
  obtain ⟨hs' | hs', ht' | ht'⟩ := hst
  · exact hx.1 (essentialInterior_inter hs ▸ ⟨hs', ht'⟩)
  · exact hx.2 (essentialExterior_anti inter_subset_right ht')
  · exact hx.2 (essentialExterior_anti inter_subset_left hs')
  · exact hx.2 (essentialExterior_anti inter_subset_left hs')

/-! ### Density points -/

/-- `s` has **density `0`** at `x` with respect to `μ` (by default the volume):
`TauCeti.HasDensityAt μ s x 0`, for outer measure and centred closed balls. -/
abbrev HasDensityZeroAt (s : Set α) (x : α) (μ : Measure α := by volume_tac) : Prop :=
  HasDensityAt μ s x 0

/-- `x` is a **density point** of `s` with respect to `μ` (by default the volume): the
complement of `s` has density `0` at `x`. -/
def IsDensityPoint (s : Set α) (x : α) (μ : Measure α := by volume_tac) : Prop :=
  HasDensityZeroAt sᶜ x μ

theorem isDensityPoint_iff : IsDensityPoint s x μ ↔ HasDensityAt μ sᶜ x 0 :=
  Iff.rfl

/-- `x` is a density point of `s` iff it lies in the essential exterior of `sᶜ`. -/
theorem isDensityPoint_iff_mem_essentialExterior :
    IsDensityPoint s x μ ↔ x ∈ essentialExterior μ sᶜ :=
  mem_essentialExterior.symm

/-- Density zero passes to subsets up to null sets. -/
theorem HasDensityZeroAt.mono (h : HasDensityZeroAt t x μ) (hst : s ≤ᵐ[μ] t) :
    HasDensityZeroAt s x μ :=
  mem_essentialExterior.1 (essentialExterior_anti_ae hst (mem_essentialExterior.2 h))

/-- A density point of `s` is a density point of any set containing `s` up to a null set. -/
theorem IsDensityPoint.mono (h : IsDensityPoint s x μ) (hst : s ≤ᵐ[μ] t) :
    IsDensityPoint t x μ :=
  HasDensityZeroAt.mono h hst.compl

/-- A point is a density point of an intersection iff it is a density point of both sets. -/
@[simp]
theorem isDensityPoint_inter_iff :
    IsDensityPoint (s ∩ t) x μ ↔ IsDensityPoint s x μ ∧ IsDensityPoint t x μ := by
  simp only [isDensityPoint_iff_mem_essentialExterior, compl_inter, essentialExterior_union,
    mem_inter_iff]

section Compl

variable [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- The essential interior of the complement of a null-measurable set is its essential
exterior. -/
@[simp]
theorem essentialInterior_compl (hs : NullMeasurableSet s μ) :
    essentialInterior μ sᶜ = essentialExterior μ s := by
  ext x
  rw [mem_essentialInterior, mem_essentialExterior]
  exact hasDensityAt_compl_one_iff hs (eventually_measure_closedBall_ne_zero_ne_top μ x)

/-- The essential exterior of the complement of a null-measurable set is its essential
interior. -/
@[simp]
theorem essentialExterior_compl (hs : NullMeasurableSet s μ) :
    essentialExterior μ sᶜ = essentialInterior μ s := by
  rw [← essentialInterior_compl hs.compl, compl_compl]

omit [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] in
/-- A null-measurable set and its complement have the same essential boundary. -/
@[simp]
theorem essentialBoundary_compl (hs : NullMeasurableSet s μ) :
    essentialBoundary μ sᶜ = essentialBoundary μ s := by
  ext x
  simp only [mem_essentialBoundary, mem_essentialInterior, mem_essentialExterior]
  rcases eventually_measure_closedBall_ne_zero_ne_top_or_forall_hasDensityAt_zero μ x with hx | hx
  · rw [hasDensityAt_compl_one_iff hs hx, hasDensityAt_compl_zero_iff hs hx]
    tauto
  · simp [hx s, hx sᶜ]

end Compl

/-! ### Comparison with the topological interior and frontier -/

/-- A point outside the closure of `s` is in its essential exterior. -/
theorem compl_closure_subset_essentialExterior : (closure s)ᶜ ⊆ essentialExterior μ s := by
  intro x hx
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl x hx
  rw [mem_essentialExterior, hasDensityAt_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  rw [(disjoint_left.2 fun y hys hy => hεs (closedBall_subset_ball hr.2 hy)
    (subset_closure hys)).inter_eq, measure_empty, ENNReal.zero_div]

/-- An open set on which `s` is null lies in the essential exterior of `s`. -/
theorem subset_essentialExterior_of_measure_inter_eq_zero {U : Set α} (hU : IsOpen U)
    (h : μ (s ∩ U) = 0) : U ⊆ essentialExterior μ s := by
  rw [← essentialExterior_congr_ae (sdiff_ae_eq_self.2 h)]
  refine fun x hx => compl_closure_subset_essentialExterior fun hcl => ?_
  exact closure_minimal (sdiff_subset_compl _ _) hU.isClosed_compl hcl hx

/-- A `μ`-null set has density zero at every point. -/
theorem hasDensityZeroAt_of_measure_eq_zero (hs : μ s = 0) (x : α) : HasDensityZeroAt s x μ :=
  mem_essentialExterior.1 (subset_essentialExterior_of_measure_inter_eq_zero isOpen_univ
    (by rwa [inter_univ]) (mem_univ x))

/-- The essential interior of `s` lies in its closure. -/
theorem essentialInterior_subset_closure : essentialInterior μ s ⊆ closure s := fun _ hx =>
  not_not.1 fun hcl => disjoint_left.1 disjoint_essentialInterior_essentialExterior hx
    (compl_closure_subset_essentialExterior hcl)

/-- An interior point of `s` is in its essential interior, provided closed balls of small positive
radius around it have positive finite measure. -/
theorem mem_essentialInterior_of_mem_interior
    (hμ : ∀ᶠ r in 𝓝[>] 0, μ (closedBall x r) ≠ 0 ∧ μ (closedBall x r) ≠ ∞)
    (hx : x ∈ interior s) : x ∈ essentialInterior μ s := by
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  rw [mem_essentialInterior, hasDensityAt_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hε, hμ] with r hr hr'
  rw [inter_eq_right.2 ((closedBall_subset_ball hr.2).trans (hεs.trans interior_subset)),
    ENNReal.div_self hr'.1 hr'.2]

/-- A set whose complement is null has density one at `x`, provided closed balls of small positive
radius around `x` have positive finite measure. -/
theorem hasDensityAt_one_of_measure_compl_eq_zero
    (hx : ∀ᶠ r in 𝓝[>] 0, μ (closedBall x r) ≠ 0 ∧ μ (closedBall x r) ≠ ∞) (hs : μ sᶜ = 0) :
    HasDensityAt μ s x 1 :=
  HasDensityAt.congr_ae (mem_essentialInterior_of_mem_interior hx (by simp))
    (ae_eq_univ.2 hs).symm

section OpenPos

variable [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- An interior point of `s` is in its essential interior, for a locally finite measure that
charges every open set. -/
theorem interior_subset_essentialInterior : interior s ⊆ essentialInterior μ s := fun x hx =>
  mem_essentialInterior_of_mem_interior (eventually_measure_closedBall_ne_zero_ne_top μ x) hx

/-- An open set on which `s` is conull lies in the essential interior of `s`, for a locally finite
measure that charges every open set. -/
theorem subset_essentialInterior_of_measure_sdiff_eq_zero {U : Set α} (hU : IsOpen U)
    (h : μ (U \ s) = 0) : U ⊆ essentialInterior μ s := by
  rw [← essentialInterior_congr_ae (union_ae_eq_left_iff_ae_subset.2 (ae_subset.2 h))]
  exact (hU.subset_interior_iff.2 subset_union_right).trans interior_subset_essentialInterior

/-- The essential exterior of `s` lies in the complement of its interior. -/
theorem essentialExterior_subset_compl_interior : essentialExterior μ s ⊆ (interior s)ᶜ :=
  fun _ hx hint => disjoint_left.1 disjoint_essentialInterior_essentialExterior
    (interior_subset_essentialInterior hint) hx

/-- On a one-point space every set has density `0` or `1` at the point, for a locally finite
measure that charges every open set. -/
theorem hasDensityAt_zero_or_one_of_subsingleton [Subsingleton α] (s : Set α) (x : α) :
    HasDensityAt μ s x 0 ∨ HasDensityAt μ s x 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact Or.inl (by simp [hasDensityAt_iff])
  · rw [Subsingleton.eq_univ_of_nonempty hs]
    exact Or.inr (hasDensityAt_one_of_measure_compl_eq_zero
      (eventually_measure_closedBall_ne_zero_ne_top μ x) (by simp))

/-- **The densities of the cells of a partition add up to `1`.** If finitely many pairwise almost
disjoint null-measurable sets cover the space up to a null set and have densities `d i` at `x`,
then `∑ i, d i = 1`. -/
theorem sum_eq_one_of_hasDensityAt {ι : Type*} [Fintype ι]
    {s : ι → Set α} {d : ι → ℝ≥0∞} (hm : ∀ i, NullMeasurableSet (s i) μ)
    (hd : ∀ i j, i ≠ j → AEDisjoint μ (s i) (s j)) (hcov : μ (⋃ i, s i)ᶜ = 0)
    (hdens : ∀ i, HasDensityAt μ (s i) x (d i)) : ∑ i, d i = 1 :=
  (HasDensityAt.biUnion_finset (fun i _ => hdens i) (fun i _ j _ => hd i j)
    fun i _ => hm i).unique
    (hasDensityAt_one_of_measure_compl_eq_zero (eventually_measure_closedBall_ne_zero_ne_top μ x)
      (by simpa using hcov))

end OpenPos

/-- **The essential boundary lies in the topological frontier.** -/
theorem essentialBoundary_subset_frontier : essentialBoundary μ s ⊆ frontier s := by
  intro x hx
  rw [mem_essentialBoundary] at hx
  refine ⟨not_not.1 fun hcl => hx.2 (compl_closure_subset_essentialExterior hcl),
    fun hint => ?_⟩
  rcases eventually_measure_closedBall_ne_zero_ne_top_or_forall_hasDensityAt_zero μ x with hμ | hμ
  · exact hx.1 (mem_essentialInterior_of_mem_interior hμ hint)
  · exact hx.2 (hμ s)

end PseudoMetricSpace

/-! ### Translations -/

section Translation

variable {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd E]
  {μ : Measure E} [μ.IsAddRightInvariant] {s : Set E} {x h : E} {d : ℝ≥0∞}

/-- For a translation-invariant measure, the density of the translate `(· + h) ⁻¹' s` at `x` is the
density of `s` at `x + h`. -/
@[simp]
theorem hasDensityAt_preimage_add_right :
    HasDensityAt μ ((· + h) ⁻¹' s) x d ↔ HasDensityAt μ s (x + h) d := by
  have hball (r : ℝ) : closedBall x r = (· + h) ⁻¹' closedBall (x + h) r := by
    rw [preimage_add_right_closedBall, add_sub_cancel_right]
  simp only [hasDensityAt_iff, hball, ← preimage_inter, measure_preimage_add_right]

/-- For a translation-invariant measure, the essential interior commutes with translations. -/
@[simp]
theorem essentialInterior_preimage_add_right :
    essentialInterior μ ((· + h) ⁻¹' s) = (· + h) ⁻¹' essentialInterior μ s :=
  ext fun _ => hasDensityAt_preimage_add_right

/-- For a translation-invariant measure, the essential exterior commutes with translations. -/
@[simp]
theorem essentialExterior_preimage_add_right :
    essentialExterior μ ((· + h) ⁻¹' s) = (· + h) ⁻¹' essentialExterior μ s :=
  ext fun _ => hasDensityAt_preimage_add_right

/-- For a translation-invariant measure, the essential boundary commutes with translations. -/
@[simp]
theorem essentialBoundary_preimage_add_right :
    essentialBoundary μ ((· + h) ⁻¹' s) = (· + h) ⁻¹' essentialBoundary μ s := by
  rw [essentialBoundary_def, essentialBoundary_def, essentialInterior_preimage_add_right,
    essentialExterior_preimage_add_right, preimage_compl, preimage_union]

end Translation

/-! ### Lebesgue's density theorem -/

section Lebesgue

variable {α : Type*} [MetricSpace α] [MeasurableSpace α] [SecondCountableTopology α]
  [BorelSpace α] [HasBesicovitchCovering α] {μ : Measure α} [IsLocallyFiniteMeasure μ]
  {s : Set α}

/-- **Lebesgue's density theorem.** At almost every point a null-measurable set has density one
or zero, according to whether the point lies in the set. -/
theorem ae_hasDensityAt_indicator (hs : NullMeasurableSet s μ) :
    ∀ᵐ x ∂μ, HasDensityAt μ s x (s.indicator 1 x) :=
  hs.ae_tendsto_measure_inter_div

/-- **Lebesgue's density theorem.** A null-measurable set agrees almost everywhere with its
essential interior. -/
theorem essentialInterior_ae_eq (hs : NullMeasurableSet s μ) : essentialInterior μ s =ᵐ[μ] s :=
  hs.ae_eq_setOf_tendsto_measure_inter_div.symm

/-- **Lebesgue's density theorem.** The essential exterior of a null-measurable set agrees almost
everywhere with its complement. -/
theorem essentialExterior_ae_eq (hs : NullMeasurableSet s μ) :
    essentialExterior μ s =ᵐ[μ] sᶜ := by
  refine eventuallyEqSet_iff.2 ?_
  filter_upwards [ae_hasDensityAt_indicator hs] with x hx
  rw [mem_essentialExterior, mem_compl_iff]
  by_cases hxs : x ∈ s
  · simp only [indicator_of_mem hxs, Pi.one_apply] at hx
    exact iff_of_false (fun h => one_ne_zero (hx.unique h)) (not_not.2 hxs)
  · simp only [indicator_of_notMem hxs] at hx
    exact iff_of_true hx hxs

/-- **Lebesgue's density theorem.** The essential boundary of a null-measurable set is null. -/
theorem measure_essentialBoundary (hs : NullMeasurableSet s μ) :
    μ (essentialBoundary μ s) = 0 := by
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [ae_hasDensityAt_indicator hs] with x hx
  rw [mem_essentialBoundary, not_and_or, not_not, not_not, mem_essentialInterior,
    mem_essentialExterior]
  by_cases hxs : x ∈ s
  · exact Or.inl (by simpa [indicator_of_mem hxs] using hx)
  · exact Or.inr (by simpa [indicator_of_notMem hxs] using hx)

/-- The essential interior is idempotent: it is a canonical representative of the a.e. class of
a null-measurable set. -/
@[simp]
theorem essentialInterior_essentialInterior (hs : NullMeasurableSet s μ) :
    essentialInterior μ (essentialInterior μ s) = essentialInterior μ s :=
  essentialInterior_congr_ae (essentialInterior_ae_eq hs)

/-- The essential interior of an arbitrary set `s`, measurable or not, is null-measurable: it is
that of the measurable hull of `s`, to which it is almost everywhere equal. -/
theorem nullMeasurableSet_essentialInterior (s : Set α) :
    NullMeasurableSet (essentialInterior μ s) μ := by
  rw [← essentialInterior_toMeasurable]
  exact (measurableSet_toMeasurable μ s).nullMeasurableSet.congr
    (essentialInterior_ae_eq (measurableSet_toMeasurable μ s).nullMeasurableSet).symm

/-- The essential exterior of an arbitrary set `s`, measurable or not, is null-measurable: it is
that of the measurable hull of `s`, and almost everywhere equal to the complement of that hull. -/
theorem nullMeasurableSet_essentialExterior (s : Set α) :
    NullMeasurableSet (essentialExterior μ s) μ := by
  rw [← essentialExterior_toMeasurable]
  exact (measurableSet_toMeasurable μ s).compl.nullMeasurableSet.congr
    (essentialExterior_ae_eq (measurableSet_toMeasurable μ s).nullMeasurableSet).symm

/-- The essential boundary of an arbitrary set `s`, measurable or not, is null-measurable, as the
complement of the union of its essential interior and exterior. -/
theorem nullMeasurableSet_essentialBoundary (s : Set α) :
    NullMeasurableSet (essentialBoundary μ s) μ :=
  ((nullMeasurableSet_essentialInterior s).union (nullMeasurableSet_essentialExterior s)).compl

/-- For an arbitrary set `s`, almost every point at which the complement of `s` has density zero
lies in `s`. The complement of `s` and its measurable hull have the same density everywhere, and
almost every point of density zero of the hull lies outside the hull. -/
theorem essentialExterior_compl_ae_le (s : Set α) : essentialExterior μ sᶜ ≤ᵐ[μ] s := by
  rw [← essentialExterior_toMeasurable (μ := μ) (s := sᶜ)]
  exact (essentialExterior_ae_eq (μ := μ)
    (measurableSet_toMeasurable μ sᶜ).nullMeasurableSet).subset.trans
    (compl_subset_comm.1 (subset_toMeasurable μ sᶜ)).eventuallySubset

/-- A set `s`, not assumed measurable, is null-measurable exactly when almost every point of `s`
is a point of density zero of its complement. Such a set is almost everywhere equal to the
essential exterior of its complement, which is null-measurable; conversely, this is Lebesgue's
density theorem. -/
theorem nullMeasurableSet_iff_ae_le_essentialExterior_compl :
    NullMeasurableSet s μ ↔ s ≤ᵐ[μ] essentialExterior μ sᶜ := by
  refine ⟨fun hs => ?_, fun h => (nullMeasurableSet_essentialExterior sᶜ).congr
    ((essentialExterior_compl_ae_le s).antisymm h)⟩
  filter_upwards [(essentialExterior_ae_eq hs.compl).superset] with x hx hxs
    using hx (by rwa [compl_compl])

end Lebesgue

/-! ### Lower volume density bounds for Haar measures -/

section AddHaar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {s : Set E} {x : E}

/-- Against an additive Haar measure on a space of dimension `n`, a set filling a proportion
`ofReal (r ^ n) ≤ c μ(s ∩ ball x r)`, `c ≠ ∞`, of every small ball around `x` does not have density
zero at `x`. -/
theorem not_hasDensityAt_zero_of_eventually_ofReal_pow_le_mul_measure_inter_ball {c : ℝ≥0∞}
    (hc : c ≠ ∞)
    (h : ∀ᶠ r in 𝓝[>] 0, ENNReal.ofReal (r ^ Module.finrank ℝ E) ≤ c * μ (s ∩ ball x r)) :
    ¬HasDensityAt μ s x 0 := by
  intro h0
  have hB : μ (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  -- The proportions of `s` in the closed balls stay above `(c μ(ball 0 1))⁻¹`.
  have hlim : Tendsto (fun r => c * μ (ball (0 : E) 1) *
      (μ (s ∩ closedBall x r) / μ (closedBall x r))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (hasDensityAt_iff.1 h0)
      (Or.inr (ENNReal.mul_ne_top hc hB))
  refine absurd (ge_of_tendsto hlim ?_) (by simp : ¬(1 : ℝ≥0∞) ≤ 0)
  filter_upwards [h, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
  have h0' : μ (closedBall x r) ≠ 0 := (measure_closedBall_pos μ x hr0).ne'
  have htop : μ (closedBall x r) ≠ ∞ := measure_closedBall_lt_top.ne
  rw [← ENNReal.div_self h0' htop, ← mul_div_assoc]
  refine ENNReal.div_le_div_right ?_ _
  rw [Measure.addHaar_closedBall μ x hr0.le, mul_right_comm]
  gcongr
  exact hr.trans (by gcongr; exact ball_subset_closedBall)

/-- A set containing, for every small `ρ > 0`, a ball of radius `δ ρ` inside `ball x ρ`, for a
fixed `δ > 0`, does not have density zero at `x`. -/
theorem not_hasDensityAt_zero_of_eventually_exists_ball_subset {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ ρ in 𝓝[>] 0, ∃ y, ball y (δ * ρ) ⊆ s ∩ ball x ρ) : ¬HasDensityAt μ s x 0 := by
  set n := Module.finrank ℝ E
  have hB : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hBt : μ (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  refine not_hasDensityAt_zero_of_eventually_ofReal_pow_le_mul_measure_inter_ball
    (c := ENNReal.ofReal (δ⁻¹ ^ n) * (μ (ball (0 : E) 1))⁻¹)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 hB)) ?_
  filter_upwards [h, self_mem_nhdsWithin] with ρ ⟨y, hy⟩ (hρ : 0 < ρ)
  -- Shrinking the radius by the factor `δ` multiplies the volume by `δ ^ n`.
  have hδρ : ENNReal.ofReal (ρ ^ n) = ENNReal.ofReal (δ⁻¹ ^ n) * ENNReal.ofReal ((δ * ρ) ^ n) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, inv_mul_cancel_left₀ hδ.ne']
  calc ENNReal.ofReal (ρ ^ n)
      = ENNReal.ofReal (δ⁻¹ ^ n) * (μ (ball (0 : E) 1))⁻¹ * μ (ball y (δ * ρ)) := by
        rw [Measure.addHaar_ball_of_pos μ y (by positivity), hδρ, mul_comm _ (μ _), mul_assoc,
          ENNReal.inv_mul_cancel_left hB hBt]
    _ ≤ ENNReal.ofReal (δ⁻¹ ^ n) * (μ (ball (0 : E) 1))⁻¹ * μ (s ∩ ball x ρ) := by gcongr

/-- **Points of the essential boundary are balanced at arbitrarily small scales.** Against an
additive Haar measure, at a point `x` of the essential boundary of any set `s`, there is `a > 0`
such that for arbitrarily small radii `r > 0` both `s` and its complement fill a proportion at
least `a` of `closedBall x r`. -/
theorem exists_pos_frequently_ofReal_mul_measure_closedBall_le (hx : x ∈ essentialBoundary μ s) :
    ∃ a > 0, ∃ᶠ r in 𝓝[>] 0,
      ENNReal.ofReal a * μ (closedBall x r) ≤ μ (s ∩ closedBall x r) ∧
        ENNReal.ofReal a * μ (closedBall x r) ≤ μ (closedBall x r \ s) := by
  set N : ℝ → ℝ := fun r => μ.real (s ∩ closedBall x r)
  set D : ℝ → ℝ := fun r => μ.real (closedBall x r)
  have hD0 {r : ℝ} (hr : 0 < r) : 0 < D r :=
    ENNReal.toReal_pos (measure_closedBall_pos μ x hr).ne' measure_closedBall_lt_top.ne
  have hNfin (r : ℝ) : μ (s ∩ closedBall x r) ≠ ∞ :=
    measure_ne_top_of_subset inter_subset_right measure_closedBall_lt_top.ne
  -- The proportion `ψ r` of `s` in `closedBall x r` depends continuously on `r > 0`, since `D r` is
  -- a multiple of `r ^ n`.
  set ψ : ℝ → ℝ := fun r => N r / D r
  have hDcont {r : ℝ} (hr : 0 < r) : ContinuousAt D r := by
    refine ((continuous_pow (Module.finrank ℝ E)).mul
      (continuous_const (y := μ.real (ball (0 : E) 1)))).continuousAt.congr ?_
    filter_upwards [Ioi_mem_nhds hr] with ρ hρ
    exact (Measure.addHaar_real_closedBall μ x (le_of_lt hρ)).symm
  have hcont : ContinuousOn ψ (Ioi 0) := fun r hr =>
    ((continuousAt_measureReal_inter_closedBall μ s (hDcont hr)).div (hDcont hr)
      (hD0 hr).ne').continuousWithinAt
  have hψ : ∀ᶠ r in 𝓝[>] 0, ψ r ∈ Icc 0 1 := Eventually.of_forall fun r =>
    ⟨div_nonneg measureReal_nonneg measureReal_nonneg, div_le_one_of_le₀
      (measureReal_mono inter_subset_right measure_closedBall_lt_top.ne) measureReal_nonneg⟩
  -- The proportion in `ℝ≥0∞` used by `HasDensityAt` is eventually `ENNReal.ofReal ∘ ψ`.
  have heq : (fun r => ENNReal.ofReal (ψ r)) =ᶠ[𝓝[>] 0]
      fun r => μ (s ∩ closedBall x r) / μ (closedBall x r) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [ENNReal.ofReal_div_of_pos (hD0 hr), ofReal_measureReal (hNfin r),
      ofReal_measureReal measure_closedBall_lt_top.ne]
  have hlim {d : ℝ} (h : Tendsto ψ (𝓝[>] 0) (𝓝 d)) : HasDensityAt μ s x (ENNReal.ofReal d) :=
    (ENNReal.tendsto_ofReal h).congr' heq
  rw [mem_essentialBoundary, mem_essentialInterior, mem_essentialExterior] at hx
  obtain ⟨c, d, hc, hd, hfreq⟩ := hcont.exists_frequently_mem_Icc_of_not_tendsto hψ
    (fun h => hx.2 (by simpa using hlim h)) (fun h => hx.1 (by simpa using hlim h))
  refine ⟨min c (1 - d), lt_min hc (sub_pos.2 hd),
    (hfreq.and_eventually self_mem_nhdsWithin).mono fun r ⟨⟨h₁, h₂⟩, hr⟩ => ?_⟩
  have hr : 0 < r := hr
  rw [le_div_iff₀ (hD0 hr)] at h₁
  rw [div_le_iff₀ (hD0 hr)] at h₂
  have hB : μ (closedBall x r) = ENNReal.ofReal (D r) :=
    (ofReal_measureReal measure_closedBall_lt_top.ne).symm
  rw [hB, ← ENNReal.ofReal_mul (le_min hc.le (sub_pos.2 hd).le)]
  constructor
  · rw [← ofReal_measureReal (hNfin r)]
    exact ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) (hD0 hr).le).trans h₁)
  · rw [← ofReal_measureReal (measure_ne_top_of_subset sdiff_subset measure_closedBall_lt_top.ne),
      ← sdiff_inter_self_eq_sdiff]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_measureReal_sdiff (hNfin r)))
    have := min_le_right c (1 - d)
    have := (hD0 hr).le
    nlinarith

/-! ### Convex sets -/

/-- **The frontier of a convex set lies in its essential boundary.** Against an additive Haar
measure, a convex set with nonempty interior has neither density zero nor density one at any
point of its frontier. -/
theorem _root_.Convex.frontier_subset_essentialBoundary (hs : Convex ℝ s)
    (hs' : (interior s).Nonempty) : frontier s ⊆ essentialBoundary μ s := by
  intro x hx
  obtain ⟨z, hz⟩ := hs'
  obtain ⟨ρ, hρ, hzρ⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  set R := ‖z - x‖ + ρ
  have hR : 0 < R := by positivity
  set n := Module.finrank ℝ E
  have hB0 : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hBtop : μ (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  set c : ℝ≥0∞ := ENNReal.ofReal ((R / ρ) ^ n) * (μ (ball (0 : E) 1))⁻¹
  have hc : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 hB0)
  -- A ball of radius `ρ r / R` has measure `(ρ / R) ^ n` times that of a ball of radius `r`.
  have hball (y : E) {r : ℝ} (hr : 0 < r) :
      ENNReal.ofReal (r ^ n) = c * μ (ball y (r / R * ρ)) := by
    have h : r ^ n = (R / ρ) ^ n * (r / R * ρ) ^ n := by
      rw [← mul_pow]
      field_simp
    rw [Measure.addHaar_ball_of_pos μ y (by positivity), h, ENNReal.ofReal_mul (by positivity)]
    calc ENNReal.ofReal ((R / ρ) ^ n) * ENNReal.ofReal ((r / R * ρ) ^ n)
        = ENNReal.ofReal ((R / ρ) ^ n) * ENNReal.ofReal ((r / R * ρ) ^ n) *
            ((μ (ball (0 : E) 1))⁻¹ * μ (ball (0 : E) 1)) := by
          simp [ENNReal.inv_mul_cancel hB0 hBtop]
      _ = c * (ENNReal.ofReal ((r / R * ρ) ^ n) * μ (ball (0 : E) 1)) := by
          simp only [c]; ring
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r ≤ R := Ioc_mem_nhdsGT hR
  rw [mem_essentialBoundary, mem_essentialInterior, mem_essentialExterior]
  constructor
  · -- The complement fills a fixed proportion of small balls, so `s` has no density one.
    intro h1
    have h0 : HasDensityAt μ sᶜ x 0 := by
      simpa using h1.compl (hs.nullMeasurableSet μ)
        (Metric.eventually_measure_closedBall_ne_zero_ne_top μ x)
    refine not_hasDensityAt_zero_of_eventually_ofReal_pow_le_mul_measure_inter_ball hc ?_ h0
    filter_upwards [hev] with r hr
    rw [hball (x - (r / R) • (z - x)) hr.1]
    gcongr
    exact hs.ball_sub_smul_sub_subset_compl_inter_ball (hzρ.trans interior_subset) hx.1 hx.2
      le_rfl hr.1.le hr.2
  · -- The set fills a fixed proportion of small balls, so it has no density zero.
    refine not_hasDensityAt_zero_of_eventually_ofReal_pow_le_mul_measure_inter_ball hc ?_
    filter_upwards [hev] with r hr
    rw [hball (x + (r / R) • (z - x)) hr.1]
    gcongr
    exact (hs.ball_add_smul_sub_subset_interior_inter_ball (hzρ.trans interior_subset) hx.1
      le_rfl hr.1.le hr.2).trans
      (inter_subset_inter_left _ interior_subset)

/-- **The essential boundary of a convex set is its frontier.** Against an additive Haar measure,
a convex set with nonempty interior has essential boundary equal to its topological frontier. -/
theorem _root_.Convex.essentialBoundary_eq_frontier (hs : Convex ℝ s)
    (hs' : (interior s).Nonempty) : essentialBoundary μ s = frontier s :=
  essentialBoundary_subset_frontier.antisymm (hs.frontier_subset_essentialBoundary hs')

end AddHaar

end TauCeti
