/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Besicovitch covering: density points, subspaces and Lebesgue differentiation

For a null-measurable set `s`, the proportion of the complement `sᶜ` in a set of positive finite
measure is one minus the proportion of `s`. Consequently, if the proportion of `s` along
a family of such sets tends to `d`, that of `sᶜ` tends to `1 - d`; in particular `s` has density
one along the family exactly when `sᶜ` has density zero along it. This lets density arguments
estimate the complement, where measures add, and return to density-one points.

For a locally finite measure on a second-countable metric space with its Borel σ-algebra and the
Besicovitch covering property, Mathlib's density theorem
`Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet` identifies the limit of
`μ (s ∩ closedBall x r) / μ (closedBall x r)` almost everywhere for a measurable set.
We extend it to null-measurable sets and record its set form: a null-measurable set agrees almost
everywhere with its set of density-one points. That set is a canonical representative of the
`μ`-a.e. class of `s`, since it depends only on that class.
Dually, a set `s` is null if each of its points is the centre of arbitrarily small closed balls of
which `s` fills at most a fraction `c < 1`
(`TauCeti.measure_eq_zero_of_forall_measure_inter_closedBall_le`), with no measurability assumed. In
a finite-dimensional real normed space with a Haar measure this applies to porous sets
(`TauCeti.measure_eq_zero_of_forall_exists_ball_subset_closedBall_sdiff`).

The topological Besicovitch covering theorem gives, for radii bounded above at the points of a
set `s`, finitely many countable families of points of `s` with disjoint closed balls whose open
balls cover `s` (`Besicovitch.exists_countable_disjoint_covering_families`). Summing over these
families compares a measure with a set function that is superadditive on disjoint balls, as in
maximal inequalities.

A countable compact set is covered by finitely many open balls, centred at its points and as small
as desired, whose closed balls are disjoint
(`Set.Countable.exists_finset_pairwiseDisjoint_closedBall_covering`). This is the covering theorem
for the sum of the Dirac measures of the points, with radii whose spheres miss the set.

The Besicovitch covering property passes to subspaces (`Isometry.hasBesicovitchCovering`), so
an open subset of a finite-dimensional real normed space has it too. This lets differentiation
theorems apply to measures that are only locally finite on an open set, such as derivative
measures of functions of locally bounded variation. For such measures, the Besicovitch Vitali
family gives the Lebesgue differentiation theorem along concentric closed balls,
`Besicovitch.ae_tendsto_average_closedBall`.

For two locally finite measures `μ` and `ρ`, the ratio `μ (closedBall x r) / ρ (closedBall x r)`
tends, at `μ`-almost every point, to the inverse of the Radon–Nikodym derivative of `ρ` with
respect to `μ` (`Besicovitch.ae_tendsto_div_inv_rnDeriv`). It tends to infinity only on a
`ρ`-null set (`Besicovitch.measure_setOf_tendsto_div_top_eq_zero`), and at `μ`-almost every
point of a `ρ`-null set (`Besicovitch.measure_sdiff_setOf_tendsto_div_top_eq_zero`).
-/

public section

open Filter Metric Set Topology
open scoped ENNReal

namespace MeasureTheory

namespace NullMeasurableSet

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}

/-- For a null-measurable set `s`, along sets of positive finite measure, if the proportion of
`s` tends to `d` then the proportion of `sᶜ` tends to `1 - d`. -/
theorem tendsto_measure_compl_inter_div (hs : NullMeasurableSet s μ) {l : Filter ι}
    {u : ι → Set α} (hu : ∀ᶠ i in l, μ (u i) ≠ 0 ∧ μ (u i) ≠ ∞) {d : ℝ≥0∞}
    (h : Tendsto (fun i => μ (s ∩ u i) / μ (u i)) l (𝓝 d)) :
    Tendsto (fun i => μ (sᶜ ∩ u i) / μ (u i)) l (𝓝 (1 - d)) := by
  refine (ENNReal.Tendsto.sub tendsto_const_nhds h (Or.inl ENNReal.one_ne_top)).congr' ?_
  filter_upwards [hu] with i ⟨h0, htop⟩
  have hadd : μ (s ∩ u i) + μ (sᶜ ∩ u i) = μ (u i) := by
    rw [inter_comm s, inter_comm sᶜ, ← sdiff_eq, measure_inter_add_sdiff₀ _ hs]
  rw [← ENNReal.div_self h0 htop, ← ENNReal.sub_div (fun _ _ => h0), ← hadd,
    ENNReal.add_sub_cancel_left (measure_ne_top_of_subset inter_subset_right htop)]

/-- For a null-measurable set `s`, along sets of positive finite measure the proportion of `sᶜ`
tends to zero exactly when the proportion of `s` tends to one. -/
theorem tendsto_measure_compl_inter_div_iff (hs : NullMeasurableSet s μ) {l : Filter ι}
    {u : ι → Set α} (hu : ∀ᶠ i in l, μ (u i) ≠ 0 ∧ μ (u i) ≠ ∞) :
    Tendsto (fun i => μ (sᶜ ∩ u i) / μ (u i)) l (𝓝 0) ↔
      Tendsto (fun i => μ (s ∩ u i) / μ (u i)) l (𝓝 1) := by
  refine ⟨fun h => ?_, fun h => by simpa using hs.tendsto_measure_compl_inter_div hu h⟩
  simpa using hs.compl.tendsto_measure_compl_inter_div hu h

variable [MetricSpace α] [SecondCountableTopology α] [BorelSpace α] [HasBesicovitchCovering α]
  [IsLocallyFiniteMeasure μ]

/-- **Lebesgue's density theorem** for a null-measurable set `s`: at almost every point `x`, the
proportion of `s` in the closed ball around `x` tends to the value at `x` of the indicator of
`s`. This extends `Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet` to null-measurable
sets. -/
theorem ae_tendsto_measure_inter_div (hs : NullMeasurableSet s μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r => μ (s ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0)
      (𝓝 (s.indicator 1 x)) := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet μ
    (measurableSet_toMeasurable μ s),
    indicator_ae_eq_of_ae_eq_set (f := (1 : α → ℝ≥0∞)) hs.toMeasurable_ae_eq]
    with x hx hxs
  simpa only [Measure.measure_toMeasurable_inter_of_sfinite measurableSet_closedBall, hxs] using hx

/-- A null-measurable set agrees almost everywhere with its set of density points with
respect to `μ`, the points at which its proportion of closed balls tends to one. -/
theorem ae_eq_setOf_tendsto_measure_inter_div (hs : NullMeasurableSet s μ) :
    s =ᵐ[μ] {x | Tendsto (fun r => μ (s ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0)
      (𝓝 1)} := by
  refine eventuallyEqSet_iff.2 ?_
  filter_upwards [hs.ae_tendsto_measure_inter_div] with x hx
  -- `x ∈ s` exactly when the limit `s.indicator 1 x` of the proportions is `1`.
  rw [← indicator_eq_one_iff_mem ℝ≥0∞]
  exact ⟨fun h => h ▸ hx, tendsto_nhds_unique hx⟩

end NullMeasurableSet

end MeasureTheory

/-! ### The Besicovitch covering property for subspaces -/

/-- The Besicovitch covering property passes along isometric embeddings: a satellite
configuration in the domain maps to one in the codomain. -/
theorem Isometry.hasBesicovitchCovering {α β : Type*} [MetricSpace α] [MetricSpace β]
    [HasBesicovitchCovering β] {f : α → β} (hf : Isometry f) : HasBesicovitchCovering α := by
  obtain ⟨N, τ, hτ, hN⟩ := HasBesicovitchCovering.no_satelliteConfig (X := β)
  refine ⟨N, τ, hτ, ⟨fun a => hN.false ?_⟩⟩
  exact
    { c := f ∘ a.c
      r := a.r
      rpos := a.rpos
      h := fun i j hij => by simpa only [Function.comp_apply, hf.dist_eq] using a.h hij
      hlast := fun i hi => by simpa only [Function.comp_apply, hf.dist_eq] using a.hlast i hi
      inter := fun i hi => by simpa only [Function.comp_apply, hf.dist_eq] using a.inter i hi }

/-- A subspace of a metric space with the Besicovitch covering property has it too. -/
instance Subtype.hasBesicovitchCovering {α : Type*} [MetricSpace α] [HasBesicovitchCovering α]
    (p : α → Prop) : HasBesicovitchCovering (Subtype p) :=
  isometry_subtypeVal.hasBesicovitchCovering

/-! ### Countable covering families -/

namespace Besicovitch

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]

/-- **The Besicovitch covering theorem, with countable families of points.** If there are no
satellite configurations with `N + 1` points, then for every set `s` and radii `r x ∈ (0, R]` at
its points there are `N` countable subsets of `s`, each with pairwise disjoint closed balls
`closedBall x (r x)`, whose open balls `ball x (r x)` together cover `s`. This is the topological
theorem `Besicovitch.exist_disjoint_covering_families` for the ball package of `s`; countability
comes from second countability, since the balls have positive radii. -/
theorem exists_countable_disjoint_covering_families {N : ℕ} {τ : ℝ} (hτ : 1 < τ)
    (hN : IsEmpty (SatelliteConfig X N τ)) (s : Set X) {r : X → ℝ} {R : ℝ}
    (hr : ∀ x ∈ s, 0 < r x) (hR : ∀ x ∈ s, r x ≤ R) :
    ∃ t : Fin N → Set X, (∀ i, t i ⊆ s) ∧ (∀ i, (t i).Countable) ∧
      (∀ i, (t i).PairwiseDisjoint fun x => closedBall x (r x)) ∧
      s ⊆ ⋃ i, ⋃ x ∈ t i, ball x (r x) := by
  let a : BallPackage s X :=
    { c := fun x => x
      r := fun x => r x
      rpos := fun x => hr x x.property
      r_bound := R
      r_le := fun x => hR x x.property }
  obtain ⟨u, hu, hcov⟩ := exist_disjoint_covering_families hτ hN a
  have hts (i : Fin N) : ((↑) '' u i : Set X) ⊆ s := Subtype.coe_image_subset _ _
  have hdisj (i : Fin N) :
      ((↑) '' u i : Set X).PairwiseDisjoint fun x => closedBall x (r x) :=
    Subtype.val_injective.injOn.pairwiseDisjoint_image.2 (hu i)
  refine ⟨fun i => (↑) '' u i, hts, fun i => ?_, hdisj, fun x hx => ?_⟩
  · exact (hdisj i).countable_of_nonempty_interior fun y hy =>
      (nonempty_ball.2 (hr y (hts i hy))).mono ball_subset_interior_closedBall
  · simpa [a] using hcov ⟨⟨x, hx⟩, rfl⟩

end Besicovitch

/-! ### Differentiation along concentric closed balls -/

namespace Besicovitch

variable {β F : Type*} [MetricSpace β] [MeasurableSpace β] [BorelSpace β]
  [SecondCountableTopology β] [HasBesicovitchCovering β] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F]

open MeasureTheory

/-- **Lebesgue's differentiation theorem** for a locally finite measure in a space with the
Besicovitch covering property: for a locally integrable function `f`, at almost every point `x`
the averages of `f` over the closed balls around `x` tend to `f x`. -/
theorem ae_tendsto_average_closedBall (μ : Measure β) [IsLocallyFiniteMeasure μ] {f : β → F}
    (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r => ⨍ y in closedBall x r, f y ∂μ) (𝓝[>] 0) (𝓝 (f x)) := by
  filter_upwards [(Besicovitch.vitaliFamily μ).ae_tendsto_average hf] with x hx
    using hx.comp (Besicovitch.tendsto_filterAt μ x)

end Besicovitch

/-! ### Ratios of two measures on small balls -/

namespace Besicovitch

variable {β : Type*} [MetricSpace β] [MeasurableSpace β] [BorelSpace β]
  [SecondCountableTopology β] [HasBesicovitchCovering β]

open MeasureTheory

/-- For locally finite measures `μ` and `ρ`, at `μ`-almost every point `x` the ratio
`μ (closedBall x r) / ρ (closedBall x r)` tends to the inverse of the Radon–Nikodym derivative of
`ρ` with respect to `μ` as `r → 0⁺`. -/
theorem ae_tendsto_div_inv_rnDeriv (μ ρ : Measure β) [IsLocallyFiniteMeasure μ]
    [IsLocallyFiniteMeasure ρ] :
    ∀ᵐ x ∂μ, Tendsto (fun r ↦ μ (closedBall x r) / ρ (closedBall x r)) (𝓝[>] 0)
      (𝓝 (ρ.rnDeriv μ x)⁻¹) := by
  filter_upwards [ae_tendsto_rnDeriv ρ μ, (Besicovitch.vitaliFamily μ).ae_eventually_measure_pos]
    with x hx hpos
  refine (tendsto_inv_iff.2 hx).congr' ?_
  filter_upwards [(tendsto_filterAt μ x).eventually hpos,
    (tendsto_filterAt μ x).eventually ((Besicovitch.vitaliFamily μ).eventually_measure_lt_top x)]
    with r h0 htop
  exact ENNReal.inv_div (.inl htop.ne) (.inl h0.ne')

/-- For locally finite measures `μ` and `ρ`, the ratio `μ (closedBall x r) / ρ (closedBall x r)`
tends to infinity as `r → 0⁺` only on a `ρ`-null set. -/
theorem measure_setOf_tendsto_div_top_eq_zero (μ ρ : Measure β) [IsLocallyFiniteMeasure μ]
    [IsLocallyFiniteMeasure ρ] :
    ρ {x | Tendsto (fun r ↦ μ (closedBall x r) / ρ (closedBall x r)) (𝓝[>] 0) (𝓝 ∞)} = 0 := by
  refine measure_mono_null ?_ (ae_iff.1 ((ae_tendsto_rnDeriv μ ρ).and (μ.rnDeriv_lt_top ρ)))
  rintro x hx ⟨h, hlt⟩
  exact hlt.ne (tendsto_nhds_unique h hx)

/-- For locally finite measures `μ` and `ρ` and a `ρ`-null set `T`, at `μ`-almost every point `x`
of `T` the ratio `μ (closedBall x r) / ρ (closedBall x r)` tends to infinity as `r → 0⁺`. -/
theorem measure_sdiff_setOf_tendsto_div_top_eq_zero (μ ρ : Measure β) [IsLocallyFiniteMeasure μ]
    [IsLocallyFiniteMeasure ρ] {T : Set β} (hT : ρ T = 0) :
    μ (T \ {x | Tendsto (fun r ↦ μ (closedBall x r) / ρ (closedBall x r)) (𝓝[>] 0) (𝓝 ∞)}) =
      0 := by
  refine measure_mono_null ?_ (ae_iff.1
    ((Measure.ae_rnDeriv_eq_zero_of_measure_eq_zero (ν := μ) hT).and
      (ae_tendsto_div_inv_rnDeriv μ ρ)))
  rintro x ⟨hxT, hxN⟩ ⟨h0, h⟩
  exact hxN (by simpa [h0 hxT] using h)

end Besicovitch

namespace TauCeti

open MeasureTheory Module

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [SecondCountableTopology X]
  [BorelSpace X] [HasBesicovitchCovering X]

/-- **A density criterion for null sets.** If each point of `Q` is the centre of arbitrarily small
closed balls of which `Q` fills at most a fraction `c < 1`, then `Q` is null, by Lebesgue's density
theorem. The fraction may depend on the point, and no measurability is assumed. -/
theorem measure_eq_zero_of_forall_measure_inter_closedBall_le (ν : Measure X)
    [IsLocallyFiniteMeasure ν] (Q : Set X)
    (h : ∀ z ∈ Q, ∃ c < 1, ∃ᶠ r in 𝓝[>] 0, ν (Q ∩ closedBall z r) ≤ c * ν (closedBall z r)) :
    ν Q = 0 := by
  rw [← Measure.restrict_apply_self ν Q]
  refine measure_mono_null ?_ (ae_iff.1 (Besicovitch.ae_tendsto_measure_inter_div ν Q))
  intro z hzQ hz
  obtain ⟨c, hc, hcz⟩ := h z hzQ
  exact not_le.2 hc
    (le_of_tendsto_of_frequently hz (hcz.mono fun r hr => ENNReal.div_le_of_le_mul hr))

/-- **Porous sets are null.** Let `μ` be an additive Haar measure on a finite-dimensional real
normed space. If each point `x` of `s` has a `δ > 0` such that arbitrarily small closed balls around
`x`, of radius `r`, contain a ball of radius `δ * r` that misses `s`, then `μ s = 0`. No
measurability is assumed. -/
theorem measure_eq_zero_of_forall_exists_ball_subset_closedBall_sdiff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {s : Set E}
    (h : ∀ x ∈ s, ∃ δ > 0, ∃ᶠ r in 𝓝[>] 0, ∃ y, ball y (δ * r) ⊆ closedBall x r \ s) :
    μ s = 0 := by
  refine measure_eq_zero_of_forall_measure_inter_closedBall_le μ s fun x hx => ?_
  obtain ⟨δ, hδ, hx⟩ := h x hx
  -- `s` fills at most the fraction `1 - δ ^ n` of each of these balls.
  have hδn : 0 < ENNReal.ofReal (δ ^ finrank ℝ E) := ENNReal.ofReal_pos.2 (by positivity)
  refine ⟨1 - ENNReal.ofReal (δ ^ finrank ℝ E),
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hδn.ne',
    (hx.and_eventually self_mem_nhdsWithin).mono ?_⟩
  rintro r ⟨⟨y, hy⟩, hr : 0 < r⟩
  have hball : μ (ball y (δ * r)) = ENNReal.ofReal (δ ^ finrank ℝ E) * μ (closedBall x r) := by
    rw [Measure.addHaar_ball_mul_of_pos _ _ hδ, Measure.addHaar_closedBall _ _ hr.le,
      Measure.addHaar_ball_of_pos _ _ hr]
  rw [ENNReal.sub_mul fun _ _ => measure_closedBall_lt_top.ne, one_mul, ← hball]
  refine ENNReal.le_sub_of_add_le_right measure_ball_lt_top.ne ?_
  have hdisj : Disjoint (s ∩ closedBall x r) (ball y (δ * r)) :=
    disjoint_left.2 fun z hz hzy => (hy hzy).2 hz.1
  rw [← measure_union hdisj measurableSet_ball]
  exact measure_mono (union_subset inter_subset_right (hy.trans sdiff_subset))

/-- **Countable compact sets are covered by finitely many small disjoint balls.** Let `K` be a
countable compact set in a metric space with the Besicovitch covering property, and let `R x > 0`
for `x ∈ K`. Then there are finitely many points `x` of `K` and radii `r x < R x` such that the
closed balls `closedBall x (r x)` are disjoint and the open balls `ball x (r x)` cover `K`. -/
theorem _root_.Set.Countable.exists_finset_pairwiseDisjoint_closedBall_covering
    {X : Type*} [MetricSpace X] [SecondCountableTopology X] [HasBesicovitchCovering X] {K : Set X}
    (hK : K.Countable) (hKc : IsCompact K) {R : X → ℝ} (hR : ∀ x ∈ K, 0 < R x) :
    ∃ (t : Finset X) (r : X → ℝ), ↑t ⊆ K ∧ (∀ x ∈ t, 0 < r x ∧ r x < R x) ∧
      ((t : Set X).PairwiseDisjoint fun x ↦ closedBall x (r x)) ∧ K ⊆ ⋃ x ∈ t, ball x (r x) := by
  borelize X
  have : Countable K := hK.to_subtype
  let μ : Measure X := Measure.sum fun x : K ↦ Measure.dirac (x : X)
  -- All but countably many radii give spheres which miss `K`.
  have hrad (x : X) (δ : ℝ) (hδ : 0 < δ) : ({r | Disjoint (sphere x r) K} ∩ Ioo 0 δ).Nonempty := by
    obtain ⟨r, hr, hrK⟩ := ((hK.image fun y ↦ dist y x).dense_compl ℝ).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.2 hδ)
    exact ⟨r, disjoint_left.2 fun y hy hyK ↦ hr ⟨y, hyK, mem_sphere.1 hy⟩, hrK⟩
  obtain ⟨t, r, -, htK, hr, hμ, hdisj⟩ := Besicovitch.exists_disjoint_closedBall_covering_ae μ
    (fun x ↦ {r | Disjoint (sphere x r) K}) K (fun x _ ↦ hrad x) R hR
  -- The measure sees every point of `K`, so the balls cover all of `K`.
  have hcov : K ⊆ ⋃ x ∈ t, ball x (r x) := by
    intro y hy
    have h1 : y ∈ ⋃ x ∈ t, closedBall x (r x) := by
      by_contra hyn
      refine one_ne_zero (nonpos_iff_eq_zero.1 (hμ ▸ ?_ : (1 : ℝ≥0∞) ≤ 0))
      calc (1 : ℝ≥0∞) = Measure.dirac y {y} := by simp
        _ ≤ μ {y} := Measure.le_iff'.1
          (Measure.le_sum (fun x : K ↦ Measure.dirac (x : X)) ⟨y, hy⟩) _
        _ ≤ μ (K \ ⋃ x ∈ t, closedBall x (r x)) := measure_mono (singleton_subset_iff.2 ⟨hy, hyn⟩)
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 h1
    refine mem_iUnion₂.2 ⟨x, hx, (mem_closedBall.1 hyx).lt_of_ne fun h ↦ ?_⟩
    exact disjoint_left.1 (hr x hx).1 (mem_sphere.2 h) hy
  obtain ⟨b, hbt, hb⟩ := hKc.elim_finite_subcover_image (b := t) (fun x _ ↦ isOpen_ball) hcov
  refine ⟨hb.1.toFinset, r, by simpa using hbt.trans htK, fun x hx ↦ ?_, ?_, ?_⟩
  · exact (hr x (hbt (by simpa using hx))).2
  · simpa using hdisj.subset hbt
  · simpa using hb.2

end TauCeti
