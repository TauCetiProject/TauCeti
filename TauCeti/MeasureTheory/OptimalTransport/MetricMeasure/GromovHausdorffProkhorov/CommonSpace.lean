/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Space

import TauCeti.MeasureTheory.Measure.LevyProkhorovMetric
import TauCeti.MeasureTheory.Measure.LevyProkhorovMetric.Separable
import TauCeti.Topology.EMetricSpace.MetricCoupling.Sigma
import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Gromov–Hausdorff–Prokhorov convergence in one common space

The Gromov–Hausdorff–Prokhorov distance `TauCeti.ghpEDist` compares two spaces in a common space
that depends on the pair. For a sequence of metric probability spaces `(X n, μ n)` and a separable
limit `(Y, ν)`, one common space suffices: `ghpEDist (μ n) ν → 0` exactly when all the spaces embed
isometrically in one metric space in which the images of the carriers `X n` converge to the image of
`Y` in Hausdorff edistance and the images of the measures converge weakly
(`TauCeti.tendsto_ghpEDist_zero_iff_exists_isometry`). For compact spaces the common space can be
taken compact (`TauCeti.tendsto_ghpEDist_zero_iff`).

Convergence in the common space can thus be studied with the usual tools: portmanteau theorems for
the measures, and, when it is compact, Prokhorov's theorem, since probability measures on a compact
metric space are tight.

The construction glues all the spaces `X n` to `Y` at once along metric couplings of cost tending to
`0` (`Filter.Tendsto.exists_isMetricCoupling_tendsto_ghpCost`,
`TauCeti.IsMetricCoupling.exists_compactSpace_isometry_ghpCost_eq`). Conversely, convergence in any
common space, separable or not, gives convergence of the distances
(`TauCeti.tendsto_ghpEDist_zero_of_isometry`).

For the metric space `TauCeti.GHPSpace` of classes, the result is
`TauCeti.tendsto_toGHPSpace_iff`: a sequence of classes converges exactly when the spaces embed in
one compact space in this way.

## References

* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper
  no. 14; read in arXiv:1202.5464v1, Lemma 4.1, pp. 6–7, for the reduction of common spaces to
  metrics on the disjoint union of two spaces.
-/

public section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

universe u v w

namespace TauCeti

/-- **Convergence in a common space implies Gromov–Hausdorff–Prokhorov convergence.** Let the spaces
`X i` and a separable space `Y` embed isometrically, by a.e.-measurable maps, in a space `W` whose
open sets are measurable. If the images of the carriers converge in Hausdorff edistance and the
images of the probability measures converge weakly, then the Gromov–Hausdorff–Prokhorov distance of
`μ i` and `ν` tends to `0`. -/
theorem tendsto_ghpEDist_zero_of_isometry {ι : Type*} {l : Filter ι} {X : ι → Type*} {Y W : Type*}
    [∀ i, PseudoEMetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [PseudoEMetricSpace Y] [TopologicalSpace.SeparableSpace Y] [MeasurableSpace Y]
    [PseudoMetricSpace W] [MeasurableSpace W] [OpensMeasurableSpace W]
    {μ : ∀ i, ProbabilityMeasure (X i)} {ν : ProbabilityMeasure Y} {φ : ∀ i, X i → W} {ψ : Y → W}
    (hφ : ∀ i, Isometry (φ i)) (hψ : Isometry ψ)
    (hφm : ∀ i, AEMeasurable (φ i) (μ i : Measure (X i))) (hψm : AEMeasurable ψ (ν : Measure Y))
    (hH : Tendsto (fun i ↦ hausdorffEDist (range (φ i)) (range ψ)) l (𝓝 0))
    (hμ : Tendsto (fun i ↦ (μ i).map (φ i)) l (𝓝 (ν.map ψ))) :
    Tendsto (fun i ↦ ghpEDist (μ i : Measure (X i)) (ν : Measure Y)) l (𝓝 0) := by
  have hsum := hH.add (hψ.continuous.tendsto_map_iff_tendsto_levyProkhorovEDist.1 hμ)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    fun i ↦ ?_
  simpa only [ProbabilityMeasure.toMeasure_map] using
    ghpEDist_le_of_isometry (hφ i) hψ (hφm i) hψm

/-- **Couplings realizing Gromov–Hausdorff–Prokhorov convergence.** If the distance of `μ n` and `ν`
tends to `0`, there are metric couplings of the spaces `X n` and `Y` whose costs tend to
`0` and whose cross distances are all finite, including at the indices where the distance is
infinite. -/
theorem _root_.Filter.Tendsto.exists_isMetricCoupling_tendsto_ghpCost {X : ℕ → Type*} {Y : Type*}
    [∀ n, PseudoMetricSpace (X n)] [∀ n, MeasurableSpace (X n)]
    [PseudoMetricSpace Y] [MeasurableSpace Y] {μ : ∀ n, Measure (X n)} {ν : Measure Y}
    (h : Tendsto (fun n ↦ ghpEDist (μ n) ν) atTop (𝓝 0)) :
    ∃ (f : ∀ n, X n → Y → ℝ≥0∞) (hf : ∀ n, IsMetricCoupling (f n)), (∀ n x y, f n x y ≠ ∞) ∧
      Tendsto (fun n ↦ ghpCost (hf n) (μ n) ν) atTop (𝓝 0) := by
  have hex (n : ℕ) : ∃ (f : X n → Y → ℝ≥0∞) (hf : IsMetricCoupling f), (∀ x y, f x y ≠ ∞) ∧
      (ghpEDist (μ n) ν ≠ ∞ → ghpCost hf (μ n) ν ≤ ghpEDist (μ n) ν + (n : ℝ≥0∞)⁻¹) := by
    by_cases hn : ghpEDist (μ n) ν = ∞
    · rcases isEmpty_or_nonempty (X n) with _ | ⟨⟨x₀⟩⟩
      · exact ⟨_, isMetricCoupling_top, fun x ↦ isEmptyElim x, absurd hn⟩
      rcases isEmpty_or_nonempty Y with _ | ⟨⟨y₀⟩⟩
      · exact ⟨_, isMetricCoupling_top, fun _ y ↦ isEmptyElim y, absurd hn⟩
      exact ⟨_, isMetricCoupling_edist_add_edist x₀ y₀, fun x y ↦ by finiteness, absurd hn⟩
    · obtain ⟨f, hf, hlt⟩ := ghpEDist_lt_iff.1
        (ENNReal.lt_add_right hn (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n)))
      exact ⟨f, hf, hf.ne_top_of_ghpCost_ne_top hlt.ne_top, fun _ ↦ hlt.le⟩
  choose f hf hfin hcost using hex
  refine ⟨f, hf, hfin, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using h.add ENNReal.tendsto_inv_nat_nhds_zero)
    (.of_forall fun _ ↦ zero_le) ?_⟩
  filter_upwards [h.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with n hn using hcost n hn.ne

/-- For maps of the `X i` and of `Y` to one space, if the Hausdorff edistance of the images of the
carriers plus the Lévy–Prokhorov edistance of the images of the measures tends to `0`, then the
images of the carriers converge in Hausdorff edistance and the images of the measures converge
weakly. -/
private theorem tendsto_hausdorffEDist_and_tendsto_map_of_tendsto_add {ι : Type*} {l : Filter ι}
    {X : ι → Type*} {Y W : Type*} [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y]
    [PseudoMetricSpace W] [MeasurableSpace W] [OpensMeasurableSpace W]
    {μ : ∀ i, ProbabilityMeasure (X i)} {ν : ProbabilityMeasure Y} {φ : ∀ i, X i → W} {ψ : Y → W}
    (h : Tendsto (fun i ↦ hausdorffEDist (range (φ i)) (range ψ) + levyProkhorovEDist
      ((μ i : Measure (X i)).map (φ i)) ((ν : Measure Y).map ψ)) l (𝓝 0)) :
    Tendsto (fun i ↦ hausdorffEDist (range (φ i)) (range ψ)) l (𝓝 0) ∧
      Tendsto (fun i ↦ (μ i).map (φ i)) l (𝓝 (ν.map ψ)) := by
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun _ ↦ le_self_add, .of_tendsto_levyProkhorovEDist ?_⟩
  simpa only [ProbabilityMeasure.toMeasure_map] using
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
      fun _ ↦ le_add_self

/-- **Gromov–Hausdorff–Prokhorov convergence takes place in one metric space.** Let `(X n, μ n)` and
`(Y, ν)` be metric probability spaces whose open sets are measurable, with `Y` separable; none of
them need be bounded. The Gromov–Hausdorff–Prokhorov distance of `μ n` and `ν` tends to `0` if and
only if some metric space contains isometric copies of all the `X n` and of `Y` such that the copies
of the `X n` converge to that of `Y` in Hausdorff edistance and the images of the `μ n` converge
weakly to the image of `ν`. For compact spaces the common space can be taken compact: see
`TauCeti.tendsto_ghpEDist_zero_iff`. -/
theorem tendsto_ghpEDist_zero_iff_exists_isometry {X : ℕ → Type u} {Y : Type v}
    [∀ n, PseudoMetricSpace (X n)] [∀ n, MeasurableSpace (X n)] [∀ n, OpensMeasurableSpace (X n)]
    [PseudoMetricSpace Y] [TopologicalSpace.SeparableSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {μ : ∀ n, ProbabilityMeasure (X n)} {ν : ProbabilityMeasure Y} :
    Tendsto (fun n ↦ ghpEDist (μ n : Measure (X n)) (ν : Measure Y)) atTop (𝓝 0) ↔
      ∃ (W : Type (max u v)) (_ : MetricSpace W) (_ : MeasurableSpace W) (_ : BorelSpace W)
        (φ : ∀ n, X n → W) (ψ : Y → W), (∀ n, Isometry (φ n)) ∧ Isometry ψ ∧
        Tendsto (fun n ↦ hausdorffEDist (range (φ n)) (range ψ)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ (μ n).map (φ n)) atTop (𝓝 (ν.map ψ)) := by
  have hY : Nonempty Y := nonempty_of_isProbabilityMeasure (ν : Measure Y)
  constructor
  · intro h
    obtain ⟨f, hf, hfin, hcost⟩ := h.exists_isMetricCoupling_tendsto_ghpCost
    obtain ⟨W, _, φ, ψ, hφ, hψ, hφψ, -⟩ := IsMetricCoupling.exists_isometry hf
      fun n x ↦ hY.elim fun y ↦ ⟨y, hfin n x y⟩
    borelize W
    obtain rfl : (fun n x y ↦ edist (φ n x) (ψ y)) = f := funext₃ hφψ
    simp only [ghpCost_of_isometry (hφ _) hψ (hφ _).continuous.aemeasurable
      hψ.continuous.aemeasurable] at hcost
    exact ⟨W, inferInstance, inferInstance, inferInstance, φ, ψ, hφ, hψ,
      tendsto_hausdorffEDist_and_tendsto_map_of_tendsto_add hcost⟩
  · rintro ⟨W, _, _, _, φ, ψ, hφ, hψ, hH, hμ⟩
    exact tendsto_ghpEDist_zero_of_isometry hφ hψ (fun n ↦ (hφ n).continuous.aemeasurable)
      hψ.continuous.aemeasurable hH hμ

/-- **One compact space for a family of couplings of vanishing cost.** Let `f i` be metric couplings
of compact spaces `X i` with one compact space `Y`, such that every point of `X i` is at finite
distance from some point of `Y` and the Gromov–Hausdorff–Prokhorov costs tend to `0` along the
cofinite filter. Then some compact metric space, with its Borel σ-algebra, contains isometric copies
of `Y` and of all the `X i` with the cross distances `f i`, and the cost of every `f i` is the
Hausdorff edistance of the copies plus the Lévy–Prokhorov edistance of the images of the
measures. -/
theorem IsMetricCoupling.exists_compactSpace_isometry_ghpCost_eq {ι : Type w} {X : ι → Type u}
    {Y : Type v} [∀ i, PseudoEMetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)] [PseudoMetricSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : ∀ i, X i → Y → ℝ≥0∞} (hf : ∀ i, IsMetricCoupling (f i)) {μ : ∀ i, Measure (X i)}
    {ν : Measure Y} (hfin : ∀ i x, ∃ y, f i x y ≠ ∞)
    (hlim : Tendsto (fun i ↦ ghpCost (hf i) (μ i) ν) cofinite (𝓝 0)) :
    ∃ (W : Type (max w u v)) (_ : MetricSpace W) (_ : CompactSpace W) (_ : MeasurableSpace W)
      (_ : BorelSpace W) (φ : ∀ i, X i → W) (ψ : Y → W), (∀ i, Isometry (φ i)) ∧ Isometry ψ ∧
      (∀ i x y, edist (φ i x) (ψ y) = f i x y) ∧ ∀ i, hausdorffEDist (range (φ i)) (range ψ) +
        levyProkhorovEDist ((μ i).map (φ i)) (ν.map ψ) = ghpCost (hf i) (μ i) ν := by
  have hle (i : ι) : ⨆ x, ⨅ y, f i x y ≤ ghpCost (hf i) (μ i) ν := by
    rw [ghpCost_def, (hf i).hausdorffEDist_range_inl_inr]
    exact (le_max_left _ _).trans le_self_add
  obtain ⟨W, _, _, φ, ψ, hφ, hψ, hφψ⟩ := exists_compactSpace_isometry hf hfin
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) hle)
  let _ : MeasurableSpace W := borel W
  have _ : BorelSpace W := ⟨rfl⟩
  refine ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, φ, ψ, hφ, hψ, hφψ,
    fun i ↦ ?_⟩
  rw [← ghpCost_of_isometry (hφ i) hψ (hφ i).continuous.aemeasurable hψ.continuous.aemeasurable]
  congr 1
  exact funext₂ (hφψ i)

/-- **Gromov–Hausdorff–Prokhorov convergence takes place in one compact space.** For compact metric
probability spaces `(X n, μ n)` and `(Y, ν)`, the Gromov–Hausdorff–Prokhorov distance of `μ n` and
`ν` tends to `0` if and only if some compact metric space contains isometric copies of all the
`X n` and of `Y` such that the copies of the `X n` converge to that of `Y` in Hausdorff distance and
the images of the `μ n` converge weakly to the image of `ν`. -/
theorem tendsto_ghpEDist_zero_iff {X : ℕ → Type u} {Y : Type v} [∀ n, PseudoMetricSpace (X n)]
    [∀ n, CompactSpace (X n)] [∀ n, MeasurableSpace (X n)]
    [∀ n, OpensMeasurableSpace (X n)] [PseudoMetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : ∀ n, ProbabilityMeasure (X n)} {ν : ProbabilityMeasure Y} :
    Tendsto (fun n ↦ ghpEDist (μ n : Measure (X n)) (ν : Measure Y)) atTop (𝓝 0) ↔
      ∃ (W : Type (max u v)) (_ : MetricSpace W) (_ : CompactSpace W) (_ : MeasurableSpace W)
        (_ : BorelSpace W) (φ : ∀ n, X n → W) (ψ : Y → W), (∀ n, Isometry (φ n)) ∧ Isometry ψ ∧
        Tendsto (fun n ↦ hausdorffDist (range (φ n)) (range ψ)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ (μ n).map (φ n)) atTop (𝓝 (ν.map ψ)) := by
  have hX (n : ℕ) : Nonempty (X n) := nonempty_of_isProbabilityMeasure (μ n : Measure (X n))
  have hY : Nonempty Y := nonempty_of_isProbabilityMeasure (ν : Measure Y)
  have hfin {W : Type (max u v)} [MetricSpace W] {φ : ∀ n, X n → W} {ψ : Y → W}
      (hφ : ∀ n, Isometry (φ n)) (hψ : Isometry ψ) (n : ℕ) :
      hausdorffEDist (range (φ n)) (range ψ) ≠ ∞ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (range_nonempty _) (range_nonempty _)
      (isCompact_range (hφ n).continuous).isBounded (isCompact_range hψ.continuous).isBounded
  constructor
  · intro h
    obtain ⟨f, hf, hffin, hcost⟩ := h.exists_isMetricCoupling_tendsto_ghpCost
    -- Glue all the spaces `X n` to `Y` along these couplings.
    obtain ⟨W, _, _, _, _, φ, ψ, hφ, hψ, -, hcostW⟩ :=
      IsMetricCoupling.exists_compactSpace_isometry_ghpCost_eq hf
        (fun n x ↦ hY.elim fun y ↦ ⟨y, hffin n x y⟩) (Nat.cofinite_eq_atTop ▸ hcost)
    simp only [← hcostW] at hcost
    obtain ⟨hH, hμ⟩ := tendsto_hausdorffEDist_and_tendsto_map_of_tendsto_add hcost
    exact ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, φ, ψ, hφ, hψ,
      (tendsto_hausdorffDist_zero_iff (hfin hφ hψ)).2 hH, hμ⟩
  · rintro ⟨W, _, _, _, _, φ, ψ, hφ, hψ, hH, hμ⟩
    exact tendsto_ghpEDist_zero_of_isometry hφ hψ (fun n ↦ (hφ n).continuous.aemeasurable)
      hψ.continuous.aemeasurable ((tendsto_hausdorffDist_zero_iff (hfin hφ hψ)).1 hH) hμ

/-- **Convergence in the Gromov–Hausdorff–Prokhorov space takes place in one compact space.** The
classes of the compact metric probability spaces `(X n, μ n)` converge to the class of `(Y, ν)` if
and only if some compact metric space contains isometric copies of all the `X n` and of `Y` such
that the copies of the `X n` converge to that of `Y` in Hausdorff distance and the images of the
`μ n` converge weakly to the image of `ν`. -/
theorem tendsto_toGHPSpace_iff {X : ℕ → Type u} {Y : Type v} [∀ n, MetricSpace (X n)]
    [∀ n, CompactSpace (X n)] [∀ n, Nonempty (X n)] [∀ n, MeasurableSpace (X n)]
    [∀ n, BorelSpace (X n)] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] [MeasurableSpace Y]
    [BorelSpace Y] {μ : ∀ n, ProbabilityMeasure (X n)} {ν : ProbabilityMeasure Y} :
    Tendsto (fun n ↦ toGHPSpace (X n) (μ n)) atTop (𝓝 (toGHPSpace Y ν)) ↔
      ∃ (W : Type (max u v)) (_ : MetricSpace W) (_ : CompactSpace W) (_ : MeasurableSpace W)
        (_ : BorelSpace W) (φ : ∀ n, X n → W) (ψ : Y → W), (∀ n, Isometry (φ n)) ∧ Isometry ψ ∧
        Tendsto (fun n ↦ hausdorffDist (range (φ n)) (range ψ)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ (μ n).map (φ n)) atTop (𝓝 (ν.map ψ)) := by
  rw [tendsto_iff_edist_tendsto_0]
  simp only [ProbabilityMeasure.edist_toGHPSpace]
  exact tendsto_ghpEDist_zero_iff

end TauCeti
