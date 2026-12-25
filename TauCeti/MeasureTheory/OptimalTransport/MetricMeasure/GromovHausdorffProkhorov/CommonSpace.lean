/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Space

import TauCeti.MeasureTheory.Measure.LevyProkhorovMetric
import TauCeti.Topology.EMetricSpace.MetricCoupling.Sigma
import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Gromov–Hausdorff–Prokhorov convergence in one compact space

The Gromov–Hausdorff–Prokhorov distance `TauCeti.ghpEDist` compares two spaces in a common space
that depends on the pair. For a sequence of compact metric probability spaces `(X n, μ n)` and a
limit `(Y, ν)`, one common space suffices: `ghpEDist (μ n) ν → 0` exactly when all the spaces embed
isometrically in one compact metric space in which the images of the carriers `X n` converge to the
image of `Y` in Hausdorff distance and the images of the measures converge weakly
(`TauCeti.tendsto_ghpEDist_zero_iff`).

Convergence in the common space can thus be studied with the usual tools: portmanteau theorems for
the measures, and Prokhorov's theorem, since probability measures on a compact metric space are
tight.

The construction glues all the spaces `X n` to `Y` at once along metric couplings of cost tending to
`0` (`TauCeti.IsMetricCoupling.exists_compactSpace_isometry_ghpCost_eq`). Conversely, convergence
in any separable common space, compact or not, gives convergence of the distances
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

/-- **Convergence in a common space implies Gromov–Hausdorff–Prokhorov convergence.** If the spaces
`X i` and `Y` embed isometrically, by a.e.-measurable maps, in a separable space `W` whose open sets
are measurable, the images of the carriers converge in Hausdorff edistance and the images of the
probability measures converge weakly, then the Gromov–Hausdorff–Prokhorov distance of `μ i` and `ν`
tends to `0`. -/
theorem tendsto_ghpEDist_zero_of_isometry {ι : Type*} {l : Filter ι} {X : ι → Type*} {Y W : Type*}
    [∀ i, PseudoEMetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [PseudoEMetricSpace Y] [MeasurableSpace Y]
    [PseudoMetricSpace W] [TopologicalSpace.SeparableSpace W] [MeasurableSpace W]
    [OpensMeasurableSpace W]
    {μ : ∀ i, ProbabilityMeasure (X i)} {ν : ProbabilityMeasure Y} {φ : ∀ i, X i → W} {ψ : Y → W}
    (hφ : ∀ i, Isometry (φ i)) (hψ : Isometry ψ)
    (hφm : ∀ i, AEMeasurable (φ i) (μ i : Measure (X i))) (hψm : AEMeasurable ψ (ν : Measure Y))
    (hH : Tendsto (fun i ↦ hausdorffEDist (range (φ i)) (range ψ)) l (𝓝 0))
    (hμ : Tendsto (fun i ↦ (μ i).map (φ i)) l (𝓝 (ν.map ψ))) :
    Tendsto (fun i ↦ ghpEDist (μ i : Measure (X i)) (ν : Measure Y)) l (𝓝 0) := by
  have hsum := hH.add (ProbabilityMeasure.tendsto_iff_tendsto_levyProkhorovEDist.1 hμ)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    fun i ↦ ?_
  simpa only [ProbabilityMeasure.toMeasure_map] using
    ghpEDist_le_of_isometry (hφ i) hψ (hφm i) hψm

/-- **One compact space for a family of couplings of vanishing cost.** Let `f i` be metric couplings
of compact spaces `X i` with one compact space `Y`, of finite Gromov–Hausdorff–Prokhorov
costs tending to `0` along the cofinite filter. Then some compact metric space, with its Borel
σ-algebra, contains isometric copies of `Y` and of all the `X i` with the cross distances `f i`, and
the cost of every `f i` is the Hausdorff edistance of the copies plus the Lévy–Prokhorov edistance
of the images of the measures. -/
theorem IsMetricCoupling.exists_compactSpace_isometry_ghpCost_eq {ι : Type w} {X : ι → Type u}
    {Y : Type v} [∀ i, PseudoEMetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)] [PseudoMetricSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : ∀ i, X i → Y → ℝ≥0∞} (hf : ∀ i, IsMetricCoupling (f i)) {μ : ∀ i, Measure (X i)}
    {ν : Measure Y} (hfin : ∀ i, ghpCost (hf i) (μ i) ν ≠ ∞)
    (hlim : Tendsto (fun i ↦ ghpCost (hf i) (μ i) ν) cofinite (𝓝 0)) :
    ∃ (W : Type (max w u v)) (_ : MetricSpace W) (_ : CompactSpace W) (_ : MeasurableSpace W)
      (_ : BorelSpace W) (φ : ∀ i, X i → W) (ψ : Y → W), (∀ i, Isometry (φ i)) ∧ Isometry ψ ∧
      (∀ i x y, edist (φ i x) (ψ y) = f i x y) ∧ ∀ i, hausdorffEDist (range (φ i)) (range ψ) +
        levyProkhorovEDist ((μ i).map (φ i)) (ν.map ψ) = ghpCost (hf i) (μ i) ν := by
  have hle (i : ι) : ⨆ x, ⨅ y, f i x y ≤ ghpCost (hf i) (μ i) ν := by
    rw [ghpCost_def, (hf i).hausdorffEDist_range_inl_inr]
    exact (le_max_left _ _).trans le_self_add
  obtain ⟨W, _, _, φ, ψ, hφ, hψ, hφψ⟩ := exists_compactSpace_isometry hf
    (fun i x ↦ (iInf_lt_iff.1 (((le_iSup (fun x ↦ ⨅ y, f i x y) x).trans (hle i)).trans_lt
      (hfin i).lt_top)).imp fun _ ↦ LT.lt.ne)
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
    -- Choose metric couplings whose costs `c n` tend to `0`.
    have hne (n : ℕ) : ghpEDist (μ n : Measure (X n)) (ν : Measure Y) ≠ ∞ :=
      ghpEDist_ne_top (by simp)
    choose f hf hcost using fun n : ℕ ↦ ghpEDist_lt_iff.1
      (ENNReal.lt_add_right (hne n) (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n)))
    have hc : Tendsto (fun n ↦ ghpCost (hf n) (μ n : Measure (X n)) (ν : Measure Y)) atTop
        (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun _ ↦ zero_le) fun n ↦ (hcost n).le
      simpa only [add_zero] using h.add ENNReal.tendsto_inv_nat_nhds_zero
    -- Glue all the spaces `X n` to `Y` along these couplings.
    obtain ⟨W, _, _, _, _, φ, ψ, hφ, hψ, -, hcostW⟩ :=
      IsMetricCoupling.exists_compactSpace_isometry_ghpCost_eq hf (fun n ↦ (hcost n).ne_top)
        (Nat.cofinite_eq_atTop ▸ hc)
    simp only [← hcostW] at hc
    refine ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, φ, ψ, hφ, hψ, ?_, ?_⟩
    · exact (tendsto_hausdorffDist_zero_iff (hfin hφ hψ)).2
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ ↦ zero_le)
          fun _ ↦ le_self_add)
    · rw [ProbabilityMeasure.tendsto_iff_tendsto_levyProkhorovEDist]
      simpa only [ProbabilityMeasure.toMeasure_map] using
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ ↦ zero_le)
          fun _ ↦ le_add_self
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
