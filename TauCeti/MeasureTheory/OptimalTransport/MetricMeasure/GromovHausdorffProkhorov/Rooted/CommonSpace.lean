/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Space

import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.CommonSpace
import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Rooted Gromov–Hausdorff–Prokhorov convergence in one compact space

For a sequence of rooted compact metric probability spaces `(X n, x n, μ n)` and a limit
`(Y, y, ν)`, all with measurable open sets, the rooted distance `TauCeti.rootedGHPEDist` tends to
`0` exactly when all the spaces embed isometrically in one compact metric space in which the images
of the carriers `X n` converge to the image of `Y` in Hausdorff distance, the images of the roots
`x n` converge to the image of `y`, and the images of the measures converge weakly.

One common space must serve the carriers, the roots and the measures at once. Convergence without
roots does not suffice: for instance `[0, 1]` with Lebesgue measure, rooted at `1`, is a constant
sequence that does not converge to the same space rooted at `1 / 2`.

## Main results

* `TauCeti.tendsto_rootedGHPEDist_zero_of_isometry`: convergence in a separable common space,
  compact or not, gives convergence of the rooted distances.
* `TauCeti.tendsto_rootedGHPEDist_zero_iff`: rooted convergence of compact spaces takes place in one
  compact space.
* `TauCeti.tendsto_toRootedGHPSpace_iff`: for compact metric spaces with their Borel σ-algebras,
  the same criterion for convergence of classes in the metric space `TauCeti.RootedGHPSpace`.

The versions without roots are `TauCeti.tendsto_ghpEDist_zero_of_isometry`,
`TauCeti.tendsto_ghpEDist_zero_iff` and `TauCeti.tendsto_toGHPSpace_iff`.

## References

* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper
  no. 14; read in arXiv:1202.5464v1, Lemma 4.1, pp. 6–7, for the reduction of common spaces to
  metrics on the disjoint union of two rooted spaces.
-/

public section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

universe u v

namespace TauCeti

/-- **Convergence in a common space implies rooted Gromov–Hausdorff–Prokhorov convergence.** Suppose
that the spaces `X i` and `Y` embed isometrically, by a.e.-measurable maps, in a separable space `W`
whose open sets are measurable. If the images of the carriers converge in Hausdorff edistance, the
images of the roots converge, and the images of the probability measures converge weakly, then the
rooted Gromov–Hausdorff–Prokhorov distance of `(X i, x i, μ i)` and `(Y, y, ν)` tends to `0`. -/
theorem tendsto_rootedGHPEDist_zero_of_isometry {ι : Type*} {l : Filter ι} {X : ι → Type*}
    {Y W : Type*} [∀ i, PseudoEMetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [PseudoEMetricSpace Y] [MeasurableSpace Y]
    [PseudoMetricSpace W] [TopologicalSpace.SeparableSpace W] [MeasurableSpace W]
    [OpensMeasurableSpace W] {μ : ∀ i, ProbabilityMeasure (X i)} {ν : ProbabilityMeasure Y}
    {x : ∀ i, X i} {y : Y} {φ : ∀ i, X i → W} {ψ : Y → W}
    (hφ : ∀ i, Isometry (φ i)) (hψ : Isometry ψ)
    (hφm : ∀ i, AEMeasurable (φ i) (μ i : Measure (X i))) (hψm : AEMeasurable ψ (ν : Measure Y))
    (hH : Tendsto (fun i ↦ hausdorffEDist (range (φ i)) (range ψ)) l (𝓝 0))
    (hx : Tendsto (fun i ↦ φ i (x i)) l (𝓝 (ψ y)))
    (hμ : Tendsto (fun i ↦ (μ i).map (φ i)) l (𝓝 (ν.map ψ))) :
    Tendsto (fun i ↦ rootedGHPEDist (μ i : Measure (X i)) (ν : Measure Y) (x i) y) l (𝓝 0) := by
  have hsum := (tendsto_iff_edist_tendsto_0.1 hx).add
    (hH.add (ProbabilityMeasure.tendsto_iff_tendsto_levyProkhorovEDist.1 hμ))
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    fun i ↦ ?_
  simpa only [ProbabilityMeasure.toMeasure_map] using
    rootedGHPEDist_le_of_isometry (hφ i) hψ (hφm i) hψm (x i) y

/-- **Rooted Gromov–Hausdorff–Prokhorov convergence takes place in one compact space.** For rooted
compact metric probability spaces `(X n, x n, μ n)` and `(Y, y, ν)` whose open sets are measurable,
the rooted distance tends to `0` if and only if some compact metric space, with its Borel σ-algebra,
contains isometric copies of all the `X n` and of `Y` such that the copies of the `X n` converge to
that of `Y` in Hausdorff distance, the images of the roots `x n` converge to the image of `y`, and
the images of the `μ n` converge weakly to the image of `ν`. -/
theorem tendsto_rootedGHPEDist_zero_iff {X : ℕ → Type u} {Y : Type v}
    [∀ n, PseudoMetricSpace (X n)] [∀ n, CompactSpace (X n)] [∀ n, MeasurableSpace (X n)]
    [∀ n, OpensMeasurableSpace (X n)] [PseudoMetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : ∀ n, ProbabilityMeasure (X n)} {ν : ProbabilityMeasure Y} {x : ∀ n, X n} {y : Y} :
    Tendsto (fun n ↦ rootedGHPEDist (μ n : Measure (X n)) (ν : Measure Y) (x n) y) atTop (𝓝 0) ↔
      ∃ (W : Type (max u v)) (_ : MetricSpace W) (_ : CompactSpace W) (_ : MeasurableSpace W)
        (_ : BorelSpace W) (φ : ∀ n, X n → W) (ψ : Y → W), (∀ n, Isometry (φ n)) ∧ Isometry ψ ∧
        Tendsto (fun n ↦ hausdorffDist (range (φ n)) (range ψ)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ φ n (x n)) atTop (𝓝 (ψ y)) ∧
        Tendsto (fun n ↦ (μ n).map (φ n)) atTop (𝓝 (ν.map ψ)) := by
  have hfin {W : Type (max u v)} [MetricSpace W] {φ : ∀ n, X n → W} {ψ : Y → W}
      (hφ : ∀ n, Isometry (φ n)) (hψ : Isometry ψ) (n : ℕ) :
      hausdorffEDist (range (φ n)) (range ψ) ≠ ∞ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨_, mem_range_self (x n)⟩ ⟨_, mem_range_self y⟩
      (isCompact_range (hφ n).continuous).isBounded (isCompact_range hψ.continuous).isBounded
  constructor
  · intro h
    -- Choose metric couplings whose rooted costs tend to `0`.
    have hne (n : ℕ) : rootedGHPEDist (μ n : Measure (X n)) (ν : Measure Y) (x n) y ≠ ∞ :=
      rootedGHPEDist_ne_top (by simp) _ _
    choose f hf hcost using fun n : ℕ ↦ rootedGHPEDist_lt_iff.1
      (ENNReal.lt_add_right (hne n) (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n)))
    have hsq {g : ℕ → ℝ≥0∞} (hg : ∀ n, g n ≤ f n (x n) y +
        ghpCost (hf n) (μ n : Measure (X n)) (ν : Measure Y)) : Tendsto g atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun _ ↦ zero_le) fun n ↦ (hg n).trans (hcost n).le
      simpa only [add_zero] using h.add ENNReal.tendsto_inv_nat_nhds_zero
    -- Glue all the spaces `X n` to `Y` along these couplings.
    obtain ⟨W, _, _, _, _, φ, ψ, hφ, hψ, hφψ, hcostW⟩ :=
      IsMetricCoupling.exists_compactSpace_isometry_ghpCost_eq hf
        (fun n z ↦ ⟨y, (hf n).ne_top_of_ghpCost_ne_top (le_add_self.trans_lt (hcost n)).ne_top z y⟩)
        (Nat.cofinite_eq_atTop ▸ hsq fun _ ↦ le_add_self)
    simp only [← hcostW, ← hφψ] at hsq
    refine ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, φ, ψ, hφ, hψ,
      (tendsto_hausdorffDist_zero_iff (hfin hφ hψ)).2 (hsq fun _ ↦ le_self_add.trans le_add_self),
      tendsto_iff_edist_tendsto_0.2 (hsq fun _ ↦ le_self_add), ?_⟩
    rw [ProbabilityMeasure.tendsto_iff_tendsto_levyProkhorovEDist]
    simpa only [ProbabilityMeasure.toMeasure_map] using hsq fun _ ↦ le_add_self.trans le_add_self
  · rintro ⟨W, _, _, _, _, φ, ψ, hφ, hψ, hH, hx, hμ⟩
    exact tendsto_rootedGHPEDist_zero_of_isometry hφ hψ
      (fun n ↦ (hφ n).continuous.aemeasurable) hψ.continuous.aemeasurable
      ((tendsto_hausdorffDist_zero_iff (hfin hφ hψ)).1 hH) hx hμ

/-- **Convergence in the rooted Gromov–Hausdorff–Prokhorov space takes place in one compact space.**
The classes of the rooted compact metric probability spaces `(X n, x n, μ n)` converge to the class
of `(Y, y, ν)` if and only if some compact metric space, with its Borel σ-algebra, contains
isometric copies of all the `X n` and of `Y` such that the copies of the `X n` converge to that of
`Y` in Hausdorff distance, the images of the roots `x n` converge to the image of `y`, and the
images of the `μ n` converge weakly to the image of `ν`. -/
theorem tendsto_toRootedGHPSpace_iff {X : ℕ → Type u} {Y : Type v} [∀ n, MetricSpace (X n)]
    [∀ n, CompactSpace (X n)] [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {x : ∀ n, X n} {μ : ∀ n, ProbabilityMeasure (X n)} {y : Y} {ν : ProbabilityMeasure Y} :
    Tendsto (fun n ↦ toRootedGHPSpace (X n) (x n) (μ n)) atTop (𝓝 (toRootedGHPSpace Y y ν)) ↔
      ∃ (W : Type (max u v)) (_ : MetricSpace W) (_ : CompactSpace W) (_ : MeasurableSpace W)
        (_ : BorelSpace W) (φ : ∀ n, X n → W) (ψ : Y → W), (∀ n, Isometry (φ n)) ∧ Isometry ψ ∧
        Tendsto (fun n ↦ hausdorffDist (range (φ n)) (range ψ)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ φ n (x n)) atTop (𝓝 (ψ y)) ∧
        Tendsto (fun n ↦ (μ n).map (φ n)) atTop (𝓝 (ν.map ψ)) :=
  tendsto_toRootedGHPSpace_iff_tendsto_rootedGHPEDist.trans tendsto_rootedGHPEDist_zero_iff

end TauCeti
