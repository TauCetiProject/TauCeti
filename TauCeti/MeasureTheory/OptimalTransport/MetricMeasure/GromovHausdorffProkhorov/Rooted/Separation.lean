/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Distance
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Separation

/-!
# Separation of the rooted Gromov–Hausdorff–Prokhorov distance

Two compact rooted measured spaces are at rooted Gromov–Hausdorff–Prokhorov distance zero exactly
when an isometry of one whole carrier onto the other pushes the first measure to the second and
sends the first root to the second. Open sets are assumed measurable on the first space, the second
space is Borel, and the first measure is finite. The roots need not lie in the supports of the
measures.

Couplings of rooted cost tending to zero have costs tending to zero and match the roots in the
limit, so the statement follows from
`TauCeti.exists_measurePreserving_isometryEquiv_of_tendsto_ghpCost`.

## Main result

* `TauCeti.rootedGHPEDist_eq_zero_iff`: separation of the rooted distance.

## References

* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper no. 14;
  read in arXiv:1202.5464v1, Lemma 4.3, pp. 8–9, which is stated there for rooted spaces.
* random-trees-lean v1.0.1, `BGW/MetricMeasure/RootedGHPSeparation.lean`,
  `rootedGHPDistance_eq_zero_iff_measured_isometry`, for the same statement in its representation.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace TauCeti

/-- **Separation.** Let `X` and `Y` be compact metric spaces, with open sets measurable on `X`,
with `Y` Borel and `μ` finite. The rooted spaces `(X, x₀, μ)` and `(Y, y₀, ν)` are at rooted
Gromov–Hausdorff–Prokhorov distance zero exactly when some isometry of `X` onto `Y` pushes `μ` to
`ν` and sends `x₀` to `y₀`. -/
theorem rootedGHPEDist_eq_zero_iff {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ]
    {x₀ : X} {y₀ : Y} :
    rootedGHPEDist μ ν x₀ y₀ = 0 ↔ ∃ e : X ≃ᵢ Y, MeasurePreserving e μ ν ∧ e x₀ = y₀ := by
  constructor
  · intro h
    obtain ⟨ε, -, hεpos, hε⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ≥0∞)
    choose f hf hlt using fun n ↦ rootedGHPEDist_lt_iff.1 (h.trans_lt (hεpos n).1)
    have hcost : Tendsto (fun n ↦ ghpCost (hf n) μ ν) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _ ↦ zero_le)
        fun n ↦ le_add_self.trans (hlt n).le
    have hroot : Tendsto (fun n ↦ f n x₀ y₀) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _ ↦ zero_le)
        fun n ↦ le_self_add.trans (hlt n).le
    obtain ⟨e, he, hmatch⟩ := exists_measurePreserving_isometryEquiv_of_tendsto_ghpCost hf hcost
    exact ⟨e, he, hmatch x₀ y₀ hroot⟩
  · rintro ⟨e, he, rfl⟩
    exact e.rootedGHPEDist_eq_zero he x₀

end TauCeti
