/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.DistribChar
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Powers of the modulus as densities on the units

Let `A` be a locally compact ring and `|c|` the modulus of a unit `c`, the factor
`MeasureTheory.distribHaarChar A c` by which multiplication by `c` scales additive Haar measure. For
a measure `μ = dc` on `A`, this file defines the measure `|c|^d dc` on the units of `A`, the
pullback of `μ` to the units with density `|c|^d`.

The modulus is defined for units only, so this is a measure on `Aˣ` and no value is chosen at the
non-units. When almost every element of `A` is a unit, the pullback loses nothing
(`Units.map_val_comap_val_of_ae_isUnit`).

## Main definitions

* `MeasureTheory.Measure.unitsModulusMeasure μ d`: the measure `|c|^d dc` on the units, for
  `μ = dc`.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Measure

variable {A : Type*} [Ring A] [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]
  [MeasurableSpace A]

/-- The measure `|c|^d dc` on the units of `A`, for a measure `μ = dc` on `A`: the pullback of `μ`
to the units, with density the power `d` of the modulus `|c| = distribHaarChar A c`. -/
noncomputable def unitsModulusMeasure (μ : Measure A) (d : ℕ) : Measure Aˣ :=
  (μ.comap Units.val).withDensity fun c ↦ (distribHaarChar A c : ℝ≥0∞) ^ d

/-- Unfolding lemma for `MeasureTheory.Measure.unitsModulusMeasure`. -/
theorem unitsModulusMeasure_def (μ : Measure A) (d : ℕ) : μ.unitsModulusMeasure d =
    (μ.comap Units.val).withDensity fun c ↦ (distribHaarChar A c : ℝ≥0∞) ^ d := (rfl)

/-- The measure `|c|^d dc` is s-finite when `dc` is. -/
instance sFinite_unitsModulusMeasure (μ : Measure A) [SFinite μ] (d : ℕ) :
    SFinite (μ.unitsModulusMeasure d) := by
  unfold unitsModulusMeasure
  infer_instance

end MeasureTheory.Measure
