/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.Prod

/-!
# The factor of a Haar measure on a product group

Let `G` and `A` be second countable locally compact groups, let `ν` be a Haar measure on `A`, and
let `μ` be a left invariant measure on `G × A` which is finite on compact sets, for instance a Haar
measure. By uniqueness of Haar measure there is exactly one measure `ρ` on `G` with `ρ × ν = μ`, and
`ρ` is a Haar measure if `μ` is. This file defines `ρ`, as
`MeasureTheory.Measure.haarFstFactor μ ν`.

## Main declarations

* `MeasureTheory.Measure.haarFstFactor`: the measure `ρ` on `G`.
* `MeasureTheory.Measure.haarFstFactor_prod`: `ρ × ν = μ`.
* `MeasureTheory.Measure.eq_haarFstFactor`: this determines `ρ`.
* `MeasureTheory.Measure.haarFstFactor_smul`: scaling `μ` by `c : ℝ≥0` scales `ρ` by `c`.
-/

public section

open scoped NNReal

namespace MeasureTheory.Measure

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [LocallyCompactSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]

/-- The **first factor** of a left invariant measure `μ` on `G × A`, finite on compact sets, with
respect to a Haar measure `ν` on `A`: the measure on `G` whose product with `ν` is `μ`
(`MeasureTheory.Measure.haarFstFactor_prod`). -/
@[to_additive /-- The **first factor** of a left invariant measure `μ` on `G × A`, finite on
compact sets, with respect to a Haar measure `ν` on `A`: the measure on `G` whose product with `ν`
is `μ` (`MeasureTheory.Measure.addHaarFstFactor_prod`). -/]
noncomputable def haarFstFactor (μ : Measure (G × A)) [IsFiniteMeasureOnCompacts μ]
    [μ.IsMulLeftInvariant] (ν : Measure A) [ν.IsHaarMeasure] : Measure G :=
  haarScalarFactor μ (haar.prod ν) • haar

variable (μ : Measure (G × A)) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
  (ν : Measure A) [ν.IsHaarMeasure]

@[to_additive]
instance isFiniteMeasureOnCompacts_haarFstFactor :
    IsFiniteMeasureOnCompacts (haarFstFactor μ ν) :=
  .smul_nnreal _ _

@[to_additive]
instance isMulLeftInvariant_haarFstFactor : (haarFstFactor μ ν).IsMulLeftInvariant :=
  isMulLeftInvariant_smul_nnreal _

@[to_additive]
instance isHaarMeasure_haarFstFactor (μ : Measure (G × A)) [μ.IsHaarMeasure] :
    (haarFstFactor μ ν).IsHaarMeasure :=
  .nnreal_smul _ (haarScalarFactor_pos_of_isHaarMeasure _ _).ne'

/-- The product of `haarFstFactor μ ν` and `ν` is `μ`. -/
@[to_additive (attr := simp) addHaarFstFactor_prod
/-- The product of `addHaarFstFactor μ ν` and `ν` is `μ`. -/]
theorem haarFstFactor_prod : (haarFstFactor μ ν).prod ν = μ := by
  rw [haarFstFactor, prod_smul_left]
  exact (isMulLeftInvariant_eq_smul μ (haar.prod ν)).symm

variable {μ ν}

/-- A measure on `G` whose product with `ν` is `μ` is the measure `haarFstFactor μ ν`. -/
@[to_additive
/-- A measure on `G` whose product with `ν` is `μ` is the measure `addHaarFstFactor μ ν`. -/]
theorem eq_haarFstFactor {ρ : Measure G} (h : ρ.prod ν = μ) :
    ρ = haarFstFactor μ ν := by
  obtain ⟨C, hC, hC0⟩ := ν.exists_isCompact_measure_ne_zero (NeZero.ne ν)
  exact eq_of_prod_eq_right ⟨C, hC0, hC.measure_ne_top⟩ (h.trans (haarFstFactor_prod μ ν).symm)

omit [SecondCountableTopology G] in
/-- Scaling the measure `μ` scales its first factor. -/
@[to_additive (attr := simp) addHaarFstFactor_smul
/-- Scaling the measure `μ` scales its first factor. -/]
theorem haarFstFactor_smul (c : ℝ≥0) :
    haarFstFactor (c • μ) ν = c • haarFstFactor μ ν := by
  rw [haarFstFactor, haarFstFactor, haarScalarFactor_smul, smul_eq_mul, mul_smul]

/-- The first factor of a right invariant measure is right invariant. -/
@[to_additive
/-- The first factor of a right invariant measure is right invariant. -/]
instance isMulRightInvariant_haarFstFactor [μ.IsMulRightInvariant] :
    (haarFstFactor μ ν).IsMulRightInvariant where
  map_mul_right_eq_self g := by
    refine eq_haarFstFactor ?_
    have h := map_prod_map (haarFstFactor μ ν) ν (measurable_mul_const g) measurable_id
    rw [map_id] at h
    rw [h, haarFstFactor_prod]
    simpa [Prod.map_def, Prod.mul_def] using map_mul_right_eq_self μ ((g, 1) : G × A)

end MeasureTheory.Measure
