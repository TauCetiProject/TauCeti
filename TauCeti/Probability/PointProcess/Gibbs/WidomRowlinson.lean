/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.Gibbs.Basic

/-!
# The Widom–Rowlinson energy

The Widom–Rowlinson, or area, energy of a finite configuration `x` is the volume
`H(x) = |⋃_{ξ ∈ x} B(ξ, R)|` of the union of the closed balls of radius `R` about its points.
Here it is defined on a pseudometric space that carries a measure `volume`, such as Euclidean
space. It takes real values: if the union has infinite volume, the value is `0`, so most results
assume that balls of radius `R` have finite volume, as in every proper space with a measure
finite on compact sets.

The energy is nonnegative, hence stable, and it is never infinite, hence non-degenerate and
hereditary. The local energy of a point `ξ` is the volume `|B(ξ, R) \ ⋃_{η ∈ x} B(η, R)|` that the
ball about `ξ` adds. It depends only on the points `η` with `dist ξ η ≤ 2R`, so the range is `2R`.

## Main definitions

* `TauCeti.Probability.widomRowlinsonEnergy R`: the Widom–Rowlinson energy.

## Main results

* `TauCeti.Probability.isNonDegenerate_widomRowlinsonEnergy`,
  `TauCeti.Probability.isHereditaryEnergy_widomRowlinsonEnergy`,
  `TauCeti.Probability.isStableEnergy_widomRowlinsonEnergy`,
  `TauCeti.Probability.isEnergyMeasurable_widomRowlinsonEnergy`,
  `TauCeti.Probability.isTranslationInvariant_widomRowlinsonEnergy`: the standing properties of
  an energy.
* `TauCeti.Probability.localEnergy_widomRowlinsonEnergy`: the local energy is the added volume;
  by `TauCeti.Probability.localEnergy_widomRowlinsonEnergy_nonneg` it is nonnegative.
* `TauCeti.Probability.isFiniteRange_widomRowlinsonEnergy`: the energy has finite range `2R`.
* `TauCeti.Probability.gibbsWeight_widomRowlinsonEnergy`: the Gibbs weight at inverse temperature
  `β` is `γ^{-|⋃_{ξ ∈ x} B(ξ, R)|}` with `γ = e^β`, the weight of the area-interaction process.

## References

* D. Dereudre, *Introduction to the theory of Gibbs point processes*, in D. Coupier (ed.),
  *Stochastic Geometry*, Lecture Notes in Mathematics 2237, Springer, 2019, (5.4), p. 187, and
  (5.17), p. 198.

The definition is adapted from `MSSS/GibbsPointProcesses/InfiniteVolume.lean` of B. Braams,
`lean-MSSS`, <https://github.com/bjbraams/lean-MSSS>.
-/

public section

open MeasureTheory Metric
open scoped ENNReal TauCeti.FiniteConfiguration

namespace TauCeti.Probability

variable {S : Type*} [PseudoMetricSpace S] [MeasureSpace S] {R : ℝ}

/-- The *Widom–Rowlinson energy* `|⋃_{ξ ∈ x} B(ξ, R)|` of a finite configuration `x`: the volume
of the union of the closed balls of radius `R` about its points, with value `0` if that volume is
infinite. -/
noncomputable def widomRowlinsonEnergy (R : ℝ) (x : Finset S) : WithTop ℝ :=
  ((volume (⋃ ξ ∈ x, closedBall ξ R)).toReal : WithTop ℝ)

theorem widomRowlinsonEnergy_def (R : ℝ) (x : Finset S) :
    widomRowlinsonEnergy R x = ((volume (⋃ ξ ∈ x, closedBall ξ R)).toReal : WithTop ℝ) :=
  (rfl)

/-- The empty configuration has Widom–Rowlinson energy `0`. -/
@[simp]
theorem widomRowlinsonEnergy_empty (R : ℝ) : widomRowlinsonEnergy R (∅ : Finset S) = 0 := by
  simp [widomRowlinsonEnergy_def]

/-- The Widom–Rowlinson energy of a single point is the volume of its ball. -/
@[simp]
theorem widomRowlinsonEnergy_singleton (R : ℝ) (ξ : S) :
    widomRowlinsonEnergy R {ξ} = ((volume (closedBall ξ R)).toReal : WithTop ℝ) := by
  simp [widomRowlinsonEnergy_def]

/-- The Widom–Rowlinson energy is finite. -/
@[simp]
theorem widomRowlinsonEnergy_ne_top (R : ℝ) (x : Finset S) : widomRowlinsonEnergy R x ≠ ⊤ :=
  WithTop.coe_ne_top

/-- The Widom–Rowlinson energy is nonnegative. -/
theorem widomRowlinsonEnergy_nonneg (R : ℝ) (x : Finset S) : 0 ≤ widomRowlinsonEnergy R x :=
  WithTop.coe_nonneg.2 ENNReal.toReal_nonneg

/-- The Widom–Rowlinson energy is non-degenerate. -/
theorem isNonDegenerate_widomRowlinsonEnergy (R : ℝ) :
    IsNonDegenerate (widomRowlinsonEnergy R : Finset S → WithTop ℝ) :=
  isNonDegenerate_iff.2 (widomRowlinsonEnergy_ne_top R ∅)

/-- The Widom–Rowlinson energy is hereditary. -/
theorem isHereditaryEnergy_widomRowlinsonEnergy (R : ℝ) :
    IsHereditaryEnergy (widomRowlinsonEnergy R : Finset S → WithTop ℝ) := by
  classical
  exact isHereditaryEnergy_iff.2 fun x ξ _ ↦ widomRowlinsonEnergy_ne_top R (x.erase ξ)

/-- The Widom–Rowlinson energy is stable, with stability constant `0`. -/
theorem isStableEnergy_widomRowlinsonEnergy (R : ℝ) :
    IsStableEnergy (widomRowlinsonEnergy R : Finset S → WithTop ℝ) :=
  isStableEnergy_iff.2 ⟨0, fun x ↦ by simpa using widomRowlinsonEnergy_nonneg R x⟩

/-- The Widom–Rowlinson energy of an s-finite measure on a separable space is measurable. -/
theorem isEnergyMeasurable_widomRowlinsonEnergy [OpensMeasurableSpace S]
    [SecondCountableTopology S] [SFinite (volume : Measure S)] (R : ℝ) :
    IsEnergyMeasurable (widomRowlinsonEnergy R : Finset S → WithTop ℝ) := by
  refine isEnergyMeasurable_iff.2 ⟨?_, by simp⟩
  simp only [widomRowlinsonEnergy_def, WithTop.untopD_coe]
  refine (measurable_iff_measurable_comp_toConfig _).2 fun n ↦ Measurable.ennreal_toReal ?_
  have hmeas : MeasurableSet {p : (Fin n → S) × S | ∃ i, dist p.2 (p.1 i) ≤ R} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun i ↦ measurableSet_le (by fun_prop) measurable_const
  -- the union of the balls about the entries of a tuple is a section of this measurable set
  convert measurable_measure_prodMk_left (ν := (volume : Measure S)) hmeas using 3 with u
  ext y
  simp

section LocalEnergy

variable [DecidableEq S]

/-- If balls of radius `R` have finite volume, then the Widom–Rowlinson local energy of a point
`ξ` is the volume `|B(ξ, R) \ ⋃_{η ∈ x} B(η, R)|` that the ball about `ξ` adds to the union. -/
theorem localEnergy_widomRowlinsonEnergy [OpensMeasurableSpace S]
    (hR : ∀ ξ : S, volume (closedBall ξ R) ≠ ∞) (x : Finset S) (ξ : S) :
    localEnergy (widomRowlinsonEnergy R) x ξ =
      ((volume (closedBall ξ R \ ⋃ η ∈ x, closedBall η R)).toReal : WithTop ℝ) := by
  have hx : MeasurableSet (⋃ η ∈ x, closedBall η R) :=
    x.measurableSet_biUnion fun _ _ ↦ measurableSet_closedBall
  have hxt : volume (⋃ η ∈ x, closedBall η R) ≠ ∞ :=
    measure_biUnion_ne_top x.finite_toSet fun η _ ↦ hR η
  refine localEnergy_eq_of_add_eq (widomRowlinsonEnergy_ne_top R x) ?_
  rw [widomRowlinsonEnergy_def, widomRowlinsonEnergy_def, ← WithTop.coe_add,
    ← ENNReal.toReal_add hxt (measure_ne_top_of_subset Set.sdiff_subset (hR ξ)),
    measure_add_sdiff hx.nullMeasurableSet, Finset.set_biUnion_insert, Set.union_comm]

/-- If balls of radius `R` have finite volume, then the Widom–Rowlinson local energy is
nonnegative. -/
theorem localEnergy_widomRowlinsonEnergy_nonneg (hR : ∀ ξ : S, volume (closedBall ξ R) ≠ ∞)
    (x : Finset S) (ξ : S) : 0 ≤ localEnergy (widomRowlinsonEnergy R) x ξ := by
  unfold widomRowlinsonEnergy
  rw [localEnergy_coe, WithTop.coe_nonneg, sub_nonneg]
  exact ENNReal.toReal_mono (measure_biUnion_ne_top (insert ξ x).finite_toSet fun η _ ↦ hR η)
    (measure_mono (Set.biUnion_subset_biUnion_left fun _ ↦ Finset.mem_insert_of_mem))

/-- If balls of radius `R` have finite volume, then the Widom–Rowlinson energy has finite
range `2R`: balls of radius `R` about points at distance greater than `2R` are disjoint. -/
theorem isFiniteRange_widomRowlinsonEnergy [OpensMeasurableSpace S]
    (hR : ∀ ξ : S, volume (closedBall ξ R) ≠ ∞) :
    IsFiniteRange (widomRowlinsonEnergy R : Finset S → WithTop ℝ) (2 * R) := by
  refine isFiniteRange_def.2 fun x ξ _ _ ↦ ?_
  rw [localEnergy_widomRowlinsonEnergy hR, localEnergy_widomRowlinsonEnergy hR]
  congr 3
  ext y
  simp only [Set.mem_sdiff, mem_closedBall, Set.mem_iUnion, Finset.mem_filter, exists_prop,
    not_exists, not_and, and_imp]
  refine and_congr_right fun hξ ↦ ⟨fun h η hη _ ↦ h η hη, fun h η hη hy ↦ h η hη ?_ hy⟩
  linarith [dist_triangle_left ξ η y]

end LocalEnergy

/-- The Widom–Rowlinson energy of a right-invariant measure for an invariant distance is
translation invariant. -/
theorem isTranslationInvariant_widomRowlinsonEnergy [DecidableEq S] [AddGroup S]
    [IsIsometricVAdd Sᵃᵒᵖ S] [MeasurableAdd S] [(volume : Measure S).IsAddRightInvariant]
    (R : ℝ) : IsTranslationInvariant (widomRowlinsonEnergy R : Finset S → WithTop ℝ) := by
  refine isTranslationInvariant_def.2 fun x v ↦ ?_
  rw [widomRowlinsonEnergy_def, widomRowlinsonEnergy_def,
    ← measure_preimage_add_right volume v (⋃ ξ ∈ x.image (· + v), closedBall ξ R)]
  congr 3
  ext y
  simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop, Finset.exists_mem_image, mem_closedBall,
    dist_add_right]

/-- The Gibbs weight of the Widom–Rowlinson energy at inverse temperature `β` is
`(e^β)^{-|⋃_{ξ ∈ x} B(ξ, R)|}`, the area-interaction weight with parameter `e^β`. -/
theorem gibbsWeight_widomRowlinsonEnergy (β R : ℝ) (x : Finset S) :
    gibbsWeight β (widomRowlinsonEnergy R) x =
      Real.toNNReal (Real.exp β) ^ (-(volume (⋃ ξ ∈ x, closedBall ξ R)).toReal) := by
  rw [gibbsWeight_of_eq_coe (widomRowlinsonEnergy_def R x),
    ← Real.toNNReal_rpow_of_nonneg (Real.exp_pos β).le, ← Real.exp_mul, neg_mul_comm]

end TauCeti.Probability
