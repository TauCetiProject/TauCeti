/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.DepthWeight
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.PairingKernel
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable

/-!
# Depth-weighted square sums over Bessel floors

The second moment associated to a single frame is built from the squared norms of a kernel's
partial correlations. At each floor, weight the squared norm by the depth weight and integrate
it together with the sum from the next floor.

## Main definitions

* `TauCeti.PlaceData.weightedSquare`: the depth weight times the squared norm of the partial
  correlation from the next floor on.
* `TauCeti.PlaceData.weightedSquareSum`: the recursive lower integral of the weighted squares.

## Main results

* `TauCeti.PlaceData.weightedSquareSum_eq_lintegral`: the recursion below the terminal floor.
* `TauCeti.PlaceData.weightedSquareSum_eq_zero`: the sum vanishes at and above the terminal floor.
* `TauCeti.PlaceData.measurable_weightedSquare` and
  `TauCeti.PlaceData.measurable_weightedSquareSum`: for a jointly measurable kernel, both are
  jointly measurable in the relative position and initial frame point.

## Provenance

The definitions follow `New.Floors.PlaceData.weightedSquare` and
`New.Floors.PlaceData.weightedSquareSum` in
`grh/src/New/Spanning/Frames/Correlations.lean` of [grh-lean](https://github.com/lsernau/grh-lean)
at revision `72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace TauCeti.PlaceData

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A} {P : HermitianPlace A} {hT : T.IsHermitian}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (F : PlaceData P ϱ hT ι m)

local notation "G" => unitaryGroupOf (splitGram ϱ T)

/-- The depth weight at `g` and `g * x`, times the squared norm of the partial correlation of `k`
from floor `j + 1` on at those points. -/
noncomputable def weightedSquare (j : ℕ) (k : G → G → ℂ) (x g : G) : ℝ≥0∞ :=
  F.depthWeight j g x * ‖F.partialCorrelation (j + 1) k g (g * x)‖ₑ ^ 2

theorem weightedSquare_def (j : ℕ) (k : G → G → ℂ) (x g : G) :
    F.weightedSquare j k x g =
      F.depthWeight j g x * ‖F.partialCorrelation (j + 1) k g (g * x)‖ₑ ^ 2 := (rfl)

/-- The depth-weighted square sum of `k` at relative position `x` and initial frame point `g`.
At each floor through `ϱ`, this integrates the current weighted square and the contribution of
all higher floors against that floor's measure. -/
noncomputable def weightedSquareSum (j : ℕ) (k : G → G → ℂ) (x g : G) : ℝ≥0∞ :=
  if j < ϱ + 1 then
    ∫⁻ σ, F.weightedSquare j k x (σ * g) +
      weightedSquareSum (j + 1) k x (σ * g) ∂F.floorMeasure j
  else 0
termination_by ϱ + 1 - j
decreasing_by omega

/-- Below the terminal floor, the square sum is the integral of the current weighted square plus
    the sum from the next floor. -/
theorem weightedSquareSum_eq_lintegral {j : ℕ} (hj : j < ϱ + 1) (k : G → G → ℂ) (x g : G) :
    F.weightedSquareSum j k x g =
      ∫⁻ σ, F.weightedSquare j k x (σ * g) +
        F.weightedSquareSum (j + 1) k x (σ * g) ∂F.floorMeasure j := by
  rw [weightedSquareSum, ite_eq_left hj]

/-- At or above the terminal floor there are no weighted squares left to integrate. -/
@[simp]
theorem weightedSquareSum_eq_zero {j : ℕ} (hj : ϱ + 1 ≤ j) (k : G → G → ℂ) (x g : G) :
    F.weightedSquareSum j k x g = 0 := by
  rw [weightedSquareSum, ite_eq_right (Nat.not_lt.mpr hj)]

variable [ContinuousStar A] [PolishSpace A] [BorelSpace A]

/-- For a jointly measurable kernel, the weighted square is measurable in the relative position
and initial frame point jointly. -/
@[fun_prop]
theorem measurable_weightedSquare (j : ℕ) {k : G → G → ℂ} (hk : Measurable ↿k) :
    Measurable fun p : G × G ↦ F.weightedSquare j k p.1 p.2 := by
  simp only [weightedSquare_def]
  have hcorr := (stronglyMeasurable_partialCorrelation (F := F) (l := j + 1) hk).measurable
  have hsquare : Measurable fun p : G × G ↦
      ‖F.partialCorrelation (j + 1) k p.2 (p.2 * p.1)‖ₑ ^ 2 :=
    (hcorr.comp (measurable_snd.prodMk (measurable_snd.mul measurable_fst))).eNorm.pow_const _
  exact (F.measurable_depthWeight j measurable_snd measurable_fst).mul hsquare

/-- For a jointly measurable kernel, the square sum is measurable in the relative position and
initial frame point jointly. -/
@[fun_prop]
theorem measurable_weightedSquareSum (j : ℕ) {k : G → G → ℂ} (hk : Measurable ↿k) :
    Measurable fun p : G × G ↦ F.weightedSquareSum j k p.1 p.2 := by
  by_cases hj : j < ϱ + 1
  · simp only [F.weightedSquareSum_eq_lintegral hj]
    have hz : Measurable fun p : (G × G) × G ↦ p.2 * p.1.2 :=
      measurable_snd.mul (measurable_snd.comp measurable_fst)
    have hx : Measurable fun p : (G × G) × G ↦ p.1.1 :=
      measurable_fst.comp measurable_fst
    have hstep := hx.prodMk hz
    have hcurrent := (F.measurable_weightedSquare j hk).comp hstep
    have hnext : Measurable fun p : G × G ↦ F.weightedSquareSum (j + 1) k p.1 p.2 :=
      measurable_weightedSquareSum (j + 1) hk
    exact (hcurrent.add (hnext.comp hstep)).lintegral_prod_right' (ν := F.floorMeasure j)
  · simp only [F.weightedSquareSum_eq_zero (Nat.le_of_not_gt hj)]
    exact measurable_const
termination_by ϱ + 1 - j
decreasing_by omega

end TauCeti.PlaceData
