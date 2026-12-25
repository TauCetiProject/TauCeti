/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Covering.DyadicCubes.Basic
public import TauCeti.MeasureTheory.Measure.Doubling
import TauCeti.MeasureTheory.Covering.DyadicCubes.SmallBoundary

/-!
# Existence of dyadic systems on spaces of homogeneous type

Every space of homogeneous type, that is, every pseudometric space whose σ-algebra contains the
open sets, with a locally finite doubling measure that is positive on nonempty open sets, admits a
dyadic system. This is the
theorem of Christ on which dyadic martingales, dyadic maximal functions and Calderón–Zygmund
decompositions on such spaces rest.

The cubes are those of a net tree. Their small-boundary estimate follows from the geometric decay
of the boundary layers, by comparing `t` with the powers of `1 / 64`.

## Main results

* `TauCeti.exists_dyadicSystem`: existence of a `TauCeti.DyadicSystem` with `δ = 1 / 8`,
  `c₀ = 1 / 3`, `C₀ = 2` and small-boundary parameters that depend only on the doubling constant.

## References

* M. Christ, *A `T(b)` theorem with remarks on analytic capacity and the Cauchy integral*,
  Colloq. Math. 60/61 (1990), 601–628, Theorem 11.
* T. Hytönen and A. Kairema, *Systems of dyadic cubes in a doubling metric space*,
  Colloq. Math. 126 (2012), 1–33, Theorem 2.2.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace TauCeti

open DyadicSystem.Construction DyadicSystem.Construction.NetTree

/-- **Existence of a dyadic system on a space of homogeneous type** (Christ 1990, Theorem 11;
Hytönen–Kairema 2012, Theorem 2.2). Every pseudometric space whose σ-algebra contains the open
sets, with a locally finite doubling
measure `μ` with constant `D` that is positive on nonempty open sets admits a
`TauCeti.DyadicSystem` with `δ = 1 / 8`, `c₀ = 1 / 3`, `C₀ = 2`, and with the small-boundary
parameters `κ = -log η / (2 log 8)` and `Cbd = 6 ^ κ * η⁻¹`, where `η = 1 - (max D 2)⁻⁴`. -/
theorem exists_dyadicSystem {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X]
    {μ : Measure X} {D : ℝ≥0} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) :
    ∃ 𝒟 : DyadicSystem X μ,
      𝒟.δ = 1 / 8 ∧ 𝒟.c₀ = 1 / 3 ∧ 𝒟.C₀ = 2 ∧
      𝒟.κ = -Real.log (1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ)) / (2 * Real.log 8) ∧
      𝒟.Cbd = 6 ^ 𝒟.κ * (1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ))⁻¹ := by
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = -Real.log η / (2 * Real.log 8) := ⟨_, rfl⟩
  obtain ⟨hη_pos, hη_lt⟩ : 0 < η ∧ η < 1 := by rw [hη]; exact one_sub_max_zpow_mem_Ioo D
  have hκ_pos : 0 < κ := by
    rw [hκ]
    exact div_pos (neg_pos.2 (Real.log_neg hη_pos hη_lt))
      (mul_pos two_pos (Real.log_pos (by norm_num)))
  have hlog : Real.log (1 / 64 : ℝ) = -(2 * Real.log 8) := by
    rw [show (1 / 64 : ℝ) = (8 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    push_cast
    ring
  have hη' : (1 / 64 : ℝ) ^ κ = η := by
    rw [hκ, show -Real.log η / (2 * Real.log 8) = Real.logb (1 / 64) η by
      rw [← Real.log_div_log, hlog, neg_div, div_neg]]
    exact Real.rpow_logb (by norm_num) (by norm_num) hη_pos
  let T : NetTree X scale := netTree scale_pos fun r x R S hr hS hSR ↦
    hD.finite_of_le_dist_of_subset_closedBall (f := id) hr hS hSR
  refine ⟨{
    δ := scale
    c₀ := 1 / 3
    C₀ := 2
    κ := κ
    Cbd := 6 ^ κ * η⁻¹
    δ_pos := scale_pos
    δ_lt_one := scale_lt_one
    c₀_pos := by norm_num
    c₀_le_C₀ := by norm_num
    κ_pos := hκ_pos
    Cbd_nonneg := by positivity
    centers := centers T
    countable_centers := countable_centers T
    cube := fun k z ↦ cube T k z.val
    measurableSet_cube := fun k z ↦ measurableSet_cube T k z.val
    pairwiseDisjoint_cube := pairwiseDisjoint_cube T
    iUnion_cube := iUnion_cube T
    ball_subset_cube := fun _ z ↦ ball_subset_cube T z.property
    cube_subset_ball := fun k z ↦ cube_subset_ball T k z.val
    parent := fun k w ↦ ⟨parentPt T k w.val, parentPt_mem T k w.property⟩
    cube_subset_parent := fun k w ↦ cube_subset_parentPt T k w.val
    small_boundary := fun _ z _ ht _ ↦
      measure_infEDist_compl_le T hκ_pos hη'
        (fun n ↦ by rw [hη]; exact measure_boundaryLayer_two_mul_le T hD z.property n) ht
  }, scale_eq, rfl, rfl, hκ.trans (congrArg (fun x : ℝ ↦ -Real.log x / (2 * Real.log 8)) hη),
    congrArg (fun x : ℝ ↦ (6 : ℝ) ^ κ * x⁻¹) hη⟩

end TauCeti
