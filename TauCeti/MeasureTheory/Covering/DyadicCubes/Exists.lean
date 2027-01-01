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
# Existence of dyadic systems on doubling pseudometric measure spaces

Every pseudometric space whose σ-algebra contains the open sets, with a locally finite doubling
measure that is positive on nonempty open sets, admits a dyadic system of every scale
`0 < δ ≤ 1 / 7`. Dyadic martingales, dyadic maximal functions and Calderón–Zygmund decompositions on
such spaces rest on this theorem.

This is a pseudometric analogue of results in the literature. It combines a small-boundary estimate
as in Christ's theorem with nested partitions as in the theorem of Hytönen and Kairema; the range of
`δ` and the values of the constants are those proved here. Christ works on spaces of homogeneous
type in the sense of Coifman and Weiss, where the distance is only a quasi-metric:
`d(x, y) ≤ A₀ (d(x, z) + d(z, y))` for a constant `A₀ ≥ 1`. Hytönen and Kairema also allow a
quasi-metric; they assume a geometric doubling condition, without a measure, and their theorem has
no small-boundary estimate. Quasi-metrics that are not pseudometrics are not covered here.

The cubes are those of a net tree. Their small-boundary estimate follows from the geometric decay
of the boundary layers, by comparing `t` with the powers of `δ ^ 2`.

## Main results

* `TauCeti.exists_dyadicSystem`: for every `0 < δ ≤ 1 / 7`, existence of a `TauCeti.DyadicSystem` of
  scale `δ` with `c₀ = 1 / 3`, `C₀ = 2` and small-boundary parameters that depend only on `δ` and
  the doubling constant.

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

/-- **Existence of a dyadic system on a doubling pseudometric measure space.** Every pseudometric
space whose σ-algebra contains the open sets, with a locally finite doubling measure `μ` with
constant `D` that is positive on nonempty open sets, admits for every `0 < δ ≤ 1 / 7` a
`TauCeti.DyadicSystem` of scale `δ` with `c₀ = 1 / 3`, `C₀ = 2`, and with the small-boundary
parameters `κ = log η / (2 log δ)` and `Cbd = 6 ^ κ * η⁻¹`, where `η = 1 - (max D 2)⁻⁴`.

This is a pseudometric analogue that combines a small-boundary estimate as in Christ 1990,
Theorem 11, with nested partitions as in Hytönen–Kairema 2012, Theorem 2.2. The range of `δ` and the
constants are those proved here. Both sources allow quasi-metrics, which are not covered here. -/
theorem exists_dyadicSystem {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X]
    {μ : Measure X} {D : ℝ≥0} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₇ : δ ≤ 1 / 7) :
    ∃ 𝒟 : DyadicSystem X μ,
      𝒟.δ = δ ∧ 𝒟.c₀ = 1 / 3 ∧ 𝒟.C₀ = 2 ∧
      𝒟.κ = Real.log (1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ)) / (2 * Real.log δ) ∧
      𝒟.Cbd = 6 ^ 𝒟.κ * (1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ))⁻¹ := by
  have hδ₁ : δ < 1 := by linarith
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = Real.log η / (2 * Real.log δ) := ⟨_, rfl⟩
  obtain ⟨hη_pos, hη_lt⟩ : 0 < η ∧ η < 1 := by rw [hη]; exact one_sub_max_zpow_mem_Ioo D
  have hκ_pos : 0 < κ := by
    rw [hκ]
    exact div_pos_of_neg_of_neg (Real.log_neg hη_pos hη_lt)
      (mul_neg_of_pos_of_neg two_pos (Real.log_neg hδ₀ hδ₁))
  have hη' : (δ ^ 2) ^ κ = η := by
    rw [hκ, show Real.log η / (2 * Real.log δ) = Real.logb (δ ^ 2) η by
      rw [← Real.log_div_log, Real.log_pow, Nat.cast_ofNat]]
    exact Real.rpow_logb (pow_pos hδ₀ 2) (pow_lt_one₀ hδ₀.le hδ₁ two_ne_zero).ne hη_pos
  let T : NetTree X δ := netTree hδ₀ fun r x R S hr hS hSR ↦
    hD.finite_of_le_dist_of_subset_closedBall (f := id) hr hS hSR
  refine ⟨{
    δ := δ
    c₀ := 1 / 3
    C₀ := 2
    κ := κ
    Cbd := 6 ^ κ * η⁻¹
    δ_pos := hδ₀
    δ_lt_one := hδ₁
    c₀_pos := by norm_num
    c₀_le_C₀ := by norm_num
    κ_pos := hκ_pos
    Cbd_nonneg := by positivity
    centers := centers T
    countable_centers := countable_centers T
    cube := fun k z ↦ cube T k z.val
    measurableSet_cube := fun k z ↦ measurableSet_cube T k z.val
    pairwiseDisjoint_cube := pairwiseDisjoint_cube T
    iUnion_cube := iUnion_cube T hδ₁
    ball_subset_cube := fun _ z ↦ ball_subset_cube T hδ₇ z.property
    cube_subset_ball := fun k z ↦ cube_subset_ball T (by linarith) k z.val
    parent := fun k w ↦ ⟨parentPt T k w.val, parentPt_mem T k w.property⟩
    cube_subset_parent := fun k w ↦ cube_subset_parentPt T hδ₇ k w.val
    small_boundary := fun _ z _ ht _ ↦
      measure_infEDist_compl_le T hδ₁ hκ_pos hη'
        (fun n ↦ by rw [hη]; exact measure_boundaryLayer_two_mul_le T hδ₇ hD n) ht
  }, rfl, rfl, rfl, hκ.trans (congrArg (fun x : ℝ ↦ Real.log x / (2 * Real.log δ)) hη),
    congrArg (fun x : ℝ ↦ (6 : ℝ) ^ κ * x⁻¹) hη⟩

end TauCeti
