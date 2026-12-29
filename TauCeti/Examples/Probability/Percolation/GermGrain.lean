/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.BallUnion.GermGrain
import TauCeti.Probability.PointProcess.Poisson.Intensity

/-!
# Worked examples: the Boolean model of closed balls

* `TauCeti.IsBooleanModel.ae_booleanSet_eq_iUnion_closedBall_one`: when every radius is `1`, the
  union set is the union of the closed unit balls about the germs.
* `TauCeti.IsBooleanModel.not_ae_booleanSet_eq_closure_ballUnion_dirac_zero`: a negative control for
  the hypothesis `ν (Iic 0) = 0`. When every radius is `0`, it is not almost surely true that the
  union set is the closure of the union of the open balls.
* `TauCeti.map_grainRadius_map_ballGrain_fin_zero_ne`: a negative control for the hypothesis
  `d ≥ 1`. On a point the radii read off balls of radius `1` do not have law `dirac 1`.
-/

public section

open MeasureTheory Measure Metric Set TauCeti.Probability TopologicalSpace
open TopologicalSpace.NonemptyCompacts
open scoped ENNReal NNReal

namespace TauCeti

attribute [local instance] TauCeti.compactsMeasurableSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {κ : Ω → ℕ∞} {X : Ω → ℕ → EuclideanSpace ℝ (Fin d)}
  {G : Ω → ℕ → NonemptyCompacts (EuclideanSpace ℝ (Fin d))} {γ : ℝ}

/-- When the radius law is the unit mass at `r`, almost surely every present grain is
`ballGrain _ r`. -/
private theorem IsBooleanModel.ae_eq_ballGrain_of_dirac {r : ℝ}
    (h : IsBooleanModel P κ X G γ ((dirac r).map (ballGrain (EuclideanSpace ℝ (Fin d))))) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, (n : ℕ∞) < κ ω → G ω n = ballGrain _ r := by
  have := borelSpace_nonemptyCompacts (EuclideanSpace ℝ (Fin d))
  refine h.ae_forall_grain (p := (· = ballGrain _ r)) ?_
  rw [map_dirac' measurable_ballGrain, ae_dirac_eq]
  exact Filter.eventually_pure.2 rfl

/-- When the radius law is the unit mass at `1`, almost surely the union set is the union of the
closed unit balls about the germs, and it is the closure of the union of the open unit balls. -/
theorem IsBooleanModel.ae_booleanSet_eq_iUnion_closedBall_one (hd : 1 ≤ d)
    (h : IsBooleanModel P κ X G γ
      ((dirac (1 : ℝ)).map (ballGrain (EuclideanSpace ℝ (Fin d))))) :
    ∀ᵐ ω ∂P, booleanSet κ X G ω = ⋃ (n : ℕ) (_ : (n : ℕ∞) < κ ω), closedBall (X ω n) 1 ∧
      booleanSet κ X G ω = closure
        ((germGrainMeasure κ X G ω).map (fun p ↦ (p.1, p.2.grainRadius))).ballUnion := by
  filter_upwards [h.ae_eq_ballGrain_of_dirac,
    h.ae_booleanSet_eq_closure_ballUnion hd (by simp)] with ω hG hcl
  refine ⟨?_, hcl⟩
  rw [booleanSet_def]
  refine iUnion₂_congr fun n hn ↦ ?_
  rw [hG n hn, coe_ballGrain, Metric.vadd_closedBall, vadd_eq_add, add_zero,
    max_eq_left zero_le_one]

/-- Negative control for `ν (Iic 0) = 0` in
`TauCeti.IsBooleanModel.ae_booleanSet_eq_closure_ballUnion`: when the radius law is the unit mass at
`0`, it is not almost surely true that the union set is the closure of the ball union. The union set
consists of the germs, while an open ball of radius `0` is empty. -/
theorem IsBooleanModel.not_ae_booleanSet_eq_closure_ballUnion_dirac_zero
    (h : IsBooleanModel P κ X G γ
      ((dirac (0 : ℝ)).map (ballGrain (EuclideanSpace ℝ (Fin d))))) :
    ¬ ∀ᵐ ω ∂P, booleanSet κ X G ω = closure
      ((germGrainMeasure κ X G ω).map (fun p ↦ (p.1, p.2.grainRadius))).ballUnion := by
  intro hae
  -- Otherwise almost surely there is no germ in the unit ball, which has positive intensity.
  have hzero : ∀ᵐ ω ∂P, germGrainMeasure κ X G ω (ball 0 1 ×ˢ univ) = 0 := by
    filter_upwards [hae, h.ae_eq_ballGrain_of_dirac] with ω hω hG
    refine (germGrainMeasure_apply_eq_zero_iff (isOpen_ball.measurableSet.prod .univ)).2
      fun n hn _ ↦ ?_
    have hempty : ((germGrainMeasure κ X G ω).map
        (fun p ↦ (p.1, p.2.grainRadius))).ballUnion = ∅ := by
      rw [ballUnion_map_germGrainMeasure]
      refine iUnion_eq_empty.2 fun m ↦ ?_
      rw [hG m m.property, grainRadius_def, coe_ballGrain, max_self, closedBall_zero,
        hausdorffDist_self_zero, ball_zero]
    have hmem : X ω n ∈ booleanSet κ X G ω :=
      mem_booleanSet_iff.2 ⟨n, hn, by simp [hG n hn]⟩
    rwa [hω, hempty, closure_empty] at hmem
  have := h.isProbabilityMeasure_grain
  have hΛ := (h.poisson.ae_eq_zero_iff
    (isOpen_ball.measurableSet.prod .univ).nullMeasurableSet).1 hzero
  rw [prod_prod, measure_univ, mul_one, smul_apply, smul_eq_mul] at hΛ
  exact mul_ne_zero (ENNReal.ofReal_pos.2 h.intensity_pos).ne' (measure_ball_pos _ _ one_pos).ne' hΛ

/-- Negative control for `d ≥ 1` in `TauCeti.IsBooleanModel.hasLaw_map_grainRadius`: on a point, the
radii read off the grains with radius law `dirac 1` do not have law `dirac 1`. -/
theorem map_grainRadius_map_ballGrain_fin_zero_ne :
    ((dirac (1 : ℝ)).map (ballGrain (EuclideanSpace ℝ (Fin 0)))).map grainRadius ≠ dirac 1 := by
  rw [map_dirac' measurable_ballGrain, map_dirac' measurable_grainRadius]
  have h : (ballGrain (EuclideanSpace ℝ (Fin 0)) 1).grainRadius = 0 := by
    rw [grainRadius_def, coe_ballGrain, (subsingleton_of_subsingleton.eq_singleton_of_mem
      (mem_closedBall_self (le_max_right 1 0)) : closedBall (0 : EuclideanSpace ℝ (Fin 0)) _ = {0})]
    exact hausdorffDist_self_zero
  rw [h]
  exact fun h' ↦ zero_ne_one (dirac_eq_dirac_iff.1 h')

end TauCeti
