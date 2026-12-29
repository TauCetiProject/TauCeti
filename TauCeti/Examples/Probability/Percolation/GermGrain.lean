/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.BallUnion.GermGrain
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Worked examples: the Boolean model of closed balls

* `TauCeti.IsBooleanModel.ae_booleanSet_eq_iUnion_closedBall_one`: when every radius is `1`, the
  union set is the union of the closed unit balls about the germs.
* `TauCeti.IsBooleanModel.not_ae_booleanSet_eq_closure_ballUnion_dirac_zero`: a negative control for
  the hypothesis `ν (Iic 0) = 0`. When every radius is `0`, the union set consists of the germs, but
  the open balls are empty.
* `TauCeti.map_grainRadius_map_ballGrain_fin_zero_ne`: a negative control for the hypothesis
  `d ≥ 1`. On a point the radius read off a ball of radius `1` is `0`.
-/

public section

open MeasureTheory Measure Metric Set TauCeti.Probability TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

attribute [local instance] TauCeti.compactsMeasurableSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {κ : Ω → ℕ∞} {X : Ω → ℕ → EuclideanSpace ℝ (Fin d)}
  {G : Ω → ℕ → NonemptyCompacts (EuclideanSpace ℝ (Fin d))} {γ : ℝ}

/-- When the radius law is the unit mass at `1`, almost surely the union set is the union of the
closed unit balls about the germs, and it is the closure of the union of the open unit balls. -/
theorem IsBooleanModel.ae_booleanSet_eq_iUnion_closedBall_one (hd : 1 ≤ d)
    (h : IsBooleanModel P κ X G γ
      ((dirac (1 : ℝ)).map (ballGrain (EuclideanSpace ℝ (Fin d))))) :
    ∀ᵐ ω ∂P, booleanSet κ X G ω = ⋃ (n : ℕ) (_ : (n : ℕ∞) < κ ω), closedBall (X ω n) 1 ∧
      booleanSet κ X G ω = closure
        ((germGrainMeasure κ X G ω).map (fun p ↦ (p.1, grainRadius p.2))).ballUnion := by
  have : BorelSpace (NonemptyCompacts (EuclideanSpace ℝ (Fin d))) := ⟨rfl⟩
  have hB : MeasurableSet
      ({ballGrain (EuclideanSpace ℝ (Fin d)) 1}ᶜ : Set (NonemptyCompacts _)) :=
    (measurableSet_singleton _).compl
  -- Almost surely every grain is the closed unit ball.
  have h0 : ∀ᵐ ω ∂P, germGrainMeasure κ X G ω (univ ×ˢ {ballGrain _ 1}ᶜ) = 0 :=
    h.poisson.ae_eq_zero (by
      have := h.isProbabilityMeasure_grain
      rw [prod_prod, map_dirac' measurable_ballGrain, dirac_apply' _ hB]
      simp)
  filter_upwards [h0, (isBooleanModel_ballGrain hd (by simp) h).2] with ω hω hcl
  refine ⟨?_, hcl⟩
  rw [booleanSet_def]
  refine iUnion₂_congr fun n hn ↦ ?_
  have hG := (germGrainMeasure_apply_eq_zero_iff (MeasurableSet.univ.prod hB)).1 hω n hn
  simp only [mem_prod, mem_univ, true_and, mem_compl_iff, mem_singleton_iff, not_not] at hG
  rw [hG, coe_ballGrain, Metric.vadd_closedBall, vadd_eq_add, add_zero, max_eq_left zero_le_one]

/-- Negative control for `ν (Iic 0) = 0` in `TauCeti.isBooleanModel_ballGrain`: when the radius law
is the unit mass at `0` and the intensity is positive, the germs themselves form the union set,
while no open ball of radius `0` contains a point. -/
theorem IsBooleanModel.not_ae_booleanSet_eq_closure_ballUnion_dirac_zero (hγ : 0 < γ)
    (h : IsBooleanModel P κ X G γ
      ((dirac (0 : ℝ)).map (ballGrain (EuclideanSpace ℝ (Fin d))))) :
    ¬ ∀ᵐ ω ∂P, booleanSet κ X G ω = closure
      ((germGrainMeasure κ X G ω).map (fun p ↦ (p.1, grainRadius p.2))).ballUnion := by
  have : BorelSpace (NonemptyCompacts (EuclideanSpace ℝ (Fin d))) := ⟨rfl⟩
  have hB : MeasurableSet
      ({ballGrain (EuclideanSpace ℝ (Fin d)) 0}ᶜ : Set (NonemptyCompacts _)) :=
    (measurableSet_singleton _).compl
  have h0 : ∀ᵐ ω ∂P, germGrainMeasure κ X G ω (univ ×ˢ {ballGrain _ 0}ᶜ) = 0 :=
    h.poisson.ae_eq_zero (by
      have := h.isProbabilityMeasure_grain
      rw [prod_prod, map_dirac' measurable_ballGrain, dirac_apply' _ hB]
      simp)
  intro hae
  -- With positive probability there is a germ in the unit ball.
  have hpos := h.poisson.measure_apply_eq_zero_eq_expNeg
    (A := ball 0 1 ×ˢ univ) (isOpen_ball.measurableSet.prod .univ)
  have hone : P {ω | germGrainMeasure κ X G ω (ball 0 1 ×ˢ univ) = 0} = 1 := by
    refine (measure_congr (Filter.eventuallyEqSet_univ.2 ?_)).trans measure_univ
    filter_upwards [hae, h0] with ω hω hG
    refine (germGrainMeasure_apply_eq_zero_iff (isOpen_ball.measurableSet.prod .univ)).2
      fun n hn _ ↦ ?_
    have hGn (m : ℕ) (hm : (m : ℕ∞) < κ ω) : G ω m = ballGrain _ 0 := by
      have := (germGrainMeasure_apply_eq_zero_iff (MeasurableSet.univ.prod hB)).1 hG m hm
      simpa using this
    have hempty : ((germGrainMeasure κ X G ω).map
        (fun p ↦ (p.1, grainRadius p.2))).ballUnion = ∅ := by
      rw [ballUnion_map_germGrainMeasure]
      refine iUnion_eq_empty.2 fun m ↦ ?_
      rw [hGn m m.property, grainRadius_def, coe_ballGrain, max_self, closedBall_zero,
        hausdorffDist_self_zero, ball_zero]
    rw [hempty, closure_empty] at hω
    have hmem : X ω n ∈ booleanSet κ X G ω := by
      rw [booleanSet_def]
      refine mem_iUnion₂.2 ⟨n, hn, ?_⟩
      rw [hGn n hn, coe_ballGrain, max_self, closedBall_zero]
      exact ⟨0, rfl, by simp⟩
    rw [hω] at hmem
    exact hmem
  rw [hpos, prod_prod] at hone
  have := h.isProbabilityMeasure_grain
  refine (ENNReal.expNeg_lt_one ?_).ne hone
  rw [measure_univ, mul_one, smul_apply, smul_eq_mul]
  exact mul_ne_zero (ENNReal.ofReal_pos.2 hγ).ne' (measure_ball_pos _ _ one_pos).ne'

/-- Negative control for `d ≥ 1` in `TauCeti.isBooleanModel_ballGrain`: on a point, the radii read
off the grains with radius law `dirac 1` have law `dirac 0`. -/
theorem map_grainRadius_map_ballGrain_fin_zero_ne :
    ((dirac (1 : ℝ)).map (ballGrain (EuclideanSpace ℝ (Fin 0)))).map grainRadius ≠ dirac 1 := by
  rw [map_dirac' measurable_ballGrain, map_dirac' measurable_grainRadius]
  have h : grainRadius (ballGrain (EuclideanSpace ℝ (Fin 0)) 1) = 0 := by
    rw [grainRadius_def, coe_ballGrain, (subsingleton_of_subsingleton.eq_singleton_of_mem
      (mem_closedBall_self (le_max_right 1 0)) : closedBall (0 : EuclideanSpace ℝ (Fin 0)) _ = {0})]
    exact hausdorffDist_self_zero
  rw [h]
  exact fun h' ↦ zero_ne_one (dirac_eq_dirac_iff.1 h')

end TauCeti
