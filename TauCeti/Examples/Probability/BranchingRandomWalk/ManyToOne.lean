/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BranchingRandomWalk.ManyToOne
import TauCeti.MeasureTheory.Constructions.Pi.PartialProd

/-!
# The many-to-one formula sees the whole ancestral path

Every particle has exactly two children, displaced by `-1` and by `1`. At the parameter `t = 0`
the weight of a particle of generation `n` is `2⁻ⁿ`, and the many-to-one formula replaces the
binary tree of positions by the simple random walk. Of the four lines of descent of length two,
two return to zero, but only one of them does so without visiting the negative half-line. The
weighted counts are therefore `1/4` with the constraint along the path and `1/2` with the
constraint at the endpoint only.
-/

public section

open MeasureTheory Set TauCeti.BranchingRandomWalk
open scoped ENNReal

namespace TauCeti.Examples.BranchingRandomWalk

/-- The family with two children, at displacements `-1` and `1`. -/
noncomputable def signs : Family :=
  fun i ↦ if i = 0 then some (-1) else if i = 1 then some 1 else none

/-- The deterministic family law with children at `-1` and `1` has intensity `δ₋₁ + δ₁`. -/
theorem intensity_dirac_signs :
    intensity (Measure.dirac signs) = Measure.dirac (-1) + Measure.dirac 1 := by
  ext s hs
  have h (i : ℕ) : ((Measure.dirac signs).restrict {f : Family | f i ≠ none}).map
      (fun f ↦ (f i).getD 0) s = if i = 0 then Measure.dirac (-1 : ℝ) s else
        if i = 1 then Measure.dirac (1 : ℝ) s else 0 := by
    classical
    rw [restrict_dirac' (measurableSet_slot i)]
    rcases i with _ | _ | i <;> simp [signs, Measure.map_dirac' (measurable_getD_slot _)]
  rw [intensity_def, Measure.sum_apply _ hs, tsum_congr h, tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro i hi
    have : 1 < i := by simpa using hi
    simp [show i ≠ 0 by omega, show i ≠ 1 by omega]

/-- At the parameter `0`, the random walk attached to `signs` is the simple random walk. -/
theorem stepLaw_dirac_signs_zero :
    stepLaw (Measure.dirac signs) 0 =
      (2⁻¹ : ℝ≥0∞) • (Measure.dirac (-1) + Measure.dirac 1) := by
  have hw : weight (Measure.dirac signs) 0 1 = fun _ ↦ 2⁻¹ := by
    ext x
    simp [weight_def, laplace_def, intensity_dirac_signs, one_add_one_eq_two]
  rw [stepLaw_eq_withDensity, hw, withDensity_const, intensity_dirac_signs]

/-- Weighted sums over the second generation are averages over the four paths of length two of the
simple random walk. -/
theorem lintegral_lintegral_weight_mul_pathMeasure_two_signs {F : (Fin 3 → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ ω, ∫⁻ x, weight (Measure.dirac signs) 0 2 (x (Fin.last 2)) * F x ∂pathMeasure 2 ω
        ∂fieldLaw (Measure.dirac signs) =
      4⁻¹ * (F ![0, -1, -2] + F ![0, -1, 0] + F ![0, 1, 0] + F ![0, 1, 2]) := by
  have hstep (g : ℝ → ℝ≥0∞) :
      ∫⁻ y, g y ∂stepLaw (Measure.dirac signs) 0 = 2⁻¹ * (g (-1) + g 1) := by
    simp [stepLaw_dirac_signs_zero, mul_add]
  have h0 (y : Fin 0 → ℝ) : Fin.partialSum y = ![0] := by
    ext k
    simp [Fin.fin_one_eq_zero k]
  have h1 (a b : ℝ) : (Fin.snoc ![a] b : Fin 2 → ℝ) = ![a, b] := by
    ext k
    fin_cases k <;> rfl
  have h2 (a b c : ℝ) : (Fin.snoc ![a, b] c : Fin 3 → ℝ) = ![a, b, c] := by
    ext k
    fin_cases k <;> rfl
  have h4 : (4 : ℝ≥0∞)⁻¹ = 2⁻¹ * 2⁻¹ := by
    rw [← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
  -- Average over the second step, then over the first.
  rw [lintegral_lintegral_weight_mul_pathMeasure 0 2 hF,
    lintegral_pi_partialSum_succ (fun _ ↦ stepLaw _ 0) hF]
  simp only [hstep]
  rw [lintegral_pi_partialSum_succ (fun _ ↦ stepLaw _ 0) (F := fun x ↦ 2⁻¹ *
    (F (Fin.snoc x (x (Fin.last 1) + -1)) + F (Fin.snoc x (x (Fin.last 1) + 1)))) (by fun_prop)]
  simp only [hstep, h0, h1, h2, h4]
  norm_num [Fin.last]
  ring

/-- Exactly one of the four lines of descent of length two stays nonnegative and ends at zero. -/
example :
    ∫⁻ ω, ∫⁻ x, weight (Measure.dirac signs) 0 2 (x (Fin.last 2)) *
        {x : Fin 3 → ℝ | (∀ k, 0 ≤ x k) ∧ x (Fin.last 2) = 0}.indicator 1 x ∂pathMeasure 2 ω
        ∂fieldLaw (Measure.dirac signs) = 1 / 4 := by
  have hm : MeasurableSet {x : Fin 3 → ℝ | (∀ k, 0 ≤ x k) ∧ x (Fin.last 2) = 0} := by
    measurability
  rw [lintegral_lintegral_weight_mul_pathMeasure_two_signs (measurable_one.indicator hm)]
  norm_num [indicator, Fin.forall_fin_succ, Fin.last]

/-- Two of the four lines of descent of length two end at zero. -/
example :
    ∫⁻ ω, ∫⁻ x, weight (Measure.dirac signs) 0 2 (x (Fin.last 2)) *
        {x : Fin 3 → ℝ | x (Fin.last 2) = 0}.indicator 1 x ∂pathMeasure 2 ω
        ∂fieldLaw (Measure.dirac signs) = 1 / 2 := by
  have hm : MeasurableSet {x : Fin 3 → ℝ | x (Fin.last 2) = 0} := by
    measurability
  rw [lintegral_lintegral_weight_mul_pathMeasure_two_signs (measurable_one.indicator hm)]
  have h4 : (4 : ℝ≥0∞)⁻¹ * 2 = 2⁻¹ := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), mul_assoc,
      ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
  simp [indicator, Fin.last, one_add_one_eq_two, h4]

end TauCeti.Examples.BranchingRandomWalk
