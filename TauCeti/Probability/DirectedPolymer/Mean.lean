/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.DirectedPolymer.Consistency
public import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.Integration

/-!
# Weighted mean of directed polymer densities

For fixed observation positions, weighting the polymer density by the endpoint partition
function removes the random denominator. Independent edge weights then give a product of
means. In particular, for heat-kernel means this is the unnormalised Brownian bridge density.

This is the finite-dimensional point-to-point analogue of Alberts, Khanin and Quastel,
*The continuum directed random polymer*, Lemma 4.2.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.DirectedPolymer

variable {α Ω : Type*} {n : ℕ}

/-- Endpoint weighting recovers the path weight exactly when a vanishing endpoint weight
forces at least one edge weight to vanish. This includes the empty product convention. -/
theorem mul_density_eq_pathWeight_iff (Z : α → α → ℝ≥0) (x : Fin (n + 1) → α) :
    Z (x 0) (x (Fin.last n)) * density Z x = (Matrix.of Z).pathWeight x ↔
      (Z (x 0) (x (Fin.last n)) = 0 → ∃ j : Fin n, Z (x j.castSucc) (x j.succ) = 0) := by
  by_cases h : Z (x 0) (x (Fin.last n)) = 0
  · rw [h, zero_mul, eq_comm, Matrix.pathWeight_def, Finset.prod_eq_zero_iff]
    simp
  · simp [density_def, Matrix.pathWeight_def, h, mul_div_cancel₀]

/-- For independent integrable edges the weighted density is integrable and its mean factors.
No independence between the endpoint weight and the edges is required. -/
theorem integrable_and_integral_mul_density [MeasurableSpace Ω] {P : Measure Ω}
    (Z : Ω → α → α → ℝ≥0) (x : Fin (n + 1) → α)
    (hzero : ∀ᵐ ω ∂P, Z ω (x 0) (x (Fin.last n)) = 0 →
      ∃ j : Fin n, Z ω (x j.castSucc) (x j.succ) = 0)
    (hind : iIndepFun (fun (j : Fin n) ω ↦ (Z ω (x j.castSucc) (x j.succ) : ℝ)) P)
    (hm : ∀ j : Fin n, Integrable
      (fun ω ↦ (Z ω (x j.castSucc) (x j.succ) : ℝ)) P) :
    Integrable (fun ω ↦ (Z ω (x 0) (x (Fin.last n)) : ℝ) * density (Z ω) x) P ∧
    (∫ ω, (Z ω (x 0) (x (Fin.last n)) : ℝ) * density (Z ω) x ∂P) =
      ∏ j : Fin n, ∫ ω, (Z ω (x j.castSucc) (x j.succ) : ℝ) ∂P := by
  have heq : (fun ω ↦ (Z ω (x 0) (x (Fin.last n)) : ℝ) * density (Z ω) x) =ᵐ[P]
      fun ω ↦ ∏ j : Fin n, (Z ω (x j.castSucc) (x j.succ) : ℝ) := by
    filter_upwards [hzero] with ω hω
    rw [← NNReal.coe_mul, (mul_density_eq_pathWeight_iff _ _).2 hω, Matrix.pathWeight_def]
    simp
  exact ⟨(hind.integrable_fun_prod hm).congr heq.symm, (integral_congr_ae heq).trans
    (hind.integral_fun_prod_eq_prod_integral fun j ↦ (hm j).aestronglyMeasurable)⟩

end TauCeti.DirectedPolymer
