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

Fix the observation positions and assume that almost surely, whenever the endpoint partition
function vanishes, some edge weight vanishes too. Then multiplying the polymer density by
the endpoint partition function recovers the product of the edge weights almost surely.
For independent integrable edge weights, the mean of this product is the product of their
means. For heat-kernel means this gives the unnormalised Brownian bridge density.

This is the finite-dimensional point-to-point analogue of Alberts, Khanin and Quastel,
*The continuum directed random polymer*, Lemma 4.2.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.DirectedPolymer

variable {α Ω : Type*} {n : ℕ}

/-- Suppose the edge weights are independent and integrable and that almost surely a zero
endpoint weight forces some edge weight to vanish. Then the endpoint-weighted density is
integrable and its mean equals the product of the edge means.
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
