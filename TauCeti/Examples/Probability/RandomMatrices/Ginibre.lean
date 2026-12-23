/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.Ginibre.Eigenvalues
public import TauCeti.Probability.RandomMatrices.Ginibre.PointProcess

/-!
# Examples: complex Ginibre eigenvalues for matrices of size one and two

Checks for the complex Ginibre eigenvalue density
`TauCeti.Probability.ginibreComplex_eigenvalue_density` and for Kostlan's law of the spectral
radius.

* For `n = 1` the eigenvalue of the matrix is its entry, and the density is the standard proper
  complex Gaussian density `π⁻¹ e^{-|z|²}`.
* For `n = 2` the normalization is `∫∫ e^{-|z₁|² - |z₂|²} |z₁ - z₂|² dz₁ dz₂ = 2 π²`, and the
  density is `(2 π²)⁻¹ e^{-|z₁|² - |z₂|²} |z₁ - z₂|²`.
* For `n = 1` the eigenvalue lies in the disc of radius `r` with probability `1 - e^{-r²}`.

## References

* J. Ginibre, *Statistical ensembles of complex, quaternion, and real matrices*, J. Math. Phys. 6
  (1965), 440–449.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix TauCeti.Probability

namespace TauCeti.Examples.Ginibre

/-- The density for `n = 1` is `π⁻¹ e^{-|z|²}`. -/
example (G : Multiset ℂ → ℝ) (hG : Measurable fun z : Fin 1 → ℂ ↦ G (Finset.univ.val.map z)) :
    ∫ M, G M.charpoly.roots ∂ginibreComplex 1 1 =
      ∫ z : ℂ, G {z} * (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2)) := by
  rw [ginibreComplex_eigenvalue_density 1 G hG,
    ← (volume_preserving_funUnique (Fin 1) ℂ).integral_comp']
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp [MeasurableEquiv.funUnique_apply]

/-- The normalization for `n = 2` is `2 π²`. -/
example : ∫ z : Fin 2 → ℂ, Real.exp (-(‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)) * ‖z 1 - z 0‖ ^ 2 =
    2 * Real.pi ^ 2 := by
  have h := integral_exp_neg_sum_norm_sq_mul_prod_norm_sub_sq 2
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  simpa [Fin.sum_univ_two, Fin.prod_univ_two, h0, h1, Finset.prod_range_succ, mul_comm] using h

/-- The density for `n = 2` is `(2 π²)⁻¹ e^{-|z₁|² - |z₂|²} |z₁ - z₂|²`. -/
example (G : Multiset ℂ → ℝ) (hG : Measurable fun z : Fin 2 → ℂ ↦ G (Finset.univ.val.map z)) :
    ∫ M, G M.charpoly.roots ∂ginibreComplex 2 2 =
      ∫ z : Fin 2 → ℂ, G {z 0, z 1} *
        ((2 * Real.pi ^ 2)⁻¹ * Real.exp (-(‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)) * ‖z 0 - z 1‖ ^ 2) := by
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  have hz (z : Fin 2 → ℂ) : Finset.univ.val.map z = {z 0, z 1} := by
    simp [Fin.univ_val_map, ← Multiset.cons_coe]
  rw [ginibreComplex_eigenvalue_density 2 G hG]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp [hz, Fin.sum_univ_two, Fin.prod_univ_two, h0, h1, Finset.prod_range_succ, mul_comm]

/-- The eigenvalue of a complex Ginibre matrix of size one has modulus at most `r` with probability
`1 - e^{-r²}`. -/
example {r : ℝ} (hr : 0 ≤ r) :
    (ginibreComplex 1 1).real {A | spectrum ℂ A ⊆ Metric.closedBall 0 r} =
      1 - Real.exp (-r ^ 2) := by
  rw [measureReal_spectrum_subset_closedBall_ginibreComplex 1 hr, Finset.prod_range_one,
    ← setIntegral_closedBall_norm_ginibreFunction_sq_eq_cdf_gammaMeasure 0 hr,
    setIntegral_closedBall_norm_ginibreFunction_sq 0 hr]
  simp

end TauCeti.Examples.Ginibre
