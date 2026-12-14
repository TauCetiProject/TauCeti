/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Hermitization
public import TauCeti.Probability.Distributions.CircularLaw
public import TauCeti.Probability.RandomMatrices.Ginibre.Basic

import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Support
import TauCeti.Probability.Distributions.Uniform.Ball.Support

/-!
# Examples: logarithmic potentials and the circular law in small cases

Checks for the logarithmic potential `MeasureTheory.Measure.logarithmicPotential`, Girko's
hermitization `Matrix.logarithmicPotential_eigenvalueMeasure_eq_log_norm_det`, and the circular
law `TauCeti.Probability.circularLaw`.

* The potential of the point mass at `0` is `log ‖z‖`.
* The potential of the circular law is `(‖z‖² - 1)/2` inside the unit disc and `log ‖z‖` outside.
  Inside, its Laplacian is `2 = 2π · π⁻¹`, that is `2π` times the density `π⁻¹` of the circular
  law, as `Δ U_μ = 2π μ` predicts; outside the closed disc it is harmonic.
* For `A = diag(a, b)` the potential of the eigenvalue measure at `z` is
  `(log ‖a - z‖ + log ‖b - z‖)/2`. When `z` is neither `a` nor `b` this is
  `log ‖det (A - z • 1)‖ / 2`, as the hermitization identity predicts.
* A complex Ginibre matrix of size `1` has the Dirac mass at its entry as eigenvalue measure. The
  expected eigenvalue measure is the law of the entry, the standard proper complex Gaussian, with
  density `π⁻¹ exp(-‖z‖²)`. Its support is the whole plane, while the circular law is supported
  on the closed unit disc, so for `n = 1` it is not yet the circular law.

## References

* T. Tao, *Topics in Random Matrix Theory*, Graduate Studies in Mathematics 132, AMS (2012),
  §2.8.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix InnerProductSpace
  TauCeti.Probability
open scoped Laplacian

namespace TauCeti.Examples.CircularLaw

/-! ### Logarithmic potentials -/

/-- The logarithmic potential of the point mass at `0` is `log ‖z‖`. -/
example (z : ℂ) : (Measure.dirac 0).logarithmicPotential z = Real.log ‖z‖ := by
  simp

/-- Inside the unit disc the potential of the circular law is `(‖z‖² - 1)/2`. -/
example {z : ℂ} (hz : ‖z‖ < 1) :
    circularLaw.logarithmicPotential z = (‖z‖ ^ 2 - 1) / 2 :=
  logarithmicPotential_circularLaw_of_norm_lt_one hz

/-- Outside the unit disc the potential of the circular law is `log ‖z‖`, the potential of the
point mass at `0`. -/
example {z : ℂ} (hz : 1 ≤ ‖z‖) :
    circularLaw.logarithmicPotential z = (Measure.dirac 0).logarithmicPotential z := by
  rw [logarithmicPotential_circularLaw_of_one_le_norm hz, Measure.logarithmicPotential_dirac,
    sub_zero]

/-- Inside the unit disc, the Laplacian of the potential of the circular law is `2π` times its
density `π⁻¹` (see `TauCeti.Probability.circularLaw_eq_smul_restrict`). -/
example {z : ℂ} (hz : ‖z‖ < 1) :
    Δ circularLaw.logarithmicPotential z = 2 * Real.pi * Real.pi⁻¹ := by
  rw [laplacian_logarithmicPotential_circularLaw_of_norm_lt_one hz,
    mul_inv_cancel_right₀ Real.pi_ne_zero]

/-- Outside the closed unit disc, where the circular law has density `0`, its potential has
Laplacian `0`. -/
example {z : ℂ} (hz : 1 < ‖z‖) : Δ circularLaw.logarithmicPotential z = 0 :=
  (harmonicAt_logarithmicPotential_circularLaw_of_one_lt_norm hz).2.self_of_nhds

/-! ### A diagonal matrix of size two -/

/-- The potential of the eigenvalue measure of `diag(a, b)` averages the logarithmic kernels at
`a` and `b`. -/
theorem logarithmicPotential_eigenvalueMeasure_diagonal_fin_two (a b z : ℂ) :
    ((diagonal ![a, b]).eigenvalueMeasure : Measure ℂ).logarithmicPotential z =
      (Real.log ‖a - z‖ + Real.log ‖b - z‖) / 2 := by
  rw [Measure.logarithmicPotential_def, integral_eigenvalueMeasure_diagonal, Fin.sum_univ_two]
  simp [norm_sub_rev z, div_eq_inv_mul]

/-- Off the spectrum `{a, b}`, the potential of the eigenvalue measure of `diag(a, b)` is half the
logarithm of `‖det (diag(a, b) - z • 1)‖`, as the hermitization identity predicts. -/
example {a b z : ℂ} (ha : a ≠ z) (hb : b ≠ z) :
    ((diagonal ![a, b]).eigenvalueMeasure : Measure ℂ).logarithmicPotential z =
      Real.log ‖(diagonal ![a, b] - z • 1).det‖ / 2 := by
  have hz : z ∉ spectrum ℂ (diagonal ![a, b]) := by
    simp [ha.symm, hb.symm]
  rw [logarithmicPotential_eigenvalueMeasure_eq_log_norm_det _ hz]
  simp [div_eq_inv_mul]

/-! ### Complex Ginibre matrices of size one -/

/-- A complex matrix of size one has the Dirac mass at its entry as eigenvalue measure. -/
example (A : Matrix (Fin 1) (Fin 1) ℂ) :
    (A.eigenvalueMeasure : Measure ℂ) = Measure.dirac (A 0 0) := by
  rw [eigenvalueMeasure_of_subsingleton A 0, Measure.coe_toProbabilityMeasure]

/-- The expected eigenvalue measure of a complex Ginibre matrix of size one is the law of its
entry, the standard proper complex Gaussian. -/
theorem bind_eigenvalueMeasure_ginibreComplex_one :
    (ginibreComplex 1 1).bind (fun A ↦ (A.eigenvalueMeasure : Measure ℂ)) =
      properComplexGaussianScalar := by
  have hentry := (hasLaw_ginibreComplex_iff.mp (HasLaw.id (μ := ginibreComplex 1 1))).2 0 0
  simp_rw [eigenvalueMeasure_of_subsingleton _ (0 : Fin 1), Measure.coe_toProbabilityMeasure]
  rw [Measure.bind_dirac_eq_map _ (by fun_prop)]
  exact hentry.map_eq

/-- The expected eigenvalue measure of a complex Ginibre matrix of size one has density
`π⁻¹ exp(-‖z‖²)`. -/
example :
    (ginibreComplex 1 1).bind (fun A ↦ (A.eigenvalueMeasure : Measure ℂ)) =
      volume.withDensity (fun z : ℂ ↦ ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi)) := by
  rw [bind_eigenvalueMeasure_ginibreComplex_one, properComplexGaussianScalar_eq_withDensity]

/-- The expected eigenvalue measure of a complex Ginibre matrix of size one is supported on the
whole plane, while the circular law is supported on the closed unit disc, so it is not the
circular law. -/
theorem bind_eigenvalueMeasure_ginibreComplex_one_ne_circularLaw :
    (ginibreComplex 1 1).bind (fun A ↦ (A.eigenvalueMeasure : Measure ℂ)) ≠ circularLaw := by
  intro h
  have hsupp := congrArg Measure.support h
  rw [bind_eigenvalueMeasure_ginibreComplex_one, support_properComplexGaussianScalar,
    circularLaw_def, support_uniformBallMeasure] at hsupp
  have h2 : (2 : ℂ) ∈ Metric.closedBall 0 1 := hsupp ▸ Set.mem_univ _
  norm_num at h2

end TauCeti.Examples.CircularLaw
