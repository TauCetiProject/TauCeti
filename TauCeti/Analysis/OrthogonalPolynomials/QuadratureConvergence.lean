/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import TauCeti.Analysis.OrthogonalPolynomials.GaussQuadrature
import TauCeti.NumericalAnalysis.Quadrature.Steklov

/-!
# Convergence of Gauss quadrature

Let `μ` be an orthogonality measure concentrated on a bounded interval `[a, b]`, and let
`x_i` and `w_i` be the zeros of the monic orthogonal polynomial `p_n` and the Christoffel numbers.
For every function `f` continuous on `[a, b]`, the Gauss quadrature sums `Σ_i w_i f(x_i)`
converge to `∫ f dμ` as `n → ∞`. Equivalently, the Gauss measures `Σ_i w_i δ_{x_i}` converge
weakly to `μ`.

This is an instance of Steklov's theorem `TauCeti.tendsto_sum_of_nonneg_of_exact`: the nodes lie in
`(a, b)` (`IsOrthogonalityMeasure.zeros_mem_Ioo`), the weights are positive
(`IsOrthogonalityMeasure.christoffelNumber_pos`), and the `n`-point rule is exact for every
polynomial of degree less than `2n` (`IsOrthogonalityMeasure.integral_eq_sum_christoffelNumber`).

## Main results

* `TauCeti.OrthogonalPolynomials.IsOrthogonalityMeasure.tendsto_gauss_quadrature`: the quadrature
  sums of a function continuous on `[a, b]` converge to its integral.
* `TauCeti.OrthogonalPolynomials.IsOrthogonalityMeasure.tendsto_gaussMeasure`: the Gauss measures
  converge weakly to `μ`.

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999,
  Theorem 5.3.3, p. 251.
* G. Szegő, *Orthogonal Polynomials*, 4th ed., AMS Colloquium Publications 23, 1975,
  Theorem 15.2.2, p. 349.
-/

public section

open MeasureTheory Polynomial Filter Topology Set

namespace TauCeti.OrthogonalPolynomials.IsOrthogonalityMeasure

variable {μ : Measure ℝ} (hμ : IsOrthogonalityMeasure μ) {a b : ℝ}
  (hab : ∀ᵐ x ∂μ, x ∈ Icc a b)
include hμ hab

/-- **Convergence of Gauss quadrature** (Andrews–Askey–Roy, Theorem 5.3.3). If an orthogonality
measure `μ` is concentrated on `[a, b]` and `f` is continuous on `[a, b]`, the Gauss quadrature
sums `Σ_i w_i f(x_i)` at the zeros `x_i` of `monic μ n` converge to `∫ f dμ` as `n → ∞`. -/
theorem tendsto_gauss_quadrature {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n => ∑ i, christoffelNumber μ n i * f (zeros μ n i)) atTop
      (𝓝 (∫ x, f x ∂μ)) := by
  have := hμ.isFiniteMeasure
  refine tendsto_sum_of_nonneg_of_exact hab
    (.of_forall fun n i => Ioo_subset_Icc_self (hμ.zeros_mem_Ioo hab n i))
    (.of_forall fun n i => (hμ.christoffelNumber_pos n i).le) (fun q => ?_) hf
  filter_upwards [eventually_gt_atTop q.natDegree] with n hn
  exact hμ.integral_eq_sum_christoffelNumber (by omega)

/-- **The Gauss measures converge weakly.** If an orthogonality measure `μ` is concentrated on
`[a, b]`, its `n`-point Gauss measures `Σ_i w_i δ_{x_i}` converge weakly to `μ` as `n → ∞`. -/
theorem tendsto_gaussMeasure :
    Tendsto (β := FiniteMeasure ℝ) (fun n => ⟨gaussMeasure μ n, inferInstance⟩) atTop
      (𝓝 ⟨μ, hμ.isFiniteMeasure⟩) := by
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
  simp only [FiniteMeasure.toMeasure_mk, hμ.integral_gaussMeasure, smul_eq_mul]
  exact hμ.tendsto_gauss_quadrature hab f.continuous.continuousOn

end TauCeti.OrthogonalPolynomials.IsOrthogonalityMeasure
