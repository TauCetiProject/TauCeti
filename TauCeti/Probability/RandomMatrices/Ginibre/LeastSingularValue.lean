/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.InnerProductSpace.SingularValues.Least
public import TauCeti.Analysis.Matrix.RowMajor
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.RowMajor.L2OpNorm
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.RandomMatrices.Ginibre.Gordon

/-!
# The smallest singular value of a Gaussian matrix

Let `G` be an `m × n` matrix with independent standard Gaussian entries and `n ≥ 1`. Its
smallest singular value `s_min(G) = min {‖G u‖ : ‖u‖ = 1}` satisfies

  `E s_min(G) ≥ E ‖h‖ - E ‖g‖ ≥ √m - √n` when `m ≥ n`,

where `h` and `g` are standard Gaussian vectors of `ℝᵐ` and `ℝⁿ`. The two outer terms compare for
every `m`: for `m < n` the smallest singular value is `0` and `√m - √n` is negative. The matrix is
`EuclideanSpace.toMatrix x` for `x` with the standard Gaussian law of `EuclideanSpace ℝ (m × n)`,
and `s_min` is `LinearMap.minimalStretch`, the last of the `n` singular values.

## Main results

* `TauCeti.Probability.integrable_minimalStretch_toMatrix`: the smallest singular value of
  a real or complex matrix is integrable for every Gaussian law of the matrix, of any mean and
  covariance.
* `TauCeti.Probability.integral_norm_sub_integral_norm_le_integral_minimalStretch`:
  `E ‖h‖ - E ‖g‖ ≤ E s_min(G)`, for all `m` and all `n ≥ 1`.
* `TauCeti.Probability.sqrt_sub_sqrt_le_integral_minimalStretch`: `√m - √n ≤ E s_min(G)`, and
  `TauCeti.Probability.sqrt_sub_sqrt_le_integral_iInf_sphere`, the same bound for the infimum of
  `‖G u‖` over the unit sphere.

The first inequality is Gordon's bound
`TauCeti.Probability.integral_norm_sub_gaussianWidth_le_integral_iInf` for the whole unit sphere of
`ℝⁿ`, whose Gaussian width is `E ‖g‖`. The second holds because `√k - E ‖g_k‖`, for `g_k` standard
Gaussian in `ℝᵏ`, does not increase with `k ≥ 1`
(`TauCeti.Probability.sqrt_finrank_sub_sqrt_finrank_le_integral_norm_stdGaussian_sub`).

## References

* K. R. Davidson and S. J. Szarek, *Local operator theory, random matrices and Banach spaces*,
  Handbook of the Geometry of Banach Spaces, vol. 1, 2001, pp. 317–366, Theorem II.13, lower
  estimate (Section IIc, pp. 39–43 of the authors' preprint). There the entries have variance the
  reciprocal of the larger dimension, and the smaller dimension is the number of columns; here the
  entries are standard and the shape is arbitrary.
* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018,
  Exercise 7.3.4, p. 170.
-/

public section

open EuclideanSpace MeasureTheory Metric ProbabilityTheory

namespace TauCeti.Probability

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator in
/-- The smallest singular value of a real or complex matrix with jointly Gaussian entries, of any
mean and covariance, is integrable. -/
theorem integrable_minimalStretch_toMatrix {𝕜 : Type*} [RCLike 𝕜]
    {μ : Measure (EuclideanSpace 𝕜 (m × n))} [IsGaussian μ] :
    Integrable (fun x ↦ (toMatrix x).toEuclideanLin.minimalStretch) μ := by
  have hiso := Matrix.isometry_toEuclideanLin_trans_toContinuousLinearMap (𝕜 := 𝕜) (m := m) (n := n)
  simpa only [Function.comp_def, LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap] using
    IsGaussian.integrable_of_lipschitzWith (μ := μ)
      ((LinearMap.lipschitzWith_minimalStretch.comp hiso.lipschitzWith).comp
        lipschitzWith_toMatrix_l2_opNorm)

/-- **Smallest singular value of a Gaussian matrix**, Gaussian-mean form (Davidson–Szarek, proof of
Theorem II.13). For `n ≥ 1`, every `m` and an `m × n` matrix `G` with independent standard Gaussian
entries, the expected smallest singular value of `G` is at least `E ‖h‖ - E ‖g‖`, where `h` and `g`
are standard Gaussian vectors of `ℝᵐ` and `ℝⁿ`. For `m ≥ n` this is at least as sharp as
the bound `√m - √n`. -/
theorem integral_norm_sub_integral_norm_le_integral_minimalStretch [Nonempty n] :
    (∫ h, ‖h‖ ∂stdGaussian (EuclideanSpace ℝ m)) - ∫ g, ‖g‖ ∂stdGaussian (EuclideanSpace ℝ n) ≤
      ∫ x, (toMatrix x).toEuclideanLin.minimalStretch ∂stdGaussian (EuclideanSpace ℝ (m × n)) := by
  simpa only [Set.gaussianWidth_sphere, LinearMap.iInf_sphere_norm_apply_eq_minimalStretch] using
    integral_norm_sub_gaussianWidth_le_integral_iInf (m := m) (n := n)
      (NormedSpace.sphere_nonempty.mpr zero_le_one) (subset_refl (sphere 0 1))

/-- **Smallest singular value of a Gaussian matrix** (Davidson–Szarek, Theorem II.13; Vershynin,
Exercise 7.3.4). For `n ≥ 1` and every `m`, an `m × n` matrix with independent standard Gaussian
entries has expected smallest singular value at least `√m - √n`. -/
theorem sqrt_sub_sqrt_le_integral_minimalStretch [Nonempty n] :
    √(Fintype.card m) - √(Fintype.card n) ≤
      ∫ x, (toMatrix x).toEuclideanLin.minimalStretch ∂stdGaussian (EuclideanSpace ℝ (m × n)) := by
  rcases le_total (Fintype.card n) (Fintype.card m) with h | h
  · refine le_trans ?_ integral_norm_sub_integral_norm_le_integral_minimalStretch
    simpa using sqrt_finrank_sub_sqrt_finrank_le_integral_norm_stdGaussian_sub
      (E := EuclideanSpace ℝ m) (F := EuclideanSpace ℝ n) Module.finrank_pos (by simpa using h)
  · exact (sub_nonpos.mpr (Real.sqrt_le_sqrt (by exact_mod_cast h))).trans
      (integral_nonneg fun _ ↦ LinearMap.minimalStretch_nonneg _)

/-- For `n ≥ 1` and every `m`, an `m × n` matrix `G` with independent standard Gaussian entries
satisfies `√m - √n ≤ E inf_{‖u‖ = 1} ‖G u‖`: the bound
`TauCeti.Probability.sqrt_sub_sqrt_le_integral_minimalStretch` with the smallest singular value
written as an infimum over the unit sphere of `ℝⁿ`. -/
theorem sqrt_sub_sqrt_le_integral_iInf_sphere [Nonempty n] :
    √(Fintype.card m) - √(Fintype.card n) ≤
      ∫ x, ⨅ u : sphere (0 : EuclideanSpace ℝ n) 1, ‖(toMatrix x).toEuclideanLin u‖
        ∂stdGaussian (EuclideanSpace ℝ (m × n)) := by
  simpa only [LinearMap.iInf_sphere_norm_apply_eq_minimalStretch] using
    sqrt_sub_sqrt_le_integral_minimalStretch (m := m) (n := n)

end TauCeti.Probability
