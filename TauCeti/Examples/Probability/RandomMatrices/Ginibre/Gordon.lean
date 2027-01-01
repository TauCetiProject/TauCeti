/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Probability.RandomMatrices.Ginibre.Gordon
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Isotropic

/-!
# Examples: Gordon's lower bound on subsets of the sphere

Checks for the bound `E ‖h‖ - w(K) ≤ E inf_{u ∈ K} ‖G u‖` of
`TauCeti.Probability.integral_norm_sub_gaussianWidth_le_integral_iInf`, where `G` is an `m × n`
matrix of independent standard Gaussians, `h` a standard Gaussian vector of `ℝᵐ`, `K` a nonempty set
of unit vectors of `ℝⁿ` and `w` the Gaussian width.

* For a fixed vector `u`, `G u` has the law of `‖u‖ h`, so `E ‖G u‖ = ‖u‖ E ‖h‖`. For `K = {u}`,
  a set of width `0`, the bound is therefore an equality.
* The vectors of `K` have to be unit vectors: for `K = {0}` the bound fails as soon as `m ≥ 1`.

## References

* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018, Section 7.3.
-/

public section

open EuclideanSpace MeasureTheory ProbabilityTheory TauCeti.Probability

namespace TauCeti.Examples.GinibreGordon

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- For a fixed vector `u` and a standard Gaussian matrix `G`, `E ‖G u‖ = ‖u‖ E ‖h‖` with `h` a
standard Gaussian vector of the target space. -/
theorem integral_norm_toEuclideanLin_toMatrix (u : EuclideanSpace ℝ n) :
    ∫ x, ‖(toMatrix x).toEuclideanLin u‖ ∂stdGaussian (EuclideanSpace ℝ (m × n)) =
      ‖u‖ * ∫ h, ‖h‖ ∂stdGaussian (EuclideanSpace ℝ m) := by
  classical
  -- As a linear function of the entries, `G u` has the matrix `A`, with `A Aᵀ = ‖u‖² I`.
  let A : Matrix m (m × n) ℝ := Matrix.of fun i q ↦ if i = q.1 then u q.2 else 0
  have hA (x : EuclideanSpace ℝ (m × n)) : (toMatrix x).toEuclideanLin u = A.toEuclideanLin x := by
    ext i
    simp [A, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_comm]
  have hAA : A * A.transpose = ‖u‖ ^ 2 • (1 : Matrix m m ℝ) := by
    ext i j
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [A, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, pow_two]
  simp_rw [hA]
  rw [A.integral_comp_toEuclideanLin_stdGaussian (f := fun y ↦ ‖y‖) (by fun_prop), hAA,
    EuclideanSpace.multivariateGaussian_sq_smul_one_eq_map_stdGaussian,
    integral_map (by fun_prop) (by fun_prop)]
  simp [norm_smul, integral_const_mul]

/-- For a single unit vector the bound is an equality. -/
example {u : EuclideanSpace ℝ n} (hu : ‖u‖ = 1) :
    (∫ h, ‖h‖ ∂stdGaussian (EuclideanSpace ℝ m)) - ({u} : Set (EuclideanSpace ℝ n)).gaussianWidth =
      ∫ x, ⨅ v : ({u} : Set (EuclideanSpace ℝ n)), ‖(toMatrix x).toEuclideanLin v‖
        ∂stdGaussian (EuclideanSpace ℝ (m × n)) := by
  simp [integral_norm_toEuclideanLin_toMatrix, hu]

/-- The hypothesis that `K` consists of unit vectors is needed: for `K = {0}` the left side is
`E ‖h‖ > 0` and the right side is `0`. -/
example [Nonempty m] :
    ∫ x, ⨅ v : ({0} : Set (EuclideanSpace ℝ n)), ‖(toMatrix x).toEuclideanLin v‖
        ∂stdGaussian (EuclideanSpace ℝ (m × n)) <
      (∫ h, ‖h‖ ∂stdGaussian (EuclideanSpace ℝ m)) -
        ({0} : Set (EuclideanSpace ℝ n)).gaussianWidth := by
  have h : 0 < ∫ h, ‖h‖ ∂stdGaussian (EuclideanSpace ℝ m) :=
    (Real.sqrt_nonneg _).trans_lt (integral_norm_stdGaussian_mem_Ioo
      (by simpa using Nat.succ_le_of_lt Fintype.card_pos)).1
  simpa using h

end TauCeti.Examples.GinibreGordon
