/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Probability.RandomMatrices.Ginibre.Gordon
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.HasLaw
import TauCeti.Probability.RandomProjection.Gaussian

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
  -- The entries of `G` are independent standard Gaussians, so those of `G u` are independent
  -- with law `N(0, ‖u‖²)`.
  obtain ⟨hind, hlaw⟩ := hasLaw_pi_iff.1 (measurePreserving_ofLp_stdGaussian (ι := m × n)).hasLaw
  have hGu := hasLaw_mulVec_pi_gaussianReal (R := fun x : EuclideanSpace ℝ (m × n) ↦ toMatrix x)
    u.ofLp (by simpa only [toMatrix_apply] using hind) (by simpa only [toMatrix_apply] using hlaw)
  have hlp : HasLaw (fun x : EuclideanSpace ℝ (m × n) ↦ (toMatrix x).toEuclideanLin u)
      ((stdGaussian (EuclideanSpace ℝ m)).map fun z ↦ ‖u‖ • z) (stdGaussian _) := by
    have h := (HasLaw.mk (by fun_prop) (map_toLp_pi_gaussianReal_zero _)).comp hGu
    rwa [dotProduct_ofLp_self, Real.coe_toNNReal _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg u)] at h
  refine (hlp.integral_comp (f := fun y ↦ ‖y‖) (by fun_prop)).trans ?_
  rw [integral_map (by fun_prop) (by fun_prop)]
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
