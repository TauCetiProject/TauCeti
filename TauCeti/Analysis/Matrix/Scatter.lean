/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.CenteredScatter
public import TauCeti.Analysis.Matrix.EuclideanLin.QuadraticForm
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Scatter matrices of finite samples

`TauCeti.scatterMatrix x` is the matrix of the centered scatter operator
`TauCeti.centeredScatter ℝ x`. It is the sum of the outer products of the centered observations,
and is symmetric and positive semidefinite. The uncentered, normalized analogue is
`TauCeti.sampleSecondMoment`.

`TauCeti.scatterMatrix_eq_sum_sub` expresses scatter using uncentered outer products and the
sample mean. `TauCeti.sum_euclideanQuadForm_sub` centers a sum of quadratic forms at that mean;
this identity is used in Gaussian maximum likelihood estimation.

## References

* T. W. Anderson, *An Introduction to Multivariate Statistical Analysis*, 3rd ed., Wiley, 2003,
  Lemma 3.2.1 and Lemma 3.2.2, pp. 68-69.

Adapted from B. Braams, `lean-CKSD` (https://github.com/bjbraams/lean-CKSD).
-/

public section

open Matrix InnerProductSpace
open scoped RealInnerProductSpace

namespace TauCeti

variable {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]

/-- The scatter matrix `∑ᵢ (xᵢ - a) (xᵢ - a)ᵀ` of a finite sample in Euclidean space, where
`a` is the sample mean: the matrix of the centered scatter operator. Divided by the sample size
it is the maximum likelihood estimate of the covariance. -/
noncomputable def scatterMatrix (x : ι → EuclideanSpace ℝ d) : Matrix d d ℝ :=
  (toEuclideanCLM (𝕜 := ℝ)).symm (centeredScatter ℝ x)

/-- The scatter matrix is the matrix of the centered scatter operator. -/
theorem scatterMatrix_def (x : ι → EuclideanSpace ℝ d) :
    scatterMatrix x = (toEuclideanCLM (𝕜 := ℝ)).symm (centeredScatter ℝ x) :=
  (rfl)

/-- The operator of the scatter matrix is the centered scatter operator. -/
@[simp]
theorem toEuclideanCLM_scatterMatrix (x : ι → EuclideanSpace ℝ d) :
    toEuclideanCLM (𝕜 := ℝ) (scatterMatrix x) = centeredScatter ℝ x :=
  StarAlgEquiv.apply_symm_apply _ _

/-- The entries of the scatter matrix. -/
theorem scatterMatrix_apply (x : ι → EuclideanSpace ℝ d) (j k : d) :
    scatterMatrix x j k =
      ∑ i, (x i j - finiteMean ℝ x j) * (x i k - finiteMean ℝ x k) := by
  simp [scatterMatrix_def, EuclideanSpace.inner_single_right, mul_comm]

/-- The scatter matrix as a sum of rank-one matrices. -/
theorem scatterMatrix_eq_sum_vecMulVec (x : ι → EuclideanSpace ℝ d) :
    scatterMatrix x =
      ∑ i, vecMulVec (x i - finiteMean ℝ x).ofLp (x i - finiteMean ℝ x).ofLp := by
  apply toEuclideanLin.injective
  rw [← coe_toEuclideanCLM_eq_toEuclideanLin, toEuclideanCLM_scatterMatrix]
  apply toEuclideanLin.symm.injective
  simp only [centeredScatter_def, ContinuousLinearMap.toLinearMap_sum, map_sum,
    InnerProductSpace.symm_toEuclideanLin_rankOne, LinearEquiv.symm_apply_apply, star_trivial]

/-- The scatter matrix is positive semidefinite. -/
theorem posSemidef_scatterMatrix (x : ι → EuclideanSpace ℝ d) : (scatterMatrix x).PosSemidef := by
  rw [scatterMatrix_eq_sum_vecMulVec]
  exact Matrix.posSemidef_sum _ fun i _ ↦ by
    simpa using posSemidef_vecMulVec_self_star (x i - finiteMean ℝ x).ofLp

/-- The scatter matrix is symmetric. -/
theorem isSymm_scatterMatrix (x : ι → EuclideanSpace ℝ d) : (scatterMatrix x).IsSymm :=
  (posSemidef_scatterMatrix x).isHermitian.isSymm

/-- The scatter matrix of a sample is the sum of the rank-one matrices `xᵢ xᵢᵀ` less the sample
size times the rank-one matrix `a aᵀ` of the sample mean `a`. -/
theorem scatterMatrix_eq_sum_sub (x : ι → EuclideanSpace ℝ d) :
    scatterMatrix x = ∑ i, vecMulVec (x i).ofLp (x i).ofLp -
      (Fintype.card ι : ℝ) • vecMulVec (finiteMean ℝ x).ofLp (finiteMean ℝ x).ofLp := by
  have h := congrArg (fun T : EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d ↦
    toEuclideanLin.symm T.toLinearMap)
    (sum_rankOne_sub_eq_centeredScatter_add (𝕜 := ℝ) x 0)
  simp only [centeredScatter_def, ContinuousLinearMap.toLinearMap_sum,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    map_sum, map_add, map_smul, InnerProductSpace.symm_toEuclideanLin_rankOne,
    star_trivial, sub_zero] at h
  rw [← scatterMatrix_eq_sum_vecMulVec] at h
  exact eq_sub_of_add_eq h.symm

/-- The scatter matrix of a sample of at most one point is zero. -/
@[simp]
theorem scatterMatrix_of_subsingleton [Subsingleton ι] (x : ι → EuclideanSpace ℝ d) :
    scatterMatrix x = 0 := by
  ext j k
  rw [scatterMatrix_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h : x i - finiteMean ℝ x = 0 := by
    rw [← Fintype.sum_subsingleton (fun i ↦ x i - finiteMean ℝ x) i]
    exact sum_sub_finiteMean x
  have hj : x i j - finiteMean ℝ x j = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ d ↦ v j) h
  rw [hj, zero_mul]

/-- **Centering a sum of quadratic forms.** The sum of the quadratic forms of `B` at the
deviations of a sample from a point `m` is the trace pairing of the scatter matrix with `B`,
plus the sample size times the quadratic form at the deviation of the sample mean from `m`. -/
theorem sum_euclideanQuadForm_sub (x : ι → EuclideanSpace ℝ d) (m : EuclideanSpace ℝ d)
    (B : Matrix d d ℝ) :
    ∑ i, euclideanQuadForm B (x i - m) =
      (scatterMatrix x * B).trace +
        Fintype.card ι * euclideanQuadForm B (finiteMean ℝ x - m) := by
  have h := congrArg (fun T : EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d ↦
    toEuclideanLin.symm T.toLinearMap)
    (sum_rankOne_sub_eq_centeredScatter_add (𝕜 := ℝ) x m)
  simp only [centeredScatter_def, ContinuousLinearMap.toLinearMap_sum,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    map_sum, map_add, map_smul, InnerProductSpace.symm_toEuclideanLin_rankOne,
    star_trivial] at h
  rw [← scatterMatrix_eq_sum_vecMulVec] at h
  have htr (v : EuclideanSpace ℝ d) :
      (vecMulVec v.ofLp v.ofLp * B).trace = euclideanQuadForm B v := by
    rw [trace_mul_comm, mul_vecMulVec, trace_vecMulVec,
      euclideanQuadForm_eq_dotProduct, dotProduct_comm]
  simp_rw [← htr]
  rw [← trace_sum, ← Matrix.sum_mul, h, add_mul, smul_mul, trace_add, trace_smul, smul_eq_mul]

end TauCeti
