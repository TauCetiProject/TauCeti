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
  ext j k
  simp [scatterMatrix_apply, Matrix.sum_apply, vecMulVec_apply]

/-- The scatter matrix is positive semidefinite. -/
theorem posSemidef_scatterMatrix (x : ι → EuclideanSpace ℝ d) : (scatterMatrix x).PosSemidef := by
  rw [scatterMatrix_eq_sum_vecMulVec]
  exact Matrix.posSemidef_sum _ fun i _ ↦ by
    simpa using posSemidef_vecMulVec_self_star (x i - finiteMean ℝ x).ofLp

/-- The scatter matrix is symmetric. -/
theorem isSymm_scatterMatrix (x : ι → EuclideanSpace ℝ d) : (scatterMatrix x).IsSymm :=
  (posSemidef_scatterMatrix x).isHermitian

/-- The scatter matrix of a sample is the sum of the rank-one matrices `xᵢ xᵢᵀ` less the sample
size times the rank-one matrix `a aᵀ` of the sample mean `a`. -/
theorem scatterMatrix_eq_sum_sub (x : ι → EuclideanSpace ℝ d) :
    scatterMatrix x = ∑ i, vecMulVec (x i).ofLp (x i).ofLp -
      (Fintype.card ι : ℝ) • vecMulVec (finiteMean ℝ x).ofLp (finiteMean ℝ x).ofLp := by
  have hs (j : d) : ∑ i, x i j = Fintype.card ι * finiteMean ℝ x j := by
    simpa using congrArg (fun v : EuclideanSpace ℝ d ↦ v j)
      (sum_eq_card_smul_finiteMean (R := ℝ) x)
  ext j k
  rw [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, scatterMatrix_apply]
  simp only [vecMulVec_apply, smul_eq_mul, mul_sub, sub_mul, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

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
  have hx : ∀ i, x i - m = (x i - finiteMean ℝ x) + (finiteMean ℝ x - m) := fun i ↦ by abel
  have htr : (scatterMatrix x * B).trace =
      ∑ i, euclideanQuadForm B (x i - finiteMean ℝ x) := by
    rw [trace_mul_comm, scatterMatrix_eq_sum_vecMulVec, Matrix.mul_sum, trace_sum]
    simp_rw [mul_vecMulVec, trace_vecMulVec, euclideanQuadForm_eq_dotProduct, dotProduct_comm]
  rw [htr]
  simp_rw [hx, euclideanQuadForm_def, map_add, inner_add_left, inner_add_right]
  simp only [Finset.sum_add_distrib, ← sum_inner, ← inner_sum, ← map_sum,
    sum_sub_finiteMean, map_zero, inner_zero_right, inner_zero_left, add_zero, zero_add,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_left]

end TauCeti
