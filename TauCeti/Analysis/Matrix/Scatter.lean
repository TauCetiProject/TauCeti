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
`TauCeti.scatterMatrix_sub_finiteMean_fiber` identifies the sum of the scatter matrices of the
groups of a sample, its within-group scatter matrix, with the scatter matrix of the sample centred
at its group means.

`TauCeti.scatterMatrix_eq_sum_scatterMatrix_fiber_add_sum_vecMulVec` splits the scatter matrix of
a sample divided into groups into the within-group scatter, the sum of the scatter matrices of the
groups, and the between-group scatter of the group means. For two groups with `n₁` and `n₀` points
and means `m₁` and `m₀`, `TauCeti.scatterMatrix_eq_sum_scatterMatrix_fiber_add_vecMulVec` writes
the between-group scatter as `n₁ n₀ / n · (m₁ - m₀) (m₁ - m₀)ᵀ`; this is the relation between the
total and the within-class scatter matrices in two-class linear discriminant analysis.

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

/-- The sum of outer products about a point is the scatter matrix plus the sample size times
the outer product of the displacement of the mean from that point. -/
theorem sum_vecMulVec_sub_eq_scatterMatrix_add (x : ι → EuclideanSpace ℝ d)
    (m : EuclideanSpace ℝ d) :
    ∑ i, vecMulVec (x i - m).ofLp (x i - m).ofLp =
      scatterMatrix x + (Fintype.card ι : ℝ) •
        vecMulVec (finiteMean ℝ x - m).ofLp (finiteMean ℝ x - m).ofLp := by
  have h := congrArg (fun T : EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d ↦
    toEuclideanLin.symm T.toLinearMap)
    (sum_rankOne_sub_eq_centeredScatter_add (𝕜 := ℝ) x m)
  simp only [centeredScatter_def, ContinuousLinearMap.toLinearMap_sum,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    map_sum, map_add, map_smul, InnerProductSpace.symm_toEuclideanLin_rankOne,
    star_trivial] at h
  rwa [← scatterMatrix_eq_sum_vecMulVec] at h

section Fiber

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The between-within decomposition of the scatter matrix.** Split a finite sample `x` into the
fibres of a map `g`. Its scatter matrix is the sum of the scatter matrices of the fibres, each
about its own mean (the within-group scatter), plus the sum over the fibres of their sizes times
the outer products of the displacements of their means from the mean of `x` (the between-group
scatter). -/
theorem scatterMatrix_eq_sum_scatterMatrix_fiber_add_sum_vecMulVec (g : ι → κ)
    (x : ι → EuclideanSpace ℝ d) :
    scatterMatrix x =
      ∑ k, scatterMatrix (fun i : {i // g i = k} ↦ x i) +
        ∑ k, (Fintype.card {i // g i = k} : ℝ) •
          vecMulVec (finiteMean ℝ (fun i : {i // g i = k} ↦ x i) - finiteMean ℝ x).ofLp
            (finiteMean ℝ (fun i : {i // g i = k} ↦ x i) - finiteMean ℝ x).ofLp := by
  rw [← Finset.sum_add_distrib, scatterMatrix_eq_sum_vecMulVec, ← Fintype.sum_fiberwise g]
  exact Finset.sum_congr rfl fun k _ ↦ sum_vecMulVec_sub_eq_scatterMatrix_add _ _

/-- **The between-within decomposition of the scatter matrix for two groups.** Split a finite
sample `x` into the points with `g i = true`, `n₁` of them with mean `m₁`, and the points with
`g i = false`, `n₀` of them with mean `m₀`. Its scatter matrix is the sum of the scatter matrices
of the two groups plus `n₁ n₀ / n` times `(m₁ - m₀) (m₁ - m₀)ᵀ`, where `n` is the size of `x`.
When a group is empty both the factor `n₁ n₀ / n` and its contribution vanish. -/
theorem scatterMatrix_eq_sum_scatterMatrix_fiber_add_vecMulVec (g : ι → Bool)
    (x : ι → EuclideanSpace ℝ d) :
    scatterMatrix x =
      ∑ b, scatterMatrix (fun i : {i // g i = b} ↦ x i) +
        ((Fintype.card {i // g i = true} * Fintype.card {i // g i = false} : ℝ) /
            Fintype.card ι) •
          vecMulVec
            (finiteMean ℝ (fun i : {i // g i = true} ↦ x i) -
              finiteMean ℝ (fun i : {i // g i = false} ↦ x i)).ofLp
            (finiteMean ℝ (fun i : {i // g i = true} ↦ x i) -
              finiteMean ℝ (fun i : {i // g i = false} ↦ x i)).ofLp := by
  have h := congrArg (toEuclideanCLM (𝕜 := ℝ)).symm
    (centeredScatter_eq_sum_centeredScatter_fiber_add_rankOne (𝕜 := ℝ) g x)
  simpa only [map_add, map_sum, map_smul, toEuclideanCLM_symm_rankOne, star_trivial,
    ← scatterMatrix_def] using h

end Fiber

/-- The scatter matrix of a sample is the sum of the rank-one matrices `xᵢ xᵢᵀ` less the sample
size times the rank-one matrix `a aᵀ` of the sample mean `a`. -/
theorem scatterMatrix_eq_sum_sub (x : ι → EuclideanSpace ℝ d) :
    scatterMatrix x = ∑ i, vecMulVec (x i).ofLp (x i).ofLp -
      (Fintype.card ι : ℝ) • vecMulVec (finiteMean ℝ x).ofLp (finiteMean ℝ x).ofLp := by
  have h := sum_vecMulVec_sub_eq_scatterMatrix_add x 0
  simp only [sub_zero] at h
  exact eq_sub_of_add_eq h.symm

/-- **The within-group scatter matrix.** For a sample split into groups, the fibres of a map
`g`, the sum of the scatter matrices of the groups is the scatter matrix of the sample centred at
its group means, `∑ᵢ (xᵢ - m_{g i}) (xᵢ - m_{g i})ᵀ`. -/
theorem scatterMatrix_sub_finiteMean_fiber {κ : Type*} [Fintype κ] [DecidableEq κ] (g : ι → κ)
    (x : ι → EuclideanSpace ℝ d) :
    scatterMatrix (fun i ↦ x i - finiteMean ℝ fun j : {j // g j = g i} ↦ x j) =
      ∑ k, scatterMatrix fun i : {i // g i = k} ↦ x i := by
  simp only [scatterMatrix_def, centeredScatter_sub_finiteMean_fiber, map_sum]

/-- The scatter matrix of a sample of at most one point is zero. -/
@[simp]
theorem scatterMatrix_of_subsingleton [Subsingleton ι] (x : ι → EuclideanSpace ℝ d) :
    scatterMatrix x = 0 := by
  have h (i : ι) : x i - finiteMean ℝ x = 0 := by
    rw [← Fintype.sum_subsingleton (fun i ↦ x i - finiteMean ℝ x) i]
    exact sum_sub_finiteMean x
  rw [scatterMatrix_eq_sum_vecMulVec]
  simp [h]

/-- **Centering a sum of quadratic forms.** The sum of the quadratic forms of `B` at the
deviations of a sample from a point `m` is the trace pairing of the scatter matrix with `B`,
plus the sample size times the quadratic form at the deviation of the sample mean from `m`. -/
theorem sum_euclideanQuadForm_sub (x : ι → EuclideanSpace ℝ d) (m : EuclideanSpace ℝ d)
    (B : Matrix d d ℝ) :
    ∑ i, euclideanQuadForm B (x i - m) =
      (scatterMatrix x * B).trace +
        Fintype.card ι * euclideanQuadForm B (finiteMean ℝ x - m) := by
  have htr (v : EuclideanSpace ℝ d) :
      (vecMulVec v.ofLp v.ofLp * B).trace = euclideanQuadForm B v := by
    rw [trace_mul_comm, mul_vecMulVec, trace_vecMulVec,
      euclideanQuadForm_eq_dotProduct, dotProduct_comm]
  simp_rw [← htr]
  rw [← trace_sum, ← Matrix.sum_mul, sum_vecMulVec_sub_eq_scatterMatrix_add, add_mul,
    smul_mul, trace_add, trace_smul, smul_eq_mul]

end TauCeti
