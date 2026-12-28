/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Probability.MarkovChain.AsymptoticVariance
import TauCeti.Algebra.BigOperators.Finset.SumComm

/-!
# The asymptotic covariance matrix of a finite Markov chain

For a function `f` with values in `ℝ^ι` on the states of a finite Markov chain with transition
kernel `κ`, and a law `π` on the states, usually the stationary one, the asymptotic covariance
matrix `ProbabilityTheory.Kernel.asymptoticCovariance κ π f` is the polarisation of the
asymptotic variance `σ²` of the coordinates of `f`: its entries are
`(σ²(f_i + f_j) - σ²(f_i) - σ²(f_j)) / 2`. As `σ²` is the quadratic form of a symmetric bilinear
form in the centred functions, the quadratic form of this matrix at `t` is `σ²(⟪f, t⟫)`. In
particular the matrix is positive semidefinite for an irreducible chain with stationary law `π`. It
is then the covariance matrix of the limit in the multivariate central limit theorem
`ProbabilityTheory.Kernel.Invariant.tendstoInDistribution_markovChainLaw_euclidean`.

## Main definitions

* `ProbabilityTheory.Kernel.asymptoticCovariance`: the asymptotic covariance matrix.

## Main results

* `ProbabilityTheory.Kernel.asymptoticCovariance_apply_self`: its diagonal entries are the
  asymptotic variances of the coordinates.
* `ProbabilityTheory.Kernel.asymptoticCovariance_smul`,
  `ProbabilityTheory.Kernel.asymptoticCovariance_add_const`: scaling `f` by `a` scales the matrix by
  `a ^ 2`, and adding a constant vector does not change it.
* `ProbabilityTheory.Kernel.asymptoticCovariance_apply_eq_sum_sum`: its entries as a bilinear form
  in the centred coordinates.
* `ProbabilityTheory.Kernel.dotProduct_asymptoticCovariance_mulVec`: its quadratic form at `t` is
  the asymptotic variance of `⟪f, t⟫`.
* `ProbabilityTheory.Kernel.posSemidef_asymptoticCovariance`: it is positive semidefinite if `π`
  is stationary and `1 - P + Π` is invertible, where `P` is the transition matrix and `Π` the matrix
  with all rows `π`. This holds for the stationary law of an irreducible chain.

## References

* D. Aldous and J. A. Fill, *Reversible Markov chains and random walks on graphs*, Chapter 2,
  Section 2.3, (2.11) and (2.12), for the asymptotic variance through the fundamental matrix.
* D. Vats, J. M. Flegal, G. L. Jones, *Multivariate output analysis for Markov chain Monte Carlo*,
  Biometrika 106 (2019), 321–337, arXiv:1512.07713, (1), for the role of the matrix.
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped Matrix RealInnerProductSpace

namespace ProbabilityTheory.Kernel

variable {S ι : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]

/-- The **asymptotic covariance matrix** of a vector-valued function `f` on the states of a finite
Markov chain: the polarisation `(σ²(f_i + f_j) - σ²(f_i) - σ²(f_j)) / 2` of the asymptotic variance
of the coordinates of `f` with respect to a law `π`. If `π` is the stationary law of an irreducible
chain, it is the covariance matrix of the Gaussian limit in the multivariate central limit theorem.
-/
def asymptoticCovariance (κ : Kernel S S) (π : Measure S) (f : S → EuclideanSpace ℝ ι) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ (κ.asymptoticVariance π (fun x ↦ f x i + f x j) -
    κ.asymptoticVariance π (fun x ↦ f x i) - κ.asymptoticVariance π (fun x ↦ f x j)) / 2

/-- The defining formula of the asymptotic covariance matrix. -/
theorem asymptoticCovariance_apply (κ : Kernel S S) (π : Measure S) (f : S → EuclideanSpace ℝ ι)
    (i j : ι) :
    κ.asymptoticCovariance π f i j = (κ.asymptoticVariance π (fun x ↦ f x i + f x j) -
      κ.asymptoticVariance π (fun x ↦ f x i) - κ.asymptoticVariance π (fun x ↦ f x j)) / 2 :=
  (rfl)

/-- The diagonal entries of the asymptotic covariance matrix are the asymptotic variances of the
coordinates. -/
@[simp]
theorem asymptoticCovariance_apply_self (κ : Kernel S S) (π : Measure S)
    (f : S → EuclideanSpace ℝ ι) (i : ι) :
    κ.asymptoticCovariance π f i i = κ.asymptoticVariance π fun x ↦ f x i := by
  have h := κ.asymptoticVariance_smul π 2 fun x ↦ f x i
  rw [show ((2 : ℝ) • fun x ↦ f x i) = fun x ↦ f x i + f x i from funext fun x ↦ by
    simp [two_mul]] at h
  rw [asymptoticCovariance_apply, h]
  ring

/-- The asymptotic covariance matrix is quadratic: scaling `f` by `a` scales it by `a ^ 2`. -/
@[simp]
theorem asymptoticCovariance_smul (κ : Kernel S S) (π : Measure S) (a : ℝ)
    (f : S → EuclideanSpace ℝ ι) :
    κ.asymptoticCovariance π (a • f) = a ^ 2 • κ.asymptoticCovariance π f := by
  ext i j
  have h (g : S → ℝ) : κ.asymptoticVariance π (fun x ↦ a * g x) =
      a ^ 2 * κ.asymptoticVariance π g := κ.asymptoticVariance_smul π a g
  simp only [asymptoticCovariance_apply, Pi.smul_apply, PiLp.smul_apply, Matrix.smul_apply,
    smul_eq_mul, ← mul_add, h]
  ring

/-- The asymptotic covariance matrix is symmetric. -/
theorem isSymm_asymptoticCovariance (κ : Kernel S S) (π : Measure S)
    (f : S → EuclideanSpace ℝ ι) : (κ.asymptoticCovariance π f).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by
    simp only [asymptoticCovariance_apply, add_comm (f _ j)]
    ring

variable [MeasurableSingletonClass S]

/-- Adding a constant vector to `f` does not change its asymptotic covariance matrix. -/
@[simp]
theorem asymptoticCovariance_add_const (κ : Kernel S S) (π : Measure S) [IsProbabilityMeasure π]
    (f : S → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι) :
    κ.asymptoticCovariance π (fun x ↦ f x + c) = κ.asymptoticCovariance π f := by
  ext i j
  simp only [asymptoticCovariance_apply, PiLp.add_apply, add_add_add_comm _ (c i) _ (c j),
    asymptoticVariance_add_const]

/-- The asymptotic covariances as a bilinear form in the centred coordinates, whose kernel is that
of `ProbabilityTheory.Kernel.asymptoticVariance_eq_sum_sum`. -/
theorem asymptoticCovariance_apply_eq_sum_sum (κ : Kernel S S) (π : Measure S)
    [IsProbabilityMeasure π] (f : S → EuclideanSpace ℝ ι) (i j : ι) :
    κ.asymptoticCovariance π f i j = ∑ x, ∑ y, (f x i - ∫ z, f z i ∂π) *
      (π.real {x} * κ.fundamentalMatrix π x y + π.real {y} * κ.fundamentalMatrix π y x +
        π.real {x} * π.real {y} - if x = y then π.real {x} else 0) * (f y j - ∫ z, f z j ∂π) := by
  set M : S → S → ℝ := fun x y ↦ π.real {x} * κ.fundamentalMatrix π x y +
    π.real {y} * κ.fundamentalMatrix π y x + π.real {x} * π.real {y} -
      if x = y then π.real {x} else 0
  have hM (x y : S) : M x y = M y x := by
    simp only [M, eq_comm (a := x)]
    split_ifs with h
    · rw [h]
    · ring
  have hadd : ∫ z, (f z i + f z j) ∂π = ∫ z, f z i ∂π + ∫ z, f z j ∂π :=
    integral_add .of_finite .of_finite
  have hvar (g : S → ℝ) : κ.asymptoticVariance π g =
      ∑ x, ∑ y, (g x - ∫ z, g z ∂π) * M x y * (g y - ∫ z, g z ∂π) :=
    κ.asymptoticVariance_eq_sum_sum π g
  suffices h : κ.asymptoticCovariance π f i j =
      ∑ x, ∑ y, (f x i - ∫ z, f z i ∂π) * M x y * (f y j - ∫ z, f z j ∂π) from h
  simp only [asymptoticCovariance_apply, hvar, hadd]
  -- The two mixed terms agree, by the symmetry of `M`.
  have hswap : ∑ x, ∑ y, (f x j - ∫ z, f z j ∂π) * M x y * (f y i - ∫ z, f z i ∂π) =
      ∑ x, ∑ y, (f x i - ∫ z, f z i ∂π) * M x y * (f y j - ∫ z, f z j ∂π) := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    rw [hM]
    ring
  rw [div_eq_iff two_ne_zero, mul_two]
  nth_rw 1 [← hswap]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  ring

variable [Fintype ι]

/-- **The asymptotic variance of a linear combination.** The quadratic form of the asymptotic
covariance matrix of `f` at `t` is the asymptotic variance of `x ↦ ⟪f x, t⟫`. -/
theorem dotProduct_asymptoticCovariance_mulVec (κ : Kernel S S) (π : Measure S)
    [IsProbabilityMeasure π] (f : S → EuclideanSpace ℝ ι) (t : EuclideanSpace ℝ ι) :
    t ⬝ᵥ κ.asymptoticCovariance π f *ᵥ t = κ.asymptoticVariance π fun x ↦ ⟪f x, t⟫ := by
  have hc (x : S) : ⟪f x, t⟫ - ∫ z, ⟪f z, t⟫ ∂π = ∑ i, t i * (f x i - ∫ z, f z i ∂π) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [integral_finsetSum _ fun i _ ↦ .of_finite, ← sum_sub_distrib]
    simp only [integral_const_mul, mul_sub]
  rw [asymptoticVariance_eq_sum_sum]
  simp only [hc, dotProduct, Matrix.mulVec, asymptoticCovariance_apply_eq_sum_sum, sum_mul,
    mul_sum]
  -- Both sides are sums over `i, j, x, y` of the same terms, in different orders.
  rw [Finset.sum_comm_pairs]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ Finset.sum_comm.trans
    (sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_)
  ring

omit [Fintype ι] in
/-- Let `π` be a stationary probability measure of a Markov kernel with transition matrix `P`, and
`Π` the matrix with all rows `π`. If `1 - P + Π` is invertible, for instance for an irreducible
kernel, the asymptotic covariance matrix is positive semidefinite. -/
theorem posSemidef_asymptoticCovariance [Finite ι] {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) (f : S → EuclideanSpace ℝ ι) :
    (κ.asymptoticCovariance π f).PosSemidef := by
  cases nonempty_fintype ι
  refine .of_dotProduct_mulVec_nonneg ?_ fun t ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact κ.isSymm_asymptoticCovariance π f
  · have h := κ.dotProduct_asymptoticCovariance_mulVec π f (WithLp.toLp 2 t)
    rw [star_trivial]
    exact (asymptoticVariance_nonneg hπ hA _).trans_eq h.symm

end ProbabilityTheory.Kernel
