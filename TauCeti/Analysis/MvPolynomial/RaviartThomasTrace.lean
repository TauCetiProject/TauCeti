/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
public import TauCeti.RingTheory.MvPolynomial.RaviartThomas
public import Mathlib.LinearAlgebra.Trace
import TauCeti.Analysis.Calculus.FDeriv.Smul

/-!
# Normal traces of Raviart–Thomas fields

On an affine hyperplane `⟪n, x⟫ = c` the normal component `n · v` of a field `v` of the
Raviart–Thomas space `RT_k = P_k^d + x H_k` (`TauCeti.raviartThomas`) agrees with a polynomial of
total degree at most `k`, although `v` itself has degree `k + 1` (Ern and Guermond, Lemma 14.7,
pp. 163–164). For `v = p + x q` with `p ∈ P_k^d` and `q` homogeneous of degree `k`,
`n · v = n · p + (n · x) q = n · p + c q` on the hyperplane.

## Main definitions

* `TauCeti.normalComp v n x`: the normal component `∑ₗ nₗ vₗ(x)` of a real polynomial field `v`
  at a point `x` of `EuclideanSpace ℝ ι`, in the direction `n`.

## Main results

* `TauCeti.normalComp_eq_inner` and `TauCeti.trace_fderiv_toLp_polynomialEvalₗ`: evaluated as a
  vector field on `EuclideanSpace ℝ ι`, a real polynomial field has normal component
  `normalComp v n` and divergence `tr (Dv)` given by the formal divergence `polyDivergence v`.
  These identify the polynomial side of Green's formula on a cell.
* `TauCeti.exists_normalComp_eq_of_mem_raviartThomas`: the normal component of a real field of
  `RT_k` on the hyperplane `⟪n, x⟫ = c` of `EuclideanSpace ℝ ι` is a polynomial function of
  total degree at most `k`.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Lemma 14.7, pp. 163–164.
-/

public section

noncomputable section

namespace TauCeti

open MvPolynomial
open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι]

/-- The normal component `∑ₗ nₗ vₗ(x)` of the real polynomial field `v` at the point `x`, in the
direction `n`. -/
def normalComp (v : ι → MvPolynomial ι ℝ) (n x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ l, n l * polynomialEvalₗ ι (v l) x

theorem normalComp_def (v : ι → MvPolynomial ι ℝ) (n x : EuclideanSpace ℝ ι) :
    normalComp v n x = ∑ l, n l * polynomialEvalₗ ι (v l) x := (rfl)

/-- The zero polynomial field has zero normal component. -/
@[simp] theorem normalComp_zero (n x : EuclideanSpace ℝ ι) : normalComp 0 n x = 0 := by
  simp [normalComp_def]

/-- The normal component preserves addition of polynomial fields. -/
@[simp] theorem normalComp_add (v w : ι → MvPolynomial ι ℝ) (n x : EuclideanSpace ℝ ι) :
    normalComp (v + w) n x = normalComp v n x + normalComp w n x := by
  simp [normalComp_def, mul_add, Finset.sum_add_distrib]

/-- Negating a polynomial field negates its normal component. -/
@[simp] theorem normalComp_neg (v : ι → MvPolynomial ι ℝ) (n x : EuclideanSpace ℝ ι) :
    normalComp (-v) n x = -normalComp v n x := by
  simp [normalComp_def]

/-- The normal component preserves subtraction of polynomial fields. -/
@[simp] theorem normalComp_sub (v w : ι → MvPolynomial ι ℝ) (n x : EuclideanSpace ℝ ι) :
    normalComp (v - w) n x = normalComp v n x - normalComp w n x := by
  simp only [sub_eq_add_neg, normalComp_add, normalComp_neg]

/-- The normal component preserves scalar multiplication of polynomial fields. -/
@[simp] theorem normalComp_smul (a : ℝ) (v : ι → MvPolynomial ι ℝ)
    (n x : EuclideanSpace ℝ ι) : normalComp (a • v) n x = a * normalComp v n x := by
  simp [normalComp_def, Finset.mul_sum, mul_left_comm]

/-- Reversing the direction reverses the sign of the normal component. -/
@[simp] theorem normalComp_neg_dir (v : ι → MvPolynomial ι ℝ) (n x : EuclideanSpace ℝ ι) :
    normalComp v (-n) x = -normalComp v n x := by
  simp [normalComp_def]

/-- The normal component of a polynomial field is a continuous function of the point. -/
theorem continuous_normalComp (v : ι → MvPolynomial ι ℝ) (n : EuclideanSpace ℝ ι) :
    Continuous (normalComp v n) := by
  simp only [funext (normalComp_def v n)]
  exact continuous_finsetSum _ fun l _ ↦
    continuous_const.mul ((v l).contDiff_polynomialEvalₗ (n := 0)).continuous

/-- The normal component is the inner product of the evaluated field with the direction. -/
theorem normalComp_eq_inner (v : ι → MvPolynomial ι ℝ) (n x : EuclideanSpace ℝ ι) :
    normalComp v n x = ⟪WithLp.toLp 2 fun l ↦ polynomialEvalₗ ι (v l) x, n⟫_ℝ := by
  rw [normalComp_def, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun l _ ↦ by simp

/-- Evaluated as a vector field on `EuclideanSpace ℝ ι`, a real polynomial field has divergence
`tr (Dv)` equal to the evaluation of its formal divergence. -/
theorem trace_fderiv_toLp_polynomialEvalₗ (v : ι → MvPolynomial ι ℝ) (x : EuclideanSpace ℝ ι) :
    LinearMap.trace ℝ (EuclideanSpace ℝ ι)
        (fderiv ℝ (fun y ↦ WithLp.toLp 2 fun l ↦ polynomialEvalₗ ι (v l) y) x :
          EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) =
      polynomialEvalₗ ι (polyDivergence v) x := by
  classical
  -- Expand the field in the standard basis, one constant direction per component.
  have hv : (fun y ↦ WithLp.toLp 2 fun l ↦ polynomialEvalₗ ι (v l) y) =
      fun y ↦ ∑ l, polynomialEvalₗ ι (v l) y • EuclideanSpace.single l (1 : ℝ) := by
    funext y
    ext i
    simp [Pi.single_apply]
  have hd (l : ι) : DifferentiableAt ℝ (polynomialEvalₗ ι (v l)) x :=
    ((v l).contDiff_polynomialEvalₗ (n := 1)).differentiable one_ne_zero x
  rw [hv, fderiv_fun_sum fun l _ ↦ (hd l).smul_const _, ContinuousLinearMap.toLinearMap_sum,
    map_sum, polyDivergence_apply, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [trace_fderiv_smul_const (hd l), MvPolynomial.fderiv_polynomialEvalₗ_single]

/-- **Normal traces of Raviart–Thomas fields** (Ern and Guermond, Lemma 14.7): on every affine
hyperplane `⟪n, x⟫ = c` of `EuclideanSpace ℝ ι`, the normal component `normalComp v n` of a field
`v ∈ RT_k` agrees with a polynomial function of total degree at most `k`. -/
theorem exists_normalComp_eq_of_mem_raviartThomas {k : ℕ} {v : ι → MvPolynomial ι ℝ}
    (hv : v ∈ raviartThomas ι ℝ k) (n : EuclideanSpace ℝ ι) (c : ℝ) :
    ∃ r ∈ restrictTotalDegree ι ℝ k,
      ∀ x : EuclideanSpace ℝ ι, ⟪n, x⟫_ℝ = c → normalComp v n x = polynomialEvalₗ ι r x := by
  obtain ⟨r, hr, h⟩ := exists_sum_mul_eval_eq_of_mem_raviartThomas hv (fun l ↦ n l) c
  refine ⟨r, hr, fun x hx ↦ ?_⟩
  rw [normalComp_def, polynomialEvalₗ_apply, ← h]
  · simp only [polynomialEvalₗ_apply]
  · rw [← hx, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [RCLike.inner_apply', conj_trivial]

end TauCeti
