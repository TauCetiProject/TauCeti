/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
public import TauCeti.RingTheory.MvPolynomial.RaviartThomas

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

* `TauCeti.exists_sum_mul_eval_eq_of_mem_raviartThomas`: over any commutative semiring, for
  `v ∈ RT_k` and coefficients `n`, `c`, there is a polynomial `r` of total degree at most `k` with
  `∑ₗ nₗ vₗ(x) = r(x)` at every point `x` with `∑ₗ nₗ xₗ = c`.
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

/-- **Normal traces of Raviart–Thomas fields**, over any commutative semiring: for `v ∈ RT_k`
and coefficients `n` and `c`, the combination `∑ₗ nₗ vₗ(x)` agrees with one polynomial `r` of
total degree at most `k` at every point `x` with `∑ₗ nₗ xₗ = c`. -/
theorem exists_sum_mul_eval_eq_of_mem_raviartThomas {σ R : Type*} [CommSemiring R] [Fintype σ]
    {k : ℕ} {v : σ → MvPolynomial σ R} (hv : v ∈ raviartThomas σ R k) (n : σ → R) (c : R) :
    ∃ r ∈ restrictTotalDegree σ R k, ∀ x : σ → R, ∑ l, n l * x l = c →
      ∑ l, n l * eval x (v l) = eval x r := by
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_raviartThomas.1 hv
  refine ⟨∑ l, n l • p l + c • q, add_mem (Submodule.sum_mem _ fun l _ ↦
    Submodule.smul_mem _ _ ((mem_restrictTotalDegree _ _ _).2 (mem_polyFieldsTotalDegreeLE.1 hp l)))
    (Submodule.smul_mem _ _ ((mem_restrictTotalDegree _ _ _).2 hq.totalDegree_le)), ?_⟩
  intro x hx
  simp only [Pi.add_apply, xMul_apply, map_add, map_mul, eval_X, map_sum, smul_eval, mul_add,
    Finset.sum_add_distrib]
  rw [← hx, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ by ring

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
