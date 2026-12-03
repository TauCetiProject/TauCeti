/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# The exponential of a symmetric operator bounds the norm from below

Let `A` be a symmetric operator on a finite-dimensional real inner product space `E`. In an
orthonormal eigenbasis of `A`, with eigenvalues `λᵢ` and coordinates `cᵢ` of `v`, one has
`‖exp A v‖² = ∑ᵢ e^{2λᵢ} cᵢ²`, `⟪A v, v⟫ = ∑ᵢ λᵢ cᵢ²` and `‖v‖² = ∑ᵢ cᵢ²`. The scalar
inequality `1 + 2λ ≤ e^{2λ}` therefore gives `‖v‖² + 2 ⟪A v, v⟫ ≤ ‖exp A v‖²`: the convex
function `t ↦ ‖exp (t A) v‖²` lies above its tangent line at `t = 0`. In particular, if
`⟪A v, v⟫ = 0` then `exp A` does not decrease the norm of `v`.

This is the estimate behind the characterization of minimal vectors of a real reductive linear
group as the vectors of least norm in their orbit (Böhm–Lafuente, Lemma 5.1).

## Main results

* `LinearMap.IsSymmetric.norm_sq_add_two_mul_inner_le_norm_exp_apply_sq`:
  `‖v‖² + 2 ⟪A v, v⟫ ≤ ‖exp A v‖²` for a symmetric `A`.
* `LinearMap.IsSymmetric.norm_le_norm_exp_apply_of_inner_eq_zero`: `‖v‖ ≤ ‖exp A v‖` when
  `⟪A v, v⟫ = 0`.

## References

* C. Böhm and R. A. Lafuente, *Real geometric invariant theory*, in *Differential geometry in
  the large*, London Math. Soc. Lecture Note Ser. 463, Cambridge University Press (2021),
  Lemma 5.1.
-/

public section

open NormedSpace
open scoped InnerProductSpace

namespace LinearMap.IsSymmetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : E →L[ℝ] E}

/-- **The exponential of a symmetric operator lies above its tangent line.** For a symmetric
operator `A` on a finite-dimensional real inner product space,
`‖v‖² + 2 ⟪A v, v⟫ ≤ ‖exp A v‖²`. -/
theorem norm_sq_add_two_mul_inner_le_norm_exp_apply_sq (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    (v : E) : ‖v‖ ^ 2 + 2 * ⟪A v, v⟫_ℝ ≤ ‖exp A v‖ ^ 2 := by
  set b := hA.eigenvectorBasis rfl
  set μ := hA.eigenvalues rfl
  have hAb (i : Fin (Module.finrank ℝ E)) : A (b i) = μ i • b i := by
    rw [← ContinuousLinearMap.coe_coe, hA.apply_eigenvectorBasis rfl i, RCLike.ofReal_real_eq_id,
      id_eq]
  have hexp : ((exp A : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric :=
    hA.isSelfAdjoint.exp.isSymmetric
  -- the coordinates of `A v` and `exp A v` in the eigenbasis
  have hcA (i : Fin (Module.finrank ℝ E)) : ⟪b i, A v⟫_ℝ = μ i * ⟪b i, v⟫_ℝ := by
    rw [← ContinuousLinearMap.coe_coe, ← hA, ContinuousLinearMap.coe_coe, hAb,
      real_inner_smul_left]
  have hcexp (i : Fin (Module.finrank ℝ E)) :
      ⟪b i, exp A v⟫_ℝ = Real.exp (μ i) * ⟪b i, v⟫_ℝ := by
    rw [← ContinuousLinearMap.coe_coe, ← hexp, ContinuousLinearMap.coe_coe,
      A.exp_apply_of_apply_eq_smul (hAb i), ← Real.exp_eq_exp_ℝ, real_inner_smul_left]
  -- Parseval's identity in the eigenbasis
  have hnorm (w : E) : ‖w‖ ^ 2 = ∑ i, ⟪b i, w⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm, sq]
  have hinner : ⟪A v, v⟫_ℝ = ∑ i, μ i * ⟪b i, v⟫_ℝ ^ 2 := by
    rw [← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm, hcA]; ring
  rw [hnorm v, hnorm (exp A v), hinner, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [hcexp, mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat]
  nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * μ i)) (sq_nonneg ⟪b i, v⟫_ℝ)]

/-- If `⟪A v, v⟫ = 0` for a symmetric operator `A` on a finite-dimensional real inner product
space, then `exp A` does not decrease the norm of `v`. -/
theorem norm_le_norm_exp_apply_of_inner_eq_zero (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {v : E}
    (hv : ⟪A v, v⟫_ℝ = 0) : ‖v‖ ≤ ‖exp A v‖ := by
  have h := hA.norm_sq_add_two_mul_inner_le_norm_exp_apply_sq v
  rw [hv, mul_zero, add_zero] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

end LinearMap.IsSymmetric
