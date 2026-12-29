/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IterativeMethods.ConjugateGradient
public import TauCeti.Analysis.Matrix.SpectralMeasure.Lanczos
public import TauCeti.Analysis.OrthogonalPolynomials.GaussQuadrature
import TauCeti.Algebra.Polynomial.DivX
import TauCeti.Analysis.Matrix.SpectralMeasure.Krylov
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Conjugate gradients through Lanczos

Let `A` be a positive definite matrix, `x₀` a starting vector for `A x = b`, `r₀ = b − A x₀` the
initial residual, `μ` the scalar spectral measure of `A` at `r₀` and `g = |supp μ|` its number of
atoms, the grade of `r₀`. For `k ≤ g` this file reads the `k`-th conjugate gradient iterate `x_k`
off the Lanczos process of `(A, r₀)` and the orthogonal polynomials `p_k = monic μ k` of `μ`:

* the residual is `b − A x_k = p_k(A) r₀ / p_k(0)`. The residual polynomial of conjugate gradients
  is the monic orthogonal polynomial, normalized at `0` instead of at its leading coefficient;
* the squared energy norm of the error is `∫ t⁻¹ (p_k(t) / p_k(0))² dμ`;
* this is the error `∫ t⁻¹ dμ − Σ_i w_i / θ_i` of the `k`-point Gauss rule of `μ` for `t ↦ t⁻¹`,
  whose nodes `θ_i` are the Ritz values and whose weights `w_i` are the Christoffel numbers. Here
  `∫ t⁻¹ dμ` is the squared energy norm of the initial error;
* the iterate is `x_k = x₀ + ‖r₀‖ Q_k T_k⁻¹ e₀`, with the matrix `Q_k` of the first `k` Lanczos
  vectors, the Lanczos matrix `T_k = Q_kᴴ A Q_k` and `e₀ = (1, 0, …, 0)`.

`A` may have repeated eigenvalues, and `r₀` may have vanishing eigencomponents.

## Main results

* `Matrix.PosDef.energyNorm_sub_inv_mulVec_sq`: for every `x`, `‖x − A⁻¹ b‖_A² = ∫ t⁻¹ dν` with the
  scalar spectral measure `ν` of `A` at the residual `b − A x`.
* `Matrix.IsCGIterate.eval_zero_monic_smul_residual`: `p_k(0) (b − A x_k) = p_k(A) r₀` for
  every `k`.
* `Matrix.IsCGIterate.residual_eq_inv_eval_zero_monic_smul`: `b − A x_k = p_k(0)⁻¹ p_k(A) r₀`.
* `Matrix.IsCGIterate.energyNorm_sub_inv_mulVec_sq_eq_integral`:
  `‖x_k − A⁻¹ b‖_A² = ∫ t⁻¹ (p_k(t) / p_k(0))² dμ`.
* `Matrix.IsCGIterate.energyNorm_sub_inv_mulVec_sq_eq_integral_sub_sum`:
  `‖x_k − A⁻¹ b‖_A² = ∫ t⁻¹ dμ − Σ_i w_i / θ_i`.
* `Matrix.IsCGIterate.lanczosMatrix_mulVec_conjTranspose_arnoldiBasis_mulVec_sub`: the coordinates
  `y` of `x_k − x₀` along the Lanczos vectors solve `T_k y = ‖r₀‖ e₀`.
* `Matrix.IsCGIterate.sub_eq_smul_arnoldiBasis_mulVec`: `x_k − x₀ = ‖r₀‖ Q_k T_k⁻¹ e₀`.

## References

* G. Meurant, Z. Strakoš, *The Lanczos and conjugate gradient algorithms in finite precision
  arithmetic*, Acta Numerica 15 (2006), 471–542, (3.1), p. 487, and Theorem 3.1, p. 492.
* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, Algorithm 6.16,
  p. 196.
* M. R. Hestenes, E. Stiefel, *Methods of conjugate gradients for solving linear systems*, J. Res.
  Nat. Bur. Standards 49 (1952), 409–436, §14, (14:3), p. 428.
-/

public section

open MeasureTheory Polynomial TauCeti.OrthogonalPolynomials
open scoped ComplexOrder

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] {A : Matrix ι ι 𝕜}

/-- For positive definite `A`, the squared energy norm of the error `x − A⁻¹ b` of any vector `x` is
the integral of `t⁻¹` against the scalar spectral measure of `A` at the residual `b − A x`. -/
theorem PosDef.energyNorm_sub_inv_mulVec_sq (hA : A.PosDef) (b x : ι → 𝕜) :
    energyNorm A (x - A⁻¹ *ᵥ b) ^ 2 =
      ∫ t, t⁻¹ ∂hA.isHermitian.vectorSpectralMeasure (b - A *ᵥ x) := by
  -- the residual is `A e` for `e = A⁻¹ b − x`, so the integral is `∫ t² t⁻¹ dν = ∫ t dν = e* A e`
  -- for the spectral measure `ν` at `e`
  have hr : b - A *ᵥ x = aeval A (X : ℝ[X]) *ᵥ (A⁻¹ *ᵥ b - x) := by
    rw [aeval_X, ← neg_sub x, mulVec_neg, mulVec_sub_nonsing_inv_mulVec hA.isUnit, neg_neg]
  have h (t : ℝ) : ‖aeval (t : 𝕜) (X : ℝ[X])‖ ^ 2 • t⁻¹ = t ^ 1 := by
    rw [aeval_X, RCLike.norm_ofReal, sq_abs, smul_eq_mul, sq, pow_one, mul_self_mul_inv]
  rw [hr, hA.isHermitian.integral_vectorSpectralMeasure_aeval_mulVec, energyNorm_sub_rev,
    hA.posSemidef.energyNorm_sq]
  simp_rw [h]
  rw [← RCLike.ofReal_re (K := 𝕜) (∫ t, t ^ 1 ∂_),
    hA.isHermitian.integral_pow_vectorSpectralMeasure, pow_one]

namespace IsCGIterate

variable {b x₀ x : ι → 𝕜} {k : ℕ}

/-- **The residual polynomial of conjugate gradients**, without a hypothesis on the step: for
positive definite `A` and the scalar spectral measure `μ` of `A` at `r₀ = b − A x₀`, the residual of
the `k`-th conjugate gradient iterate `x` satisfies `p(0) (b − A x) = p(A) r₀` for the monic
orthogonal polynomial `p = monic μ k`. From the grade of `r₀` on, both sides are `0`. -/
theorem eval_zero_monic_smul_residual (hA : A.PosDef) (hx : IsCGIterate A b x₀ k x) :
    (monic (hA.isHermitian.vectorSpectralMeasure (b - A *ᵥ x₀)) k).eval 0 • (b - A *ᵥ x) =
      aeval A (monic (hA.isHermitian.vectorSpectralMeasure (b - A *ᵥ x₀)) k) *ᵥ
        (b - A *ᵥ x₀) := by
  set r₀ := b - A *ᵥ x₀ with hr₀
  set p := monic (hA.isHermitian.vectorSpectralMeasure r₀) k with hp
  -- `w = p(0) (x − x₀) + q(A) r₀`, with `p = p(0) + X q`, lies in `K_k(A, r₀)`, and
  -- `A w = p(A) r₀ − p(0) (b − A x)` is orthogonal to `K_k(A, r₀)`, so `w = 0`
  set w := p.eval 0 • (x - x₀) + aeval A p.divX *ᵥ r₀ with hw
  have hAw : A *ᵥ w = aeval A p *ᵥ r₀ - p.eval 0 • (b - A *ᵥ x) := by
    have hpA : aeval A p *ᵥ r₀ = A *ᵥ (aeval A p.divX *ᵥ r₀) + p.eval 0 • r₀ := by
      conv_lhs => rw [← X_mul_divX_add p]
      rw [map_add, map_mul, aeval_X, aeval_C, add_mulVec, mulVec_mulVec,
        Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, coeff_zero_eq_eval_zero]
    rw [hw, hpA, mulVec_add, mulVec_smul, hr₀, mulVec_sub]
    simp only [smul_sub]
    abel
  have hwK : w ∈ krylov A r₀ k := by
    refine add_mem ?_ ?_
    · rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      exact Submodule.smul_mem _ _ hx.sub_mem_krylov
    · rw [← aeval_map_algebraMap 𝕜]
      exact aeval_mulVec_mem_krylov (degree_map_le.trans_lt
        (degree_divX_lt_of_natDegree_le (natDegree_monic _ k).le))
  have h0 : star w ⬝ᵥ (A *ᵥ w) = 0 := by
    rw [hAw, dotProduct_sub, dotProduct_smul, hx.star_dotProduct_residual_eq_zero hA hwK, smul_zero,
      sub_zero, hp, hA.isHermitian.aeval_monic_mulVec_eq_smul_lanczosVec, dotProduct_smul,
      star_dotProduct, star_lanczosVec_dotProduct_of_mem_krylov hwK, star_zero, smul_zero]
  have hw0 : w = 0 := by
    by_contra hne
    exact (hA.dotProduct_mulVec_pos hne).ne' h0
  rw [hw0, mulVec_zero] at hAw
  exact (sub_eq_zero.1 hAw.symm).symm

/-- **The residual polynomial of conjugate gradients.** For positive definite `A`, the scalar
spectral measure `μ` of `A` at `r₀ = b − A x₀` and `k` at most the grade `|supp μ|` of `r₀`, the
residual of the `k`-th conjugate gradient iterate is `p(A) r₀ / p(0)` for the monic orthogonal
polynomial `p = monic μ k`. The value `p(0)` is nonzero by
`Matrix.PosDef.eval_zero_monic_vectorSpectralMeasure_ne_zero`. -/
theorem residual_eq_inv_eval_zero_monic_smul (hA : A.PosDef) (hx : IsCGIterate A b x₀ k x)
    (hk : k ≤ (hA.isHermitian.vectorSpectralMeasure (b - A *ᵥ x₀)).support.ncard) :
    b - A *ᵥ x =
      ((monic (hA.isHermitian.vectorSpectralMeasure (b - A *ᵥ x₀)) k).eval 0)⁻¹ •
        (aeval A (monic (hA.isHermitian.vectorSpectralMeasure (b - A *ᵥ x₀)) k) *ᵥ
          (b - A *ᵥ x₀)) := by
  rw [← hx.eval_zero_monic_smul_residual hA,
    inv_smul_smul₀ (hA.eval_zero_monic_vectorSpectralMeasure_ne_zero _ hk)]

/-- **The error of conjugate gradients as an integral.** For positive definite `A`, the scalar
spectral measure `μ` of `A` at `r₀ = b − A x₀` and `k` at most the grade `|supp μ|` of `r₀`, the
squared energy norm of the error of the `k`-th conjugate gradient iterate is
`∫ t⁻¹ (p(t) / p(0))² dμ` for the monic orthogonal polynomial `p = monic μ k`. -/
theorem energyNorm_sub_inv_mulVec_sq_eq_integral (hA : A.PosDef) (hx : IsCGIterate A b x₀ k x)
    (hk : k ≤ (hA.isHermitian.vectorSpectralMeasure (b - A *ᵥ x₀)).support.ncard) :
    energyNorm A (x - A⁻¹ *ᵥ b) ^ 2 =
      ∫ t, t⁻¹ * ((monic (hA.isHermitian.vectorSpectralMeasure (b - A *ᵥ x₀)) k).eval t /
          (monic (hA.isHermitian.vectorSpectralMeasure (b - A *ᵥ x₀)) k).eval 0) ^ 2
        ∂hA.isHermitian.vectorSpectralMeasure (b - A *ᵥ x₀) := by
  rw [hA.energyNorm_sub_inv_mulVec_sq, hx.residual_eq_inv_eval_zero_monic_smul hA hk,
    ← aeval_C_mul_mulVec, hA.isHermitian.integral_vectorSpectralMeasure_aeval_mulVec]
  simp_rw [aeval_ofReal, RCLike.norm_ofReal, sq_abs, eval_C_mul, div_eq_inv_mul, smul_eq_mul,
    mul_comm]

/-- **The error of conjugate gradients is the error of a Gauss rule.** For positive definite `A`,
the scalar spectral measure `μ` of `A` at `r₀ = b − A x₀` and `k` at most the grade `|supp μ|` of
`r₀`, the squared energy norm of the error of the `k`-th conjugate gradient iterate is the error
`∫ t⁻¹ dμ − Σ_i w_i / θ_i` of the `k`-point Gauss rule of `μ` for `t ↦ t⁻¹`. The nodes
`θ_i = zeros μ k i` are the eigenvalues of the `k`-th Lanczos matrix and the weights `w_i` are the
Christoffel numbers. By `Matrix.PosDef.energyNorm_sub_inv_mulVec_sq` the integral `∫ t⁻¹ dμ` is the
squared energy norm of the initial error. -/
theorem energyNorm_sub_inv_mulVec_sq_eq_integral_sub_sum (hA : A.PosDef)
    (hx : IsCGIterate A b x₀ k x)
    (hk : k ≤ (hA.isHermitian.vectorSpectralMeasure (b - A *ᵥ x₀)).support.ncard) :
    energyNorm A (x - A⁻¹ *ᵥ b) ^ 2 =
      ∫ t, t⁻¹ ∂hA.isHermitian.vectorSpectralMeasure (b - A *ᵥ x₀) -
        ∑ i, christoffelNumber (hA.isHermitian.vectorSpectralMeasure (b - A *ᵥ x₀)) k i /
          zeros (hA.isHermitian.vectorSpectralMeasure (b - A *ᵥ x₀)) k i := by
  rw [hx.energyNorm_sub_inv_mulVec_sq_eq_integral hA hk]
  set μ := hA.isHermitian.vectorSpectralMeasure (b - A *ᵥ x₀)
  -- `0` is not an eigenvalue of `A`, so it is not an atom of `μ`
  have h0 : μ {0} = 0 := by
    refine measure_mono_null (Set.singleton_subset_iff.2 fun h ↦ ?_) Measure.measure_compl_support
    exact (hA.isHermitian.support_vectorSpectralMeasure_subset (s := Set.Ioi 0)
      hA.eigenvalues_pos _ h).false
  simpa only [sub_zero] using (integral_inv_sub_sub_sum_christoffelNumber_div_of_le_encard
    (fun _ ↦ hA.isHermitian.integrable_vectorSpectralMeasure _ _)
    ((Nat.cast_le.2 hk).trans (Set.ncard_le_encard _)) h0
    (hA.isHermitian.integrable_vectorSpectralMeasure _ _)
    (hA.eval_zero_monic_vectorSpectralMeasure_ne_zero _ hk)).symm

/-- For positive definite `A` and `r₀ = b − A x₀`, the coordinates `y = Qᴴ (x − x₀)` of the step
from `x₀` to the `(k + 1)`-st conjugate gradient iterate `x` along the first `k + 1` Lanczos vectors
of `(A, r₀)` solve the tridiagonal system `T y = ‖r₀‖ e₀` with the Lanczos matrix `T`. -/
theorem lanczosMatrix_mulVec_conjTranspose_arnoldiBasis_mulVec_sub (hA : A.PosDef)
    (hx : IsCGIterate A b x₀ (k + 1) x) :
    lanczosMatrix A (b - A *ᵥ x₀) (k + 1) *ᵥ
        ((arnoldiBasis A (b - A *ᵥ x₀) (k + 1))ᴴ *ᵥ (x - x₀)) =
      (‖WithLp.toLp 2 (b - A *ᵥ x₀)‖ : 𝕜) • Pi.single 0 1 := by
  have h : A *ᵥ (x - x₀) = (b - A *ᵥ x₀) - (b - A *ᵥ x) := by
    rw [mulVec_sub, sub_sub_sub_cancel_left]
  have h0 : (arnoldiBasis A (b - A *ᵥ x₀) (k + 1))ᴴ *ᵥ (b - A *ᵥ x) = 0 := by
    ext i
    rw [conjTranspose_arnoldiBasis_mulVec_apply,
      hx.star_dotProduct_residual_eq_zero hA (lanczosVec_mem_krylov i.is_lt), Pi.zero_apply]
  rw [← conjTranspose_arnoldiBasis_mulVec_mulVec_of_mem_krylov hx.sub_mem_krylov, h, mulVec_sub, h0,
    sub_zero, conjTranspose_arnoldiBasis_mulVec_self]

/-- **The conjugate gradient iterate from the Lanczos process.** For positive definite `A`,
`r₀ = b − A x₀` and `k + 1` at most the grade of `r₀`, the `(k + 1)`-st conjugate gradient iterate
is `x₀ + ‖r₀‖ Q T⁻¹ e₀`, where `Q` has the first `k + 1` Lanczos vectors of `(A, r₀)` as columns,
`T = Qᴴ A Q` is the Lanczos matrix and `e₀ = (1, 0, …, 0)`. -/
theorem sub_eq_smul_arnoldiBasis_mulVec (hA : A.PosDef) (hx : IsCGIterate A b x₀ (k + 1) x)
    (hk : k + 1 ≤ (hA.isHermitian.vectorSpectralMeasure (b - A *ᵥ x₀)).support.ncard) :
    x - x₀ = (‖WithLp.toLp 2 (b - A *ᵥ x₀)‖ : 𝕜) •
      (arnoldiBasis A (b - A *ᵥ x₀) (k + 1) *ᵥ
        ((lanczosMatrix A (b - A *ᵥ x₀) (k + 1))⁻¹ *ᵥ Pi.single 0 1)) := by
  have hT := hA.lanczosMatrix ((hA.isHermitian.finrank_krylov (b - A *ᵥ x₀) (k + 1)).trans
    (min_eq_left hk))
  rw [← mulVec_smul, ← mulVec_smul,
    ← hx.lanczosMatrix_mulVec_conjTranspose_arnoldiBasis_mulVec_sub hA,
    nonsing_inv_mulVec_mulVec ((isUnit_iff_isUnit_det _).1 hT.isUnit),
    arnoldiBasis_mulVec_conjTranspose_mulVec hx.sub_mem_krylov]

end IsCGIterate

end Matrix
