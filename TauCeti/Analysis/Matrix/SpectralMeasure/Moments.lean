/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.SpectralMeasure.Support
public import TauCeti.Analysis.OrthogonalPolynomials.Basic
import TauCeti.Algebra.Polynomial.Star

/-!
# Polynomial moments of the scalar spectral measure of a Hermitian matrix

Let `A` be a Hermitian matrix, `b` a vector and `μ = hA.vectorSpectralMeasure b` the scalar
spectral measure of `A` at `b`. The map `p ↦ p(A) b` from real polynomials to vectors carries
the pairing `⟨p, q⟩_μ = ∫ p q dμ` of `TauCeti.OrthogonalPolynomials.pairing` to the inner
product of vectors: `(p(A) b)* (q(A) b) = ⟨p, q⟩_μ`. This turns statements about the vectors
`b, A b, A² b, …` (Krylov spaces, Lanczos vectors, conjugate gradient residuals) into statements
about the orthogonal polynomials of `μ`.

Since `μ` is carried by its finite support, a polynomial with `|p| ≤ M` on that support has
`‖p(A) b‖ ≤ M ‖b‖`, and, when `A` is positive semidefinite, the same bound holds for the energy
seminorm `v ↦ √(Re (v* A v))`. Through these bounds a polynomial that is small on the relevant
eigenvalues controls the error of a polynomial iterative method.

## Main results

* `Matrix.IsHermitian.pairing_vectorSpectralMeasure`: `(p(A) b)* (q(A) b) = ∫ p q dμ`.
* `Matrix.IsHermitian.norm_sq_aeval_mulVec`: `‖p(A) b‖² = ∫ p² dμ`.
* `Matrix.IsHermitian.re_star_aeval_mulVec_dotProduct_mulVec`: the quadratic form of `A` at
  `p(A) b` is `∫ t p(t)² dμ`.
* `Matrix.IsHermitian.norm_aeval_mulVec_le`: if `|p| ≤ M` on the support of `μ`, then
  `‖p(A) b‖ ≤ M ‖b‖`.
* `Matrix.PosSemidef.sqrt_re_star_dotProduct_mulVec_aeval_mulVec_le`: for positive semidefinite
  `A`, the same bound for the energy seminorm.

## References

* J. Liesen, Z. Strakoš, *Krylov Subspace Methods: Principles and Analysis*, Oxford University
  Press, 2013, Chapters 3 and 5.
* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, §6.6.2.
-/

public section

open MeasureTheory Polynomial TauCeti.OrthogonalPolynomials
open scoped ComplexOrder

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] {A : Matrix ι ι 𝕜}

namespace IsHermitian

/-- The inner product of `p(A) b` and `q(A) b`, for real polynomials `p` and `q`, is their
pairing `∫ p q dμ` against the scalar spectral measure `μ` of `A` at `b`. -/
theorem pairing_vectorSpectralMeasure (hA : A.IsHermitian) (b : ι → 𝕜) (p q : ℝ[X]) :
    ((pairing (hA.vectorSpectralMeasure b) p q : ℝ) : 𝕜) =
      star (aeval A p *ᵥ b) ⬝ᵥ (aeval A q *ᵥ b) := by
  have hp : (aeval A p)ᴴ = aeval A p := (hA.isSelfAdjoint.aeval p).isHermitian.eq
  rw [star_mulVec, ← dotProduct_mulVec, hp, mulVec_mulVec, ← map_mul,
    ← hA.integral_eval_vectorSpectralMeasure, pairing_def]
  simp only [eval_mul]

/-- The squared Euclidean norm of `p(A) b` is `∫ p² dμ`, for the scalar spectral measure `μ` of
`A` at `b`. -/
theorem norm_sq_aeval_mulVec (hA : A.IsHermitian) (b : ι → 𝕜) (p : ℝ[X]) :
    ‖WithLp.toLp 2 (aeval A p *ᵥ b)‖ ^ 2 = pairing (hA.vectorSpectralMeasure b) p p := by
  rw [← RCLike.ofReal_re (K := 𝕜) (pairing _ p p), hA.pairing_vectorSpectralMeasure,
    norm_sq_eq_re_inner (𝕜 := 𝕜), EuclideanSpace.inner_toLp_toLp, dotProduct_comm]

/-- The quadratic form `Re (v* A v)` of `A` at `v = p(A) b` is `∫ t p(t)² dμ`, for the scalar
spectral measure `μ` of `A` at `b`. For positive semidefinite `A` this is the squared energy
seminorm of `p(A) b`. -/
theorem re_star_aeval_mulVec_dotProduct_mulVec (hA : A.IsHermitian) (b : ι → 𝕜) (p : ℝ[X]) :
    RCLike.re (star (aeval A p *ᵥ b) ⬝ᵥ (A *ᵥ (aeval A p *ᵥ b))) =
      ∫ t, t * p.eval t ^ 2 ∂hA.vectorSpectralMeasure b := by
  have hX : A * aeval A p = aeval A (X * p) := by rw [map_mul, aeval_X]
  rw [mulVec_mulVec, hX, ← hA.pairing_vectorSpectralMeasure, RCLike.ofReal_re, pairing_def]
  simp only [eval_mul, eval_X]
  exact integral_congr_ae (.of_forall fun t ↦ by ring)

/-- The estimate behind both spectral bounds: for a weight `w ≥ 0` on the support of the scalar
spectral measure `μ` and a polynomial with `|p| ≤ M` there, `√(∫ w p² dμ) ≤ M √(∫ w dμ)`. -/
private theorem sqrt_integral_mul_sq_le (hA : A.IsHermitian) (b : ι → 𝕜) {p : ℝ[X]} {M : ℝ}
    (hM : ∀ t ∈ (hA.vectorSpectralMeasure b).support, |p.eval t| ≤ M) {w : ℝ → ℝ}
    (hw : ∀ t ∈ (hA.vectorSpectralMeasure b).support, 0 ≤ w t) :
    √(∫ t, w t * p.eval t ^ 2 ∂hA.vectorSpectralMeasure b) ≤
      M * √(∫ t, w t ∂hA.vectorSpectralMeasure b) := by
  set μ := hA.vectorSpectralMeasure b
  rcases μ.support.eq_empty_or_nonempty with h | ⟨t₀, ht₀⟩
  · simp [Measure.support_eq_empty_iff.mp h]
  have hle : ∫ t, w t * p.eval t ^ 2 ∂μ ≤ M ^ 2 * ∫ t, w t ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hA.integrable_vectorSpectralMeasure b _)
      (hA.integrable_vectorSpectralMeasure b _) ?_
    filter_upwards [Measure.support_mem_ae (μ := μ)] with t ht
    rw [mul_comm (M ^ 2), ← sq_abs (p.eval t)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hM t ht) 2) (hw t ht)
  calc √(∫ t, w t * p.eval t ^ 2 ∂μ) ≤ √(M ^ 2 * ∫ t, w t ∂μ) := Real.sqrt_le_sqrt hle
    _ = M * √(∫ t, w t ∂μ) := by
      rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq ((abs_nonneg _).trans (hM t₀ ht₀))]

/-- **Spectral bound.** If a real polynomial satisfies `|p| ≤ M` on the support of the scalar
spectral measure of `A` at `b`, that is, on the eigenvalues of `A` whose eigenspaces are not
orthogonal to `b`, then `‖p(A) b‖ ≤ M ‖b‖` in the Euclidean norm. -/
theorem norm_aeval_mulVec_le (hA : A.IsHermitian) (b : ι → 𝕜) {p : ℝ[X]} {M : ℝ}
    (hM : ∀ t ∈ (hA.vectorSpectralMeasure b).support, |p.eval t| ≤ M) :
    ‖WithLp.toLp 2 (aeval A p *ᵥ b)‖ ≤ M * ‖WithLp.toLp 2 b‖ := by
  have h := hA.sqrt_integral_mul_sq_le b hM (w := 1) fun _ _ ↦ zero_le_one
  have hv : ∫ t, p.eval t ^ 2 ∂hA.vectorSpectralMeasure b =
      ‖WithLp.toLp 2 (aeval A p *ᵥ b)‖ ^ 2 := by
    rw [hA.norm_sq_aeval_mulVec, pairing_def]
    simp only [sq]
  simpa only [Pi.one_apply, one_mul, integral_const, smul_eq_mul, mul_one,
    vectorSpectralMeasure_real_univ, hv, Real.sqrt_sq (norm_nonneg _)] using h

end IsHermitian

namespace PosSemidef

/-- **Spectral bound in the energy seminorm.** For positive semidefinite `A`, if a real
polynomial satisfies `|p| ≤ M` on the support of the scalar spectral measure of `A` at `b`, then
the energy seminorm `v ↦ √(Re (v* A v))` of `p(A) b` is at most `M` times that of `b`. -/
theorem sqrt_re_star_dotProduct_mulVec_aeval_mulVec_le (hA : A.PosSemidef) (b : ι → 𝕜)
    {p : ℝ[X]} {M : ℝ}
    (hM : ∀ t ∈ (hA.isHermitian.vectorSpectralMeasure b).support, |p.eval t| ≤ M) :
    √(RCLike.re (star (aeval A p *ᵥ b) ⬝ᵥ (A *ᵥ (aeval A p *ᵥ b)))) ≤
      M * √(RCLike.re (star b ⬝ᵥ (A *ᵥ b))) := by
  have hb := hA.isHermitian.re_star_aeval_mulVec_dotProduct_mulVec b 1
  simp only [map_one, one_mulVec, eval_one, one_pow, mul_one] at hb
  rw [hA.isHermitian.re_star_aeval_mulVec_dotProduct_mulVec, hb]
  -- The weight `t ↦ t` is nonnegative on the support, which consists of eigenvalues of `A`.
  exact hA.isHermitian.sqrt_integral_mul_sq_le b hM (w := fun t ↦ t) fun _ ht ↦
    hA.isHermitian.support_vectorSpectralMeasure_subset (s := Set.Ici 0) hA.eigenvalues_nonneg b ht

end PosSemidef

end Matrix
