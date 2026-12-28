/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Support
public import TauCeti.Analysis.OrthogonalPolynomials.GaussQuadrature

/-!
# The Gauss rules of the spectral measure of a Hermitian matrix

Let `A` be a Hermitian matrix, `b` a vector, `μ = hA.vectorSpectralMeasure b` the scalar spectral
measure of `A` at `b` and `g = |supp μ|` its number of atoms, the grade of `b`. For `k ≤ g` the
zeros `θ_i = zeros μ k i` of the monic orthogonal polynomial of degree `k` are the Ritz values, the
eigenvalues of the `k`-th Lanczos matrix (`Matrix.IsHermitian.roots_charpoly_lanczosMatrix`). They
are the nodes of the `k`-point Gauss rule of `μ`, whose weights are the Christoffel numbers
`w_i = christoffelNumber μ k i`.

As `∫ q dμ = b* q(A) b`, exactness of the rule evaluates the quadratic form `b* q(A) b` from the
Ritz values and the weights, for every real polynomial `q` of degree less than `2k`. At the grade
the Gauss measure `Σ_i w_i δ_{θ_i}` is `μ` itself, and the rule is exact for every function. The
matrix may have repeated eigenvalues, and `b` may have vanishing eigencomponents.

## Main results

* `Matrix.IsHermitian.christoffelNumber_vectorSpectralMeasure_pos`: `w_i > 0` for `k ≤ g`.
* `Matrix.IsHermitian.star_dotProduct_aeval_mulVec_eq_sum_christoffelNumber`:
  `b* q(A) b = Σ_i w_i q(θ_i)` for `k ≤ g` and `deg q < 2k`.
* `Matrix.IsHermitian.gaussMeasure_vectorSpectralMeasure_ncard_support`: the `g`-point Gauss
  measure of `μ` is `μ`.

## References

* G. Meurant, Z. Strakoš, *The Lanczos and conjugate gradient algorithms in finite precision
  arithmetic*, Acta Numerica 15 (2006), 471–542, Theorem 2.1, p. 482.
* M. R. Hestenes, E. Stiefel, *Methods of conjugate gradients for solving linear systems*, J. Res.
  Nat. Bur. Standards 49 (1952), 409–436, §14, (14:4), p. 428.
-/

public section

open Polynomial TauCeti.OrthogonalPolynomials

namespace Matrix.IsHermitian

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] {A : Matrix ι ι 𝕜}

/-- A bound by the number of atoms, stated for the extended cardinality. -/
private theorem natCast_le_encard_support (hA : A.IsHermitian) (b : ι → 𝕜) {k : ℕ}
    (hk : k ≤ (hA.vectorSpectralMeasure b).support.ncard) :
    (k : ℕ∞) ≤ (hA.vectorSpectralMeasure b).support.encard := by
  rw [← (hA.finite_support_vectorSpectralMeasure b).cast_ncard_eq]
  exact_mod_cast hk

/-- **The Gauss weights of the spectral measure are positive.** For a Hermitian matrix `A`, the
scalar spectral measure `μ` of `A` at `b` and `k` at most the grade `|supp μ|` of `b`, the
Christoffel numbers of the `k`-point Gauss rule of `μ` are positive. -/
theorem christoffelNumber_vectorSpectralMeasure_pos (hA : A.IsHermitian) (b : ι → 𝕜) {k : ℕ}
    (hk : k ≤ (hA.vectorSpectralMeasure b).support.ncard) (i : Fin k) :
    0 < christoffelNumber (hA.vectorSpectralMeasure b) k i :=
  christoffelNumber_pos_of_le_encard (fun _ ↦ hA.integrable_vectorSpectralMeasure b _)
    (hA.natCast_le_encard_support b hk) i

/-- **The Gauss rule at the Ritz values.** For a Hermitian matrix `A`, the scalar spectral measure
`μ` of `A` at `b` and `k` at most the grade `|supp μ|` of `b`, every real polynomial `q` of degree
less than `2k` satisfies `b* q(A) b = Σ_i w_i q(θ_i)`, where `θ_i = zeros μ k i` are the
eigenvalues of the `k`-th Lanczos matrix and `w_i` the Christoffel numbers of `μ`. -/
theorem star_dotProduct_aeval_mulVec_eq_sum_christoffelNumber (hA : A.IsHermitian) (b : ι → 𝕜)
    {k : ℕ} (hk : k ≤ (hA.vectorSpectralMeasure b).support.ncard) {q : ℝ[X]}
    (hq : q.natDegree < 2 * k) :
    star b ⬝ᵥ (aeval A q *ᵥ b) =
      ((∑ i, christoffelNumber (hA.vectorSpectralMeasure b) k i *
        q.eval (zeros (hA.vectorSpectralMeasure b) k i) : ℝ) : 𝕜) := by
  rw [← hA.integral_eval_vectorSpectralMeasure, integral_eq_sum_christoffelNumber_of_le_encard
    (fun _ ↦ hA.integrable_vectorSpectralMeasure b _) (hA.natCast_le_encard_support b hk) hq]

/-- **The Gauss rule at the grade is the spectral measure.** For a Hermitian matrix `A` and the
scalar spectral measure `μ` of `A` at `b`, the Gauss measure of `μ` with as many nodes as `μ` has
atoms is `μ`. For `b = 0` both are `0`. -/
@[simp]
theorem gaussMeasure_vectorSpectralMeasure_ncard_support (hA : A.IsHermitian) (b : ι → 𝕜) :
    gaussMeasure (hA.vectorSpectralMeasure b) (hA.vectorSpectralMeasure b).support.ncard =
      hA.vectorSpectralMeasure b :=
  gaussMeasure_eq_self_of_encard_eq (fun _ ↦ hA.integrable_vectorSpectralMeasure b _)
    (hA.finite_support_vectorSpectralMeasure b).cast_ncard_eq.symm

end Matrix.IsHermitian
