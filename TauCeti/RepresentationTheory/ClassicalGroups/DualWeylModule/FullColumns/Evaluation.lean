/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.FullColumns.Basic

/-!
# Full-column factorization and multi-place Schur action on evaluation vectors

For a Young diagram `ν` obtained by prepending `d` columns of full height `N` to `μ` and an array
`y : Matrix (Fin N) (Fin n) R` with `N ≤ n`, evaluating
`TauCeti.DualWeylModule.bideterminant_ssytFilling_eq_pow_mul` at `y` factors `evalVector ν _ y T`
as `det(y₀)^d * evalVector μ _ y (fullColumnsEquiv T)`, where `y₀ = y.submatrix id (Fin.castLE hN)`
is the leading `N × N` block of `y`.

Taking `Matrix.kroneckerPi` lifts `TauCeti.DualWeylModule.schurMatrix_mulVec_evalVector` and
`TauCeti.DualWeylModule.det_pow_smul_submatrix_schurMatrix_mulVec_evalVector` to any finite family
of places over every commutative ring `R`, giving the multi-place evaluation identity
`(∏ τ, det(y_τ₀)^d_τ) • (S_ν(z) *ᵥ ev_y) = ev_{z * y}`.

## Main results

* `TauCeti.DualWeylModule.evalVector_eq_det_pow_mul_evalVector_fullColumnsEquiv`: splitting off `d`
  full columns from `evalVector` produces the leading `N × N` determinant power `det(y₀)^d`.
* `TauCeti.DualWeylModule.kroneckerPi_schurMatrix_mulVec_prod_evalVector`: multi-place action of
  `kroneckerPi` of Schur matrices on a pure tensor of evaluation vectors.
* `prod_det_pow_smul_kroneckerPi_submatrix_schurMatrix_mulVec_prod_evalVector` (in
  `TauCeti.DualWeylModule`): multi-place action with `d τ` full columns split off at each place
  `τ`.

## References

* C. De Concini, D. Eisenbud, and C. Procesi, *Young diagrams and determinantal varieties*,
  Invent. Math. **56** (1980), 129–165.
* K. Akin, D. A. Buchsbaum, and J. Weyman, *Schur functors and Schur complexes*, Adv. Math.
  **44** (1982), 207–278.

## Provenance

These statements follow `New.schur_mulVec_weylEval` in `src/Lib/GLn/SchurModule/SchurMatrix.lean`
of [grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic PBC) at
revision `72fead1`, formulated here in the semistandard-tableau basis over arbitrary commutative
rings.
-/

public section

open MvPolynomial Matrix Finset

namespace TauCeti.DualWeylModule

/-- **Full columns split off from an evaluation vector:** if `ν` is `μ` with `d` columns of full
height `N` prepended and `N ≤ n`, then `evalVector ν _ y T` is `det(y₀)^d` times
`evalVector μ _ y (BoundedSSYT.fullColumnsEquiv hμ hν h T)`, where `y₀` is the leading `N × N`
block of `y`. -/
theorem evalVector_eq_det_pow_mul_evalVector_fullColumnsEquiv
    {R : Type*} [CommRing R] {N n d : ℕ} {μ ν : YoungDiagram}
    (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N)
    (h : ∀ i < N, ν.rowLen i = μ.rowLen i + d) (hN : N ≤ n)
    (y : Matrix (Fin N) (Fin n) R) (T : BoundedSSYT N ν) :
    evalVector ν (hν.trans hN) y T =
      (y.submatrix id (Fin.castLE hN)).det ^ d *
        evalVector μ (hμ.trans hN) y (BoundedSSYT.fullColumnsEquiv hμ hν h T) := by
  rw [evalVector_apply, evalVector_apply, bideterminant_ssytFilling_eq_pow_mul hμ hν h hN T,
    map_mul, map_pow, ← aeval_eq_eval, aeval_mvPolynomialMinor]

section MultiPlace

variable {R : Type*} [CommRing R] {Φ : Type*} [Fintype Φ] [DecidableEq Φ]

/-- **Multi-place evaluation identity (without full columns):** `kroneckerPi` of rectangular Schur
matrices acts on a pure tensor of evaluation vectors by left-multiplying each array `y τ` by `z τ`.
-/
theorem kroneckerPi_schurMatrix_mulVec_prod_evalVector
    {N N' n : Φ → ℕ} {μ : Φ → YoungDiagram} (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (z : ∀ τ, Matrix (Fin (N' τ)) (Fin (N τ)) R) (y : ∀ τ, Matrix (Fin (N τ)) (Fin (n τ)) R) :
    kroneckerPi (fun τ ↦ schurMatrix (μ τ) (z τ)) *ᵥ
        (fun j ↦ ∏ τ, evalVector (μ τ) (hμ τ) (y τ) (j τ)) =
      fun j ↦ ∏ τ, evalVector (μ τ) (hμ τ) (z τ * y τ) (j τ) := by
  rw [Matrix.kroneckerPi_mulVec_prod]
  funext j
  exact Finset.prod_congr rfl fun τ _ ↦
    congrFun (schurMatrix_mulVec_evalVector (μ τ) (hμ τ) (z τ) (y τ)) (j τ)

/-- **Multi-place full-column evaluation identity:** for families of rectangular matrices `z τ`,
arrays `y τ` with `N τ ≤ n τ`, and diagrams `ν τ` obtained by prepending `d τ` full columns of
height `N τ` to `μ τ`,
`(∏ τ, det(y_τ₀)^d_τ) • (S_ν(z) *ᵥ ev_y) = ev_{z * y}`. -/
theorem prod_det_pow_smul_kroneckerPi_submatrix_schurMatrix_mulVec_prod_evalVector
    {N N' n : Φ → ℕ} {μ ν : Φ → YoungDiagram} {d : Φ → ℕ}
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (hν : ∀ τ, (ν τ).colLen 0 ≤ N τ)
    (h : ∀ τ i, i < N τ → (ν τ).rowLen i = (μ τ).rowLen i + d τ) (hN : ∀ τ, N τ ≤ n τ)
    (z : ∀ τ, Matrix (Fin (N' τ)) (Fin (N τ)) R) (y : ∀ τ, Matrix (Fin (N τ)) (Fin (n τ)) R) :
    (∏ τ, ((y τ).submatrix id (Fin.castLE (hN τ))).det ^ d τ) •
        (kroneckerPi (fun τ ↦ (schurMatrix (ν τ) (z τ)).submatrix id
            (BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm) *ᵥ
          fun j ↦ ∏ τ, evalVector (μ τ) ((hμ τ).trans (hN τ)) (y τ) (j τ)) =
      fun j ↦ ∏ τ, evalVector (ν τ) ((hν τ).trans (hN τ)) (z τ * y τ) (j τ) := by
  rw [Matrix.kroneckerPi_mulVec_prod]
  funext j
  rw [Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  simpa only [Pi.smul_apply, smul_eq_mul] using
    congrFun (det_pow_smul_submatrix_schurMatrix_mulVec_evalVector
      (hμ := hμ τ) (hν := hν τ) (h := h τ) (hN τ) (z τ) (y τ)) (j τ)

end MultiPlace

end TauCeti.DualWeylModule
