/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Algebra.Polynomial.Star
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Real polynomials vanishing at a real Hermitian matrix

A real polynomial `p` vanishes at a real Hermitian matrix `A` exactly when it vanishes at every
eigenvalue of `A`. The proof is by the trace: `p(A)` is Hermitian, so `p(A) = 0` exactly when
`tr (p(A)ᴴ p(A)) = tr (p²(A)) = ∑ p(θ)²` vanishes, the sum running over the eigenvalues.

## Main results

* `Matrix.IsHermitian.aeval_eq_zero_iff_forall_eigenvalues`: `p(A) = 0` if and only if `p`
  vanishes at every eigenvalue of `A`.
* `Matrix.IsHermitian.aeval_eq_zero_iff`: the same, with the eigenvalues given as the roots of
  the characteristic polynomial.
-/

public section

open Polynomial

namespace Matrix.IsHermitian

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}

/-- A real polynomial vanishes at a real Hermitian matrix exactly when it vanishes at every
eigenvalue of the matrix. -/
theorem aeval_eq_zero_iff_forall_eigenvalues (hA : A.IsHermitian) (p : ℝ[X]) :
    aeval A p = 0 ↔ ∀ i, p.eval (hA.eigenvalues i) = 0 := by
  -- `tr (p(A)ᴴ p(A)) = tr (p²(A)) = ∑ p(θᵢ)²`
  have htr : ((aeval A p)ᴴ * aeval A p).trace = ∑ i, p.eval (hA.eigenvalues i) ^ 2 := by
    rw [(hA.isSelfAdjoint.aeval p).isHermitian.eq, ← map_mul,
      trace_aeval_eq_sum_roots_charpoly_of_splits hA.splits_charpoly,
      hA.roots_charpoly_eq_eigenvalues]
    simp [sq]
  rw [← trace_conjTranspose_mul_self_eq_zero_iff, htr,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _]
  simp

/-- A real polynomial vanishes at a real Hermitian matrix exactly when it vanishes at every root
of the characteristic polynomial of the matrix. -/
theorem aeval_eq_zero_iff (hA : A.IsHermitian) (p : ℝ[X]) :
    aeval A p = 0 ↔ ∀ θ ∈ A.charpoly.roots, p.eval θ = 0 := by
  simp [hA.aeval_eq_zero_iff_forall_eigenvalues, hA.roots_charpoly_eq_eigenvalues]

end Matrix.IsHermitian
