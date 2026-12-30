/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EnergyNorm
public import TauCeti.Analysis.Matrix.SpectralMeasure.Vector
import TauCeti.Analysis.Matrix.SpectralMeasure.Krylov

/-!
# The energy norm and the scalar spectral measure

Let `A` be a positive semidefinite matrix, `b` a vector and `μ` the scalar spectral measure of `A`
at `b`. The squared energy norm of `p(A) b` is the integral of `t |p(t)|²` against `μ`, for a
polynomial `p` with real or complex coefficients. The errors of Krylov methods for `A x = b` have
the form `p(A) e₀`, so this expresses their energy norms through the spectral measure of `A` at the
initial error `e₀`.

## Main results

* `Matrix.PosSemidef.energyNorm_aeval_mulVec_sq`: `‖p(A) b‖_A² = ∫ t |p(t)|² dμ`.
-/

public section

open Polynomial
open scoped ComplexOrder

namespace Matrix

/-- The squared energy norm of `p(A) b` is `∫ t |p(t)|² dμ`, for a positive semidefinite matrix `A`,
the scalar spectral measure `μ` of `A` at `b`, and a polynomial `p` with real or complex
coefficients. -/
theorem PosSemidef.energyNorm_aeval_mulVec_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [RCLike 𝕜] {A : Matrix ι ι 𝕜} {R : Type*} [CommSemiring R] [Algebra R 𝕜]
    (hA : A.PosSemidef) (b : ι → 𝕜) (p : R[X]) :
    energyNorm A (aeval A p *ᵥ b) ^ 2 =
      ∫ t, t * ‖aeval (t : 𝕜) p‖ ^ 2 ∂hA.isHermitian.vectorSpectralMeasure b := by
  -- the quadratic form of `A` at `v` is the mean of the spectral measure of `A` at `v`
  have h := hA.isHermitian.integral_pow_vectorSpectralMeasure (aeval A p *ᵥ b) 1
  simp only [pow_one] at h
  rw [hA.energyNorm_sq, ← h, RCLike.ofReal_re, hA.isHermitian.integral_vectorSpectralMeasure,
    hA.isHermitian.integral_vectorSpectralMeasure]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hA.isHermitian.eigenvectorBasis_repr_aeval_mulVec, norm_mul, smul_eq_mul, smul_eq_mul]
  ring

end Matrix
