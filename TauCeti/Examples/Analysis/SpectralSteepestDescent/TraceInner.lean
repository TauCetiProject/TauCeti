/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Operator.TraceInner

/-!
# Checks for the real trace pairing

* The identity pairs with itself to the dimension: `⟪1, 1⟫ = dim E`.
* Over `ℂ`, `⟪A, i • A⟫ = 0`. A pairing that kept the imaginary part of `tr (A† B)` would give
  `i ‖A‖_F²` instead; the real part is what makes `LinearMap.traceInner` a real inner product.
-/

public section

open Module

/-- The identity pairs with itself to the dimension. -/
example {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    LinearMap.traceInner (LinearMap.id : E →ₗ[𝕜] E) LinearMap.id = finrank 𝕜 E := by
  rw [LinearMap.traceInner_def, LinearMap.adjoint_id, LinearMap.id_comp, LinearMap.trace_id,
    RCLike.natCast_re]

/-- Over `ℂ`, a map is orthogonal to its multiple by `i` in the real trace pairing. -/
example {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (A : E →ₗ[ℂ] F) : LinearMap.traceInner A (Complex.I • A) = 0 := by
  rw [LinearMap.traceInner_def, LinearMap.comp_smul, map_smul,
    ← TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_eq_trace]
  simp only [smul_eq_mul, RCLike.re_to_complex, RCLike.ofReal_eq_complex_ofReal,
    Complex.I_mul_re, Complex.ofReal_im, neg_zero]
