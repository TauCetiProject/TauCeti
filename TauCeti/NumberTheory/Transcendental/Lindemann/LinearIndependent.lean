/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Algebraic.Defs
public import TauCeti.NumberTheory.Transcendental.Lindemann.ExpSum

import Mathlib.NumberTheory.Transcendental.Lindemann.Basic
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Injectivity of the exponential evaluation over algebraic numbers

Let `K` be a field algebraic over `ℚ` with an embedding into `ℂ` (an `Algebra K ℂ` structure).
A formal exponential sum `x = ∑ δ_γ [γ] ∈ K[K]` evaluates to the complex number
`expEval K x = ∑ δ_γ exp γ`.

* `linearIndependent_exp_algebraMap`: the exponentials of the elements of `K` are linearly
  independent over `K`. This is the special case of Mathlib's `Complex.linearIndependent_exp`
  with exponents and coefficients in `K`.
* `expEval_injective`: the same statement as injectivity of `expEval K : K[K] →ₐ[K] ℂ`.
-/

public section

namespace TauCeti.LindemannWeierstrass

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [Algebra K ℂ]

/-- **The Lindemann–Weierstrass theorem over a field of algebraic numbers**, linear independence
form. Let `K` be an algebraic extension of `ℚ` embedded in `ℂ`. Then the exponentials of the
elements of `K` are linearly independent over `K`. This is the special case of Mathlib's
`Complex.linearIndependent_exp` with exponents and coefficients in `K`. -/
theorem linearIndependent_exp_algebraMap :
    LinearIndependent K fun γ : K ↦ Complex.exp (algebraMap K ℂ γ) := by
  have hint (c : K) : IsIntegral ℚ (algebraMap K ℂ c) :=
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algebraMap.isIntegral
  have h := Complex.linearIndependent_exp (fun γ : K ↦ algebraMap K ℂ γ)
    (fun γ ↦ (hint γ).isAlgebraic) (algebraMap K ℂ).injective
  -- A `K`-linear relation is a relation over the algebraic numbers `integralClosure ℚ ℂ`.
  refine linearIndependent_iff'.2 fun s g hg i hi ↦ ?_
  have := linearIndependent_iff'.1 h s (fun γ ↦ ⟨algebraMap K ℂ (g γ), hint (g γ)⟩)
    (by simpa [Algebra.smul_def] using hg) i hi
  simpa [Subtype.ext_iff] using this

/-- **The Lindemann–Weierstrass theorem over a field of algebraic numbers.** Let `K` be an
algebraic extension of `ℚ` embedded in `ℂ`. Then the exponential evaluation
`∑ δ_γ [γ] ↦ ∑ δ_γ exp γ` of formal sums in `K[K]` is injective. -/
theorem expEval_injective : Function.Injective (expEval K) := by
  intro x y hxy
  refine AddMonoidAlgebra.coeff_injective (linearIndependent_exp_algebraMap (K := K) ?_)
  simpa [expEval_apply, Finsupp.linearCombination_apply, Finsupp.sum, Algebra.smul_def] using hxy

end TauCeti.LindemannWeierstrass
