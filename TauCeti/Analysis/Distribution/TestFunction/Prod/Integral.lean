/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Analysis.Distribution.TestFunction.Prod
import TauCeti.Analysis.Distribution.TestFunction.Integral

/-!
# Integrals against tensor products of test functions

Let `Ω ⊆ E` and `O ⊆ D` be open subsets of real normed spaces, let `φ` be a real test function
on `Ω` and `ψ` a real test function on `O`, and let `g` be a real function continuous on an open
set `V ⊆ E × D` containing `Ω ×ˢ O`. By Fubini's theorem, the integral of
`(φ ⊗ ψ) g = ((x, y) ↦ φ x ψ y g (x, y))` against a product measure `μ.prod ν` is the average
against `φ` of the slice integrals `∫ ψ(y) g(x, y) dν(y)` (`TestFunction.integral_prodSMulCLM_mul`).
So when these slice integrals take one value `c` on the support of a weight `φ` of integral one,
the integral is `c` (`TestFunction.integral_prodSMulCLM_mul_eq_of_forall_eq`).

## Main results

* `TestFunction.integral_prodSMulCLM_mul`: integrating against a tensor product of test functions
  is averaging the slice integrals.
* `TestFunction.integral_prodSMulCLM_mul_eq_of_forall_eq`: a value common to the slice integrals
  is the integral against a tensor product with a weight of integral one.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions

namespace TestFunction

variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [OpensMeasurableSpace (E × D)]
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ] [SFinite μ]
  {ν : Measure D} [IsFiniteMeasureOnCompacts ν] [SigmaFinite ν]
  {Ω : Opens E} {O : Opens D} {V : Opens (E × D)} {g : E × D → ℝ}

/-- **Averaging against a tensor product of test functions.** For a function `g` continuous on `V`
and test functions `φ` on `Ω` and `ψ` on `O`, with `Ω ×ˢ O ⊆ V`, the integral of `(φ ⊗ ψ) g`
against `μ.prod ν` is the average against `φ` of the slice integrals `∫ ψ(y) g(x, y) dν(y)`. -/
theorem integral_prodSMulCLM_mul (hg : ContinuousOn g V) (hV : (Ω : Set E) ×ˢ (O : Set D) ⊆ V)
    (φ : 𝓓(Ω, ℝ)) (ψ : 𝓓(O, ℝ)) :
    ∫ p, prodSMulCLM ψ hV φ p * g p ∂(μ.prod ν) = ∫ x, φ x * (∫ y, ψ y * g (x, y) ∂ν) ∂μ := by
  -- The integrand is a test function on `V` times a function continuous on `V`.
  have hint := (prodSMulCLM ψ hV φ).integrable_smul_of_continuousOn (μ := μ.prod ν) hg
    (prodSMulCLM ψ hV φ).tsupport_subset
  simp only [prodSMulCLM_apply, smul_eq_mul] at hint ⊢
  rw [integral_prod _ hint]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only
  ring

/-- **A value common to the slices is the integral against a tensor product.** Under the
hypotheses of `TestFunction.integral_prodSMulCLM_mul`, if the slice integrals
`∫ ψ(y) g(x, y) dν(y)` take one value `c` for all `x` in the support of a weight `φ` of integral
one, then the integral of `(φ ⊗ ψ) g` against `μ.prod ν` is `c`. -/
theorem integral_prodSMulCLM_mul_eq_of_forall_eq (hg : ContinuousOn g V)
    (hV : (Ω : Set E) ×ˢ (O : Set D) ⊆ V) (φ : 𝓓(Ω, ℝ)) (ψ : 𝓓(O, ℝ)) (hφ₁ : ∫ x, φ x ∂μ = 1)
    {c : ℝ} (hc : ∀ x ∈ tsupport φ, ∫ y, ψ y * g (x, y) ∂ν = c) :
    ∫ p, prodSMulCLM ψ hV φ p * g p ∂(μ.prod ν) = c := by
  rw [integral_prodSMulCLM_mul hg]
  have h (x : E) : φ x * ∫ y, ψ y * g (x, y) ∂ν = φ x * c := by
    by_cases hx : x ∈ tsupport φ
    · rw [hc x hx]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  simp_rw [h, integral_mul_const, hφ₁, one_mul]

end TestFunction
