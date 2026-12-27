/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Basic

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.DisplacementConvexity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Displacement convexity of Boltzmann entropy

McCann's criterion for the integrand `r log r` reduces to convexity and monotonicity of
`-d log s`. This gives the entropy part of the displacement estimate for Gibbs laws.
-/

public section

open MeasureTheory Set Module
open scoped Gradient

open TauCeti

/-- Boltzmann entropy against Haar measure is convex along interpolation from the identity
to a convex gradient. The endpoints may have infinite positive entropy. -/
theorem MeasureTheory.Measure.boltzmannEntropy_map_smul_add_smul_gradient_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [ρ.IsAddHaarMeasure] {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥) {μ : Measure E}
    [SigmaFinite μ] (hμ : μ ≪ ρ) (hμD : ∀ᵐ x ∂μ, x ∈ interior {x | f x ≠ ⊤})
    (h₀ : boltzmannEntropy ρ μ ≠ ⊥)
    (h₁ : boltzmannEntropy ρ (μ.map (∇ fun x => (f x).toReal)) ≠ ⊥) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    boltzmannEntropy ρ (μ.map fun x => (1 - t) • x + t • (∇ fun y => (f y).toReal) x) ≤
      ((1 - t : ℝ) : EReal) * boltzmannEntropy ρ μ +
        (t : EReal) * boltzmannEntropy ρ (μ.map (∇ fun x => (f x).toReal)) := by
  simp only [boltzmannEntropy_def] at h₀ h₁ ⊢
  let d := finrank ℝ E
  have heq : (fun s : ℝ ↦ s ^ d * ((s ^ d)⁻¹ * Real.log (s ^ d)⁻¹)) =
      fun s ↦ (d : ℝ) * -Real.log s := by
    funext s
    by_cases h : s ^ d = 0
    · rw [h, zero_mul, mul_neg, ← Real.log_pow, h, Real.log_zero, neg_zero]
    rw [← mul_assoc, mul_inv_cancel₀ h, one_mul, Real.log_inv, Real.log_pow, mul_neg]
  refine internalEnergy_map_smul_add_smul_gradient_le ρ (by simp) ?_ ?_ hf hbot hμ hμD h₀ h₁ ht
  · rw [heq]
    exact strictConcaveOn_log_Ioi.concaveOn.neg.smul (Nat.cast_nonneg d)
  · rw [heq]
    exact fun x hx y _ hxy ↦ mul_le_mul_of_nonneg_left
      (neg_le_neg (Real.log_le_log hx hxy)) (Nat.cast_nonneg d)
