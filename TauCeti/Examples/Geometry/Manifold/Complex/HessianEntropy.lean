/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Geometry.Manifold.Complex.HessianEntropy

/-!
# Constant log-density in the complex Hessian entropy bound

For `F = a` constant, volume normalization gives the mass `exp(n a)` and the entropy
`exp(n a) |a|^p`. This is the constant-density check in ComplexHessianEquations §3.4.
-/

open Module TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NeZero (finrank ℂ E)] {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ∞ X] [CompactSpace X] [Nonempty X]
  {κ : SmoothTwoForm 𝓘(ℝ, E) X}

example (hκ : κ.Tames (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (a p : ℝ) (hp : 0 ≤ p) :
    Real.exp (finrank ℂ E * a) ≤ Real.exp (finrank ℂ E * a) * |a| ^ p + Real.exp (finrank ℂ E) := by
  have hV := hκ.formPowIntegral_one_pos.ne'
  -- Use the general mass bound with the constant function of value `a`.
  have hF : Continuous (fun _ : X ↦ a) := continuous_const
  simpa only [div_formPowIntegral_const κ hV, hessianEntropy_const κ hV] using
    hκ.div_formPowIntegral_exp_le_hessianEntropy_add_exp hF hp
