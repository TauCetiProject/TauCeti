/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.InvariantVectorField.Deriv
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
import TauCeti.Geometry.Manifold.VectorField.ComplexDerivation

/-!
# Invariant derivatives as operators on complex smooth functions

Let `G` be a real Lie group with Lie algebra `𝔤 = GroupLieAlgebra I G`. For `X` in `𝔤`, the left
differentiation `L_X f (g) = d/dt|₀ f (exp(tX) g)` and the right differentiation
`R_X f (g) = d/dt|₀ f (g exp(tX))` of `TauCeti.Geometry.Lie.InvariantVectorField.Deriv` are
`ℂ`-linear operators on the complex-valued smooth functions on `G`. They are the complexifications
(`Derivation.complexify`) of the derivations given by the right- and the left-invariant vector field
of `X`.

## Main definitions

* `TauCeti.smoothLeftDeriv X`, `TauCeti.smoothRightDeriv X`: left and right differentiation as
  `ℂ`-linear operators on complex smooth functions.

## Main results

* `TauCeti.smoothLeftDeriv_smoothRightDeriv`: left and right differentiation commute.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]

/-- Left differentiation `L_X f (g) = d/dt|₀ f (exp(tX) g)` as a `ℂ`-linear operator on complex
smooth functions. -/
def smoothLeftDeriv (X : GroupLieAlgebra I G) :
    C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ :=
  (Derivation.complexify (vectorFieldDerivation
    ⟨mulRightInvariantVectorField X, contMDiff_mulRightInvariantVectorField_infty X⟩)).toLinearMap

@[simp]
theorem coe_smoothLeftDeriv (X : GroupLieAlgebra I G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    ⇑(smoothLeftDeriv X f) = frameDeriv I mulRightInvariantVectorField X f :=
  funext fun g ↦ (ContMDiffSection.complexify_vectorFieldDerivation_apply_apply _ f g).trans
    (frameDeriv_apply mulRightInvariantVectorField X f g).symm

/-- Right differentiation `R_X f (g) = d/dt|₀ f (g exp(tX))` as a `ℂ`-linear operator on complex
smooth functions. -/
def smoothRightDeriv (X : GroupLieAlgebra I G) :
    C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ :=
  (Derivation.complexify (vectorFieldDerivation
    ⟨mulInvariantVectorField X, contMDiff_mulInvariantVectorField_infty X⟩)).toLinearMap

@[simp]
theorem coe_smoothRightDeriv (X : GroupLieAlgebra I G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    ⇑(smoothRightDeriv X f) = frameDeriv I mulInvariantVectorField X f :=
  funext fun g ↦ (ContMDiffSection.complexify_vectorFieldDerivation_apply_apply _ f g).trans
    (frameDeriv_apply mulInvariantVectorField X f g).symm

/-- Left and right differentiation commute. -/
theorem smoothLeftDeriv_smoothRightDeriv [CompleteSpace E] (X Y : GroupLieAlgebra I G)
    (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    smoothLeftDeriv X (smoothRightDeriv Y f) = smoothRightDeriv Y (smoothLeftDeriv X f) :=
  ContMDiffMap.coe_injective <| by
    simpa only [coe_smoothLeftDeriv, coe_smoothRightDeriv] using
      frameDeriv_mulRightInvariantVectorField_mulInvariantVectorField_comm X Y f.contMDiff

end TauCeti
