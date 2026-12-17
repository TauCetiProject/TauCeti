/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ImplicitFunction.Contracting
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Hypergradients through a contracting fixed point

Let the inner solution `w l` be the fixed point of the contraction `Φ (l, ·)`. The
hypergradient is the derivative of the outer objective `l ↦ E (l, w l)`. It includes both
the direct dependence of `E` on the parameter and the effect of moving the fixed point.

* `TauCeti.hasFDerivAt_comp_fixedPointMap` gives the formula
  `∂₁E + ∂₂E ∘ (1 - ∂₂Φ)⁻¹ ∘ ∂₁Φ`. Each first partial is written as the restriction
  of the joint derivative along `ContinuousLinearMap.inl`.
* `TauCeti.hasFDerivAt_comp_fixedPointMap_of_comp_eq` gives the adjoint form. For a scalar
  objective it suffices to solve one equation for a continuous linear functional on the
  weight space, independently of the dimension of the parameter space.

See Grazzi, Franceschi, Pontil and Salzo,
[On the Iteration Complexity of Hypergradient Computation](https://arxiv.org/abs/2006.16218),
Lemma 2.2 and Theorem A.1. The formulas here also apply to vector-valued objectives.
-/

public section

open scoped NNReal
open ContinuousLinearMap

namespace TauCeti

variable {𝕜 Λ W Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup Λ] [NormedSpace 𝕜 Λ]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {Φ : Λ × W → W} {E : Λ × W → Y} {q : ℝ≥0}
  (hc : ∀ l, ContractingWith q fun w ↦ Φ (l, w)) {l : Λ}

/-- **Fixed-point hypergradient.** The derivative of the outer objective along the inner
solution is its parameter derivative plus its weight derivative applied to the sensitivity
of the fixed point. All partial derivatives are evaluated at the solution. -/
theorem hasFDerivAt_comp_fixedPointMap (hΦ : DifferentiableAt 𝕜 Φ (l, fixedPointMap Φ hc l))
    (hE : DifferentiableAt 𝕜 E (l, fixedPointMap Φ hc l)) :
    HasFDerivAt (fun x ↦ E (x, fixedPointMap Φ hc x))
      (fderiv 𝕜 E (l, fixedPointMap Φ hc l) ∘L .inl 𝕜 Λ W +
        spatialFDeriv (𝕜 := 𝕜) E (fixedPointMap Φ hc l) l ∘L
          ((1 - spatialFDeriv (𝕜 := 𝕜) Φ (fixedPointMap Φ hc l) l).inverse ∘L
            (fderiv 𝕜 Φ (l, fixedPointMap Φ hc l) ∘L .inl 𝕜 Λ W))) l := by
  rw [spatialFDeriv_def E]
  exact HasFDerivAt.superposition (A := fun x w ↦ E (x, w)) hE.hasFDerivAt
    (hasFDerivAt_fixedPointMap hc hΦ)

/-- **Adjoint form of the fixed-point hypergradient.** Any solution `v` of the equation
`v ∘ (1 - ∂₂Φ) = ∂₂E` yields the hypergradient as `∂₁E + v ∘ ∂₁Φ`. -/
theorem hasFDerivAt_comp_fixedPointMap_of_comp_eq
    (hΦ : DifferentiableAt 𝕜 Φ (l, fixedPointMap Φ hc l))
    (hE : DifferentiableAt 𝕜 E (l, fixedPointMap Φ hc l)) {v : W →L[𝕜] Y}
    (hv : v ∘L (1 - spatialFDeriv (𝕜 := 𝕜) Φ (fixedPointMap Φ hc l) l) =
      spatialFDeriv (𝕜 := 𝕜) E (fixedPointMap Φ hc l) l) :
    HasFDerivAt (fun x ↦ E (x, fixedPointMap Φ hc x))
      (fderiv 𝕜 E (l, fixedPointMap Φ hc l) ∘L .inl 𝕜 Λ W +
        v ∘L (fderiv 𝕜 Φ (l, fixedPointMap Φ hc l) ∘L .inl 𝕜 Λ W)) l := by
  refine (hasFDerivAt_comp_fixedPointMap hc hΦ hE).congr_fderiv ?_
  obtain ⟨e, he⟩ := (hc l).isInvertible_one_sub_fderiv (𝕜 := 𝕜) (fixedPointMap Φ hc l)
  rw [fderiv_timeSlice hΦ] at he
  rw [← he] at hv
  rw [← he, inverse_equiv, ← comp_assoc, ← (e.eq_comp_toContinuousLinearMap_symm _ _).mpr hv]

end TauCeti
