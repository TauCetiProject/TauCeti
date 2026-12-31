/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Weak
public import TauCeti.Analysis.Sobolev.ContinuousW1p.Basic

/-!
# The weak Cauchy–Riemann equation on continuous `W^{1,p}` maps

Let `Ω ⊆ ℂ` be an open set with compact closure. An element `u` of
`W^{1,p}(Ω, V) ∩ C⁰(closure Ω, V)` (`TauCeti.ContinuousW1p`) has a distinguished weak derivative
`Du`. It is a weak solution of `∂ₛu + J(z, u) ∂ₜu = η(z, u)` on `Ω` if and only if `Du` satisfies
this equation almost everywhere
(`TauCeti.ContinuousW1p.isWeakCauchyRiemannOn_extendZero_iff`). The continuity and integrability
conditions in `TauCeti.IsWeakCauchyRiemannOn` hold for every element.
-/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace TauCeti.ContinuousW1p

open WeakDerivStep

/-- An element `u` of `W^{1,p}(Ω, V) ∩ C⁰(closure Ω, V)` is a weak solution of
`∂ₛu + J(z, u) ∂ₜu = η(z, u)` on `Ω` if and only if its weak derivative satisfies this equation
almost everywhere. Nothing is assumed about `J` and `η`. -/
theorem isWeakCauchyRiemannOn_extendZero_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {Ω : Opens ℂ} [CompactSpace (closure (Ω : Set ℂ))] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {J : ℂ → V → V →L[ℝ] V} {η : ℂ → V → V} {u : ContinuousW1p volume Ω p V} :
    IsWeakCauchyRiemannOn p Ω J η (prev _ u).extendZero ↔
      ∀ᵐ z ∂volume.restrict (Ω : Set ℂ), weakFDeriv _ u z 1 +
        J z ((prev _ u).extendZero z) (weakFDeriv _ u z Complex.I) =
          η z ((prev _ u).extendZero z) :=
  ⟨fun h ↦ h.ae_eq_of_hasWeakFDerivOn_of_isOpen (hasWeakFDerivOn u), fun h ↦
    isWeakCauchyRiemannOn_iff_of_isOpen.2 ⟨(prev _ u).continuousOn_extendZero.mono subset_closure,
      (ContinuousMap.memLp_extendZero volume p (prev _ u)).memLpLoc, _, hasWeakFDerivOn u,
      (Lp.memLp (weakFDeriv _ u)).memLpLoc, h⟩⟩

end TauCeti.ContinuousW1p
