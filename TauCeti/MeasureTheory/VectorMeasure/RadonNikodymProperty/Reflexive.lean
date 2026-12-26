/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.LpDual
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.BochnerDual
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.RestrictScalars
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.SeparableDual
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Trim

/-!
# Reflexive spaces have the Radon–Nikodým property

A reflexive real or complex normed space `X` has the Radon–Nikodým property with respect to every
σ-finite measure, and in particular has the intrinsic Radon–Nikodým property. Thus, for a σ-finite
measure `μ`, every `X`-valued vector measure of finite variation whose variation is absolutely
continuous with respect to `μ` has a Bochner density with respect to `μ`. Neither separability of
`X` nor countable generation of the measurable space is assumed.

As a consequence, for a reflexive space `X` and `1 ≤ p < ∞`, every bounded linear functional on the
Bochner space `Lᵖ(μ; X)` is given by integration against a function in `L^q(μ; X⋆)`, where `q` is
the conjugate exponent: the integral pairing
`TauCeti.bochnerDualMap 𝕜 X μ p q : L^q(μ; X⋆) → (Lᵖ(μ; X))⋆` is onto. This holds for every
σ-finite measure `μ`, and for an arbitrary measure `μ` when `1 < p`.

## The argument

Reflexivity means that the canonical embedding `X → X⋆⋆` is onto. Being an isometry, it is then
a linear isometric equivalence, so `X` is isomorphic to `X⋆⋆`, the dual of the space `X⋆`. If `X`
is separable, so is this dual, and separable dual spaces have the Radon–Nikodým property
(`MeasureTheory.Measure.hasRNPWith_strongDual_of_separable`). The property is invariant under
continuous linear equivalences. A complex reflexive space is reflexive as a real space
(`TauCeti.surjective_inclusionInDoubleDual_iff_real`), and the Radon–Nikodým property only
concerns the real structure.

For a general reflexive space, every closed subspace is reflexive
(`Submodule.surjective_inclusionInDoubleDual`), so every closed separable subspace has the
Radon–Nikodým property. This suffices, because the Radon–Nikodým property with respect to a
σ-finite measure is determined by the closed separable subspaces
(`TauCeti.hasRNPWith_iff_forall_isSeparable_of_sigmaFinite`).

The dual `X⋆` of a reflexive space is reflexive
(`TauCeti.surjective_inclusionInDoubleDual_strongDual`), so it has the Radon–Nikodým property,
and the integral pairing is onto by `TauCeti.HasRNP.bochnerDualMap_surjective`.

## Main declarations

* `TauCeti.hasRNPWith_of_surjective_inclusionInDoubleDual`: a reflexive space has the
  Radon–Nikodým property with respect to every σ-finite measure.
* `TauCeti.hasRNP_of_surjective_inclusionInDoubleDual`: a reflexive space has the Radon–Nikodým
  property.
* `TauCeti.HasRNP.of_finiteDimensional`: a finite-dimensional real normed space has the
  Radon–Nikodým property.
* `TauCeti.HasRNP.of_innerProductSpace`: a real or complex Hilbert space has the Radon–Nikodým
  property.
* `TauCeti.bochnerDualMap_surjective_of_surjective_inclusionInDoubleDual`: for a reflexive space
  `X` and `1 ≤ p < ∞`, the integral pairing `L^q(μ; X⋆) → (Lᵖ(μ; X))⋆` is onto, if `1 < p` or the
  measure `μ` is σ-finite.

## References

* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, American Mathematical
  Society, 1977, Chapter III, §2.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Theorem 1.3.10, Corollary 1.3.13, Theorem 1.3.21 and the proof of
  Theorem 1.3.26.
-/

public section

open MeasureTheory NormedSpace
open scoped ENNReal

namespace TauCeti

variable {S : Type*} [MeasurableSpace S]

/-- A separable reflexive real normed space has the Radon–Nikodým property with respect to every
σ-finite measure: it is isomorphic to the dual of its dual, and this dual is separable. -/
private theorem hasRNPWith_of_surjective_inclusionInDoubleDual_of_separableSpace
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace.SeparableSpace X]
    (hX : Function.Surjective (inclusionInDoubleDual ℝ X)) (μ : Measure S) [SigmaFinite μ] :
    HasRNPWith X μ := by
  -- `X` is isomorphic to the dual of `X⋆`, and this dual is separable.
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ (StrongDual ℝ X)) :=
    hX.denseRange.separableSpace (inclusionInDoubleDual ℝ X).continuous
  exact ((LinearIsometryEquiv.ofSurjective (inclusionInDoubleDualLi ℝ) hX :
    X ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ X)).toContinuousLinearEquiv.hasRNPWith_iff).2
      (Measure.hasRNPWith_strongDual_of_separable μ)

section RealStructure

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]
  [IsScalarTower ℝ 𝕜 X]

/-- **Reflexive spaces have the Radon–Nikodým property** with respect to every σ-finite measure.
The space may be real or complex, and it need not be separable. -/
theorem hasRNPWith_of_surjective_inclusionInDoubleDual
    (hX : Function.Surjective (inclusionInDoubleDual 𝕜 X)) (μ : Measure S) [SigmaFinite μ] :
    HasRNPWith X μ := by
  have hXℝ := surjective_inclusionInDoubleDual_iff_real.1 hX
  -- Only the closed separable subspaces matter; they are reflexive.
  refine hasRNPWith_iff_forall_isSeparable_of_sigmaFinite.2 fun E hE hEsep => ?_
  have : TopologicalSpace.SeparableSpace E := hEsep.separableSpace
  exact hasRNPWith_of_surjective_inclusionInDoubleDual_of_separableSpace
    (E.surjective_inclusionInDoubleDual hE hXℝ) μ

/-- **Reflexive spaces have the Radon–Nikodým property.** The space may be real or complex, and it
need not be separable. -/
theorem hasRNP_of_surjective_inclusionInDoubleDual
    (hX : Function.Surjective (inclusionInDoubleDual 𝕜 X)) : HasRNP X :=
  hasRNP_def.2 (hasRNPWith_of_surjective_inclusionInDoubleDual hX _)

end RealStructure

/-- A finite-dimensional real normed space has the Radon–Nikodým property, since it is
reflexive. -/
theorem HasRNP.of_finiteDimensional {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] : HasRNP X :=
  hasRNP_of_surjective_inclusionInDoubleDual (𝕜 := ℝ)
    surjective_inclusionInDoubleDual_of_finiteDimensional

/-- A real or complex Hilbert space has the Radon–Nikodým property, since it is reflexive. It need
not be separable. -/
theorem HasRNP.of_innerProductSpace (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] :
    HasRNP H :=
  hasRNP_of_surjective_inclusionInDoubleDual (𝕜 := 𝕜)
    surjective_inclusionInDoubleDual_of_innerProductSpace

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Duality of Bochner spaces with reflexive targets.** Let `X` be a reflexive real or complex
normed space, `1 ≤ p < ∞` and `q` the Hölder conjugate exponent, and suppose that `1 < p` or that
the measure `μ` is σ-finite. Then every functional on `Lᵖ(μ; X)` is the integral pairing with some
`g ∈ L^q(μ; X⋆)`: the map `TauCeti.bochnerDualMap 𝕜 X μ p q` is onto. For a Hilbert space and a
σ-finite measure this is `TauCeti.bochnerDualMap_surjective`, which is proved there without the
Radon–Nikodým property. -/
theorem bochnerDualMap_surjective_of_surjective_inclusionInDoubleDual {μ : Measure S}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hX : Function.Surjective (inclusionInDoubleDual 𝕜 X)) (hp : p ≠ ∞)
    (hμ : p ≠ 1 ∨ SigmaFinite μ) :
    Function.Surjective (bochnerDualMap 𝕜 X μ p q) :=
  (hasRNP_of_surjective_inclusionInDoubleDual
    (surjective_inclusionInDoubleDual_strongDual hX)).bochnerDualMap_surjective hp hμ

end TauCeti
