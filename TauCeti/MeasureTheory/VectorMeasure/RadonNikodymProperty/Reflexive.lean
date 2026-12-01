/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.RestrictScalars
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.SeparableDual

/-!
# Separable reflexive spaces have the Radon–Nikodým property

A separable reflexive real or complex normed space `X` has the Radon–Nikodým property with
respect to every σ-finite measure, and in particular has the intrinsic Radon–Nikodým property.
Thus, for a σ-finite measure `μ`, every `X`-valued vector measure of finite variation whose
variation is absolutely continuous with respect to `μ` has a Bochner density with respect to `μ`.

Reflexivity means that the canonical embedding `X → X⋆⋆` is onto. Being an isometry, it is then
a linear isometric equivalence, so `X` is isomorphic to `X⋆⋆`, the dual of the space `X⋆`, and
this dual is separable because `X` is. Separable dual spaces have the Radon–Nikodým property
(`MeasureTheory.Measure.hasRNPWith_strongDual_of_separable`), and the property is invariant under
continuous linear equivalences. A complex reflexive space is reflexive as a real space
(`TauCeti.surjective_inclusionInDoubleDual_iff_real`), and the Radon–Nikodým property only
concerns the real structure.

Every closed subspace of a reflexive space is reflexive
(`Submodule.surjective_inclusionInDoubleDual`), so these results apply to the closed separable
subspaces of an arbitrary reflexive space. The Radon–Nikodým property of a space is determined by
its closed separable subspaces, so this separable case is the core of the theorem that every
reflexive space has the Radon–Nikodým property.

## Main declarations

* `TauCeti.hasRNPWith_of_surjective_inclusionInDoubleDual`: a separable reflexive space has the
  Radon–Nikodým property with respect to every σ-finite measure.
* `TauCeti.hasRNP_of_surjective_inclusionInDoubleDual`: a separable reflexive space has the
  Radon–Nikodým property.

## References

* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, American Mathematical
  Society, 1977, Chapter III, §2.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Theorem 1.3.21.
-/

public section

open MeasureTheory NormedSpace

namespace TauCeti

variable {S : Type*} [MeasurableSpace S]
  {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]
  [IsScalarTower ℝ 𝕜 X] [TopologicalSpace.SeparableSpace X]

/-- **Separable reflexive spaces have the Radon–Nikodým property** with respect to every
σ-finite measure. The space may be real or complex. -/
theorem hasRNPWith_of_surjective_inclusionInDoubleDual
    (hX : Function.Surjective (inclusionInDoubleDual 𝕜 X)) (μ : Measure S) [SigmaFinite μ] :
    HasRNPWith X μ := by
  have hXℝ := surjective_inclusionInDoubleDual_iff_real.1 hX
  -- `X` is isomorphic to the dual of `X⋆`, and this dual is separable.
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ (StrongDual ℝ X)) :=
    hXℝ.denseRange.separableSpace (inclusionInDoubleDual ℝ X).continuous
  exact ((LinearIsometryEquiv.ofSurjective (inclusionInDoubleDualLi ℝ) hXℝ :
    X ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ X)).toContinuousLinearEquiv.hasRNPWith_iff).2
      (Measure.hasRNPWith_strongDual_of_separable μ)

/-- **Separable reflexive spaces have the Radon–Nikodým property.** The space may be real or
complex. -/
theorem hasRNP_of_surjective_inclusionInDoubleDual
    (hX : Function.Surjective (inclusionInDoubleDual 𝕜 X)) : HasRNP X :=
  hasRNP_def.2 (hasRNPWith_of_surjective_inclusionInDoubleDual hX _)

end TauCeti
