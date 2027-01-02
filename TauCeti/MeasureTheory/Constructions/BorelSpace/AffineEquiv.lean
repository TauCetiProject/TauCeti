/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Borel measurability of affine bijections

An affine bijection of finite-dimensional normed affine spaces over a complete field is a
homeomorphism, and hence a measurable embedding for the Borel σ-algebras.

## Main results

* `AffineEquiv.measurableEmbedding_of_finiteDimensional`: an affine bijection of finite-dimensional
  normed affine spaces is a measurable embedding.
-/

public section

namespace AffineEquiv

/-- An affine bijection of finite-dimensional normed affine spaces over a complete field is a
measurable embedding. -/
theorem measurableEmbedding_of_finiteDimensional {𝕜 V W P Q : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    [MetricSpace P] [NormedAddTorsor V P] [MeasurableSpace P] [BorelSpace P]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] [MetricSpace Q] [NormedAddTorsor W Q]
    [MeasurableSpace Q] [BorelSpace Q] (f : P ≃ᵃ[𝕜] Q) : MeasurableEmbedding f :=
  f.toContinuousAffineEquiv.toHomeomorph.measurableEmbedding

end AffineEquiv
