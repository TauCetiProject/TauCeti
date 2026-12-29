/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ContMDiffSection

/-!
# The distributional sections of `Cᵏ` sections in `W^{k,p}`

A `Cᵏ` section `s` of a vector bundle `V` is an element of the Sobolev space `W^{k,p}(V)` of a
finite bundle atlas (`TauCeti.SobolevSection.ofContMDiffSection`), and every element of `W^{k,p}(V)`
is a distributional section of `V` (`TauCeti.SobolevSection.toBundleDistribution`). This file
records that the two constructions are compatible: the distributional section of the Sobolev
section of `s` is the distributional section of `s`.

## Main results

* `TauCeti.SobolevSection.toBundleDistribution_ofContMDiffSection`: the compatibility.
-/

public section

open Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal

universe u

namespace TauCeti.SobolevSection

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  (A : FiniteBundleAtlas E M F V) (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)]
  (k : ℕ)

/-- The Sobolev section of a `Cᵏ` section represents its distributional section. -/
@[simp]
theorem toBundleDistribution_ofContMDiffSection (s : Cₛ^k⟮𝓘(ℝ, E); F, V⟯) :
    toBundleDistribution A μ p k (ofContMDiffSection A μ p k s) =
      BundleDistribution.ofSection 𝓘(ℝ, E) F s :=
  toBundleDistribution_eq_ofSection (chartValueL_ofContMDiffSection_ae A μ p k s)

end TauCeti.SobolevSection
