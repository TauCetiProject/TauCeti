/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Norm-smooth conjugation preserves smooth vectors

Smoothness of the actual conjugation family in the operator norm makes a
bounded operator preserve smooth vectors. The original representation need
not be continuous in the operator norm.
-/

public section

open Manifold
open scoped ContDiff Manifold

namespace ContRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V]
  {π : ContRepresentation 𝕜 G V}

/-- A norm-smooth conjugation orbit makes a bounded operator preserve smooth vectors. -/
theorem IsLieSmoothVector.map_of_contMDiff_conjugation {v : V}
    (hv : IsLieSmoothVector I π v) (B : V →L[𝕜] V)
    (hB : ContMDiff I 𝓘(ℝ, V →L[𝕜] V) ∞ fun g => π g * B * π g⁻¹) :
    IsLieSmoothVector I π (B v) := by
  let R : (V →L[𝕜] V) →L[ℝ] (V →L[ℝ] V) :=
    (ContinuousLinearMap.restrictScalarsIsometry 𝕜 V V ℝ ℝ).toContinuousLinearMap
  have hreal := R.contMDiff.comp hB
  rw [isLieSmoothVector_iff] at hv ⊢
  convert hreal.clm_apply hv using 1
  funext g
  have hinv : π g⁻¹ (π g v) = v := by
    simpa only [inv_inv] using ContRepresentation.apply_inv_apply 𝕜 V π g⁻¹ v
  -- Scalar restriction preserves evaluations; multiplication is composition.
  change π g (B v) = π g (B (π g⁻¹ (π g v)))
  rw [hinv]

end ContRepresentation
