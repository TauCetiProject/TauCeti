/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Pi

/-!
# Projections and inclusions of finite orthogonal direct sums of Hermitian bundles

Let `E i`, for `i` in a finite type `ι`, be smooth complex vector bundles with Hermitian metrics
over a manifold `M` modelled on `ℝⁿ`, and `TauCeti.HermitianPi ℂ E` their direct sum with the
orthogonal sum of the metrics. The projections `Γ(⊕ E i) → Γ(E i)` and the inclusions
`Γ(E i) → Γ(⊕ E i)` of smooth sections are linear over the smooth functions, so they are classical
pseudodifferential operators of order `0`. By
`TauCeti.HermitianPi.isPiDecomposition_singleLinearMap_projLinearMap` and
`TauCeti.HermitianPi.integral_inner_singleLinearMap` they decompose `Γ(⊕ E i)` into the `Γ(E i)`
and are formal adjoints of each other, so `HermitianPi ℂ E` can be used as the bundle of the even,
or of the odd, terms of an elliptic complex
(`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.GradedComplex`). For two
summands see `TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HermitianSum`.
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

namespace HermitianPi

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {ι : Type*} [Fintype ι]
  {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℂ (V i)]
  {E : ι → M → Type*} [∀ i, TopologicalSpace (TotalSpace (V i) (E i))]
  [∀ i x, NormedAddCommGroup (E i x)] [∀ i x, InnerProductSpace ℂ (E i x)]
  [∀ i, FiberBundle (V i) (E i)] [∀ i, VectorBundle ℝ (V i) (E i)]
  [∀ i, VectorBundle ℂ (V i) (E i)]
  [∀ i, ContMDiffVectorBundle ∞ (V i) (E i) 𝓘(ℝ, CoordinateSpace n)]

/-- The projection `Γ(⊕ E i) → Γ(E i)` is a classical pseudodifferential operator of order `0`. -/
theorem projLinearMap_mem_sectionClassicalPseudodifferentialOperators (i : ι) :
    projLinearMap E V 𝓘(ℝ, CoordinateSpace n) ∞ i ∈
      sectionClassicalPseudodifferentialOperators 0 :=
  mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul
    (projLinearMap_smul_function i · ·)

/-- The inclusion `Γ(E i) → Γ(⊕ E i)` is a classical pseudodifferential operator of order `0`. -/
theorem singleLinearMap_mem_sectionClassicalPseudodifferentialOperators [DecidableEq ι] (i : ι) :
    singleLinearMap E V 𝓘(ℝ, CoordinateSpace n) ∞ i ∈
      sectionClassicalPseudodifferentialOperators 0 :=
  mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul
    (singleLinearMap_smul_function i · ·)

end HermitianPi

end TauCeti
