/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.Topology
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Composition of smooth embeddings

Over an `RCLike` scalar field, composition of `C^n` smooth embeddings with `1 ≤ n` is defined
when the source and final target are boundaryless and the final target model is
finite-dimensional. These are the hypotheses of `Manifold.IsSmoothEmbedding.comp`; no boundary
hypothesis is needed on the middle manifold.

Postcomposition with a fixed smooth embedding is continuous for the weak Whitney topology when
the source manifold is compact and its model is locally compact. Precomposition with a fixed
smooth embedding uses joint continuity of composition, so it additionally requires compactness of
the middle manifold and local compactness of its model.

## Main declarations

* `TauCeti.SmoothEmbedding.comp`: composition of bundled smooth embeddings.
* `TauCeti.SmoothEmbedding.continuous_postcomp_weakWhitney`: continuity of postcomposition.
* `TauCeti.SmoothEmbedding.continuous_precomp_weakWhitney`: continuity of precomposition.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti.SmoothEmbedding

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners 𝕜 EP HP}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {n : ℕ∞ω} [I.Boundaryless] [IP.Boundaryless]
  [IsManifold I n M] [IsManifold J n N] [IsManifold IP n P]

/-- The composite of two bundled `C^n` smooth embeddings over an `RCLike` scalar field, for
`1 ≤ n`, a boundaryless source and final target, and a finite-dimensional final target model. -/
def comp [FiniteDimensional 𝕜 EP] (g : SmoothEmbedding J IP n N P)
    (f : SmoothEmbedding I J n M N) (hn : 1 ≤ n) : SmoothEmbedding I IP n M P :=
  ofIsSmoothEmbedding (g ∘ f) (by
    let _ : CompleteSpace EP := FiniteDimensional.completeSpace 𝕜 EP
    exact g.isSmoothEmbedding.comp f.isSmoothEmbedding hn)

/-- Composition of smooth embeddings is composition of their underlying functions. -/
@[simp]
theorem comp_apply [FiniteDimensional 𝕜 EP] (g : SmoothEmbedding J IP n N P)
    (f : SmoothEmbedding I J n M N) (hn : 1 ≤ n) (x : M) :
    (g.comp f hn) x = g (f x) := by
  rw [comp, ofIsSmoothEmbedding_apply, Function.comp_apply]

/-- The bundled smooth map underlying a composite is the composite of the bundled smooth maps. -/
@[simp]
theorem toContMDiffMap_comp [FiniteDimensional 𝕜 EP] (g : SmoothEmbedding J IP n N P)
    (f : SmoothEmbedding I J n M N) (hn : 1 ≤ n) :
    (g.comp f hn).toContMDiffMap = g.toContMDiffMap.comp f.toContMDiffMap := by
  apply ContMDiffMap.ext
  intro x
  simp only [coe_toContMDiffMap, comp_apply, ContMDiffMap.comp_apply]

open scoped TauCeti.SmoothEmbeddingWeakWhitney

/-- Postcomposition with a fixed smooth embedding is continuous for the weak Whitney topology.
The common source is compact and its model is locally compact. -/
theorem continuous_postcomp_weakWhitney [CompactSpace M] [LocallyCompactSpace E]
    [FiniteDimensional 𝕜 EP] (g : SmoothEmbedding J IP n N P) (hn : 1 ≤ n) :
    Continuous fun f : SmoothEmbedding I J n M N ↦ g.comp f hn := by
  apply continuous_weakWhitney_iff.mpr
  have hc : Continuous (fun f : SmoothEmbedding I J n M N ↦
      g.toContMDiffMap.comp f.toContMDiffMap) :=
    (ContMDiffMap.continuous_postcomp_manifoldWeakWhitney g.toContMDiffMap).comp
      continuous_toContMDiffMap
  refine hc.congr fun f ↦ ?_
  exact (toContMDiffMap_comp g f hn).symm

/-- Precomposition with a fixed smooth embedding is continuous for the weak Whitney topology.
Both the source and the middle manifold are compact, and both of their models are locally
compact. -/
theorem continuous_precomp_weakWhitney [CompactSpace M] [CompactSpace N]
    [LocallyCompactSpace E] [LocallyCompactSpace F] [FiniteDimensional 𝕜 EP]
    (f : SmoothEmbedding I J n M N) (hn : 1 ≤ n) :
    Continuous fun g : SmoothEmbedding J IP n N P ↦ g.comp f hn := by
  apply continuous_weakWhitney_iff.mpr
  have hc : Continuous (fun g : SmoothEmbedding J IP n N P ↦
      g.toContMDiffMap.comp f.toContMDiffMap) :=
    ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
      (continuous_toContMDiffMap.prodMk continuous_const)
  refine hc.congr fun g ↦ ?_
  exact (toContMDiffMap_comp g f hn).symm

end TauCeti.SmoothEmbedding
