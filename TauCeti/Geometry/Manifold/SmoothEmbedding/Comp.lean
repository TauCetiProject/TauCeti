/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Composition of smooth embeddings

Over an `RCLike` scalar field, composition of `C^n` smooth embeddings with `1 ≤ n` is defined
when the source and final target are boundaryless and the final target model is
finite-dimensional. These are the hypotheses of `Manifold.IsSmoothEmbedding.comp`; no boundary
hypothesis is needed on the middle manifold.

Composition is continuous for the weak Whitney topology, jointly in both embeddings
(`TauCeti.SmoothEmbedding.continuous_comp_weakWhitney`, in
`TauCeti.Geometry.Manifold.SmoothEmbedding.Topology`).

## Main declarations

* `TauCeti.SmoothEmbedding.comp`: composition of bundled smooth embeddings.
* `TauCeti.SmoothEmbedding.id_comp`, `TauCeti.SmoothEmbedding.comp_id`,
  `TauCeti.SmoothEmbedding.comp_assoc`: the laws of composition.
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
theorem coe_comp [FiniteDimensional 𝕜 EP] (g : SmoothEmbedding J IP n N P)
    (f : SmoothEmbedding I J n M N) (hn : 1 ≤ n) : ⇑(g.comp f hn) = g ∘ f := by
  rw [comp, coe_ofIsSmoothEmbedding]

/-- The value of a composite of smooth embeddings at a point. -/
theorem comp_apply [FiniteDimensional 𝕜 EP] (g : SmoothEmbedding J IP n N P)
    (f : SmoothEmbedding I J n M N) (hn : 1 ≤ n) (x : M) :
    (g.comp f hn) x = g (f x) := by
  rw [coe_comp, Function.comp_apply]

/-- The bundled smooth map underlying a composite is the composite of the bundled smooth maps. -/
@[simp]
theorem toContMDiffMap_comp [FiniteDimensional 𝕜 EP] (g : SmoothEmbedding J IP n N P)
    (f : SmoothEmbedding I J n M N) (hn : 1 ≤ n) :
    (g.comp f hn).toContMDiffMap = g.toContMDiffMap.comp f.toContMDiffMap := by
  apply ContMDiffMap.ext
  intro x
  simp only [coe_toContMDiffMap, comp_apply, ContMDiffMap.comp_apply]

/-- The identity embedding followed by a smooth embedding is that embedding. -/
@[simp]
theorem comp_id [FiniteDimensional 𝕜 EP] (f : SmoothEmbedding I IP n M P) (hn : 1 ≤ n) :
    f.comp (SmoothEmbedding.id (I := I) (n := n) (M := M)) hn = f :=
  SmoothEmbedding.ext fun x ↦ by rw [comp_apply, id_apply]

/-- A smooth embedding followed by the identity embedding is that embedding. -/
@[simp]
theorem id_comp [FiniteDimensional 𝕜 EP] (f : SmoothEmbedding I IP n M P) (hn : 1 ≤ n) :
    (SmoothEmbedding.id (I := IP) (n := n) (M := P)).comp f hn = f :=
  SmoothEmbedding.ext fun x ↦ by rw [comp_apply, id_apply]

/-- Composition of smooth embeddings is associative. -/
theorem comp_assoc {EQ : Type*} [NormedAddCommGroup EQ] [NormedSpace 𝕜 EQ]
    {HQ : Type*} [TopologicalSpace HQ] {IQ : ModelWithCorners 𝕜 EQ HQ} [IQ.Boundaryless]
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ n Q] [J.Boundaryless]
    [FiniteDimensional 𝕜 EP] [FiniteDimensional 𝕜 EQ] (h : SmoothEmbedding IP IQ n P Q)
    (g : SmoothEmbedding J IP n N P) (f : SmoothEmbedding I J n M N) (hn : 1 ≤ n) :
    (h.comp g hn).comp f hn = h.comp (g.comp f hn) hn :=
  SmoothEmbedding.ext fun x ↦ by simp only [comp_apply]

end TauCeti.SmoothEmbedding
