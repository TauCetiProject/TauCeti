/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# The inclusion of a fibre of a vector bundle is a smooth embedding

Let `V` be a `C^n` vector bundle, `1 ≤ n`, with finite-dimensional base and fibre, over a manifold
without boundary. The inclusion of each fibre into the total space is a `C^n` embedding
(`Bundle.isSmoothEmbedding_totalSpaceMk`), because it is a topological embedding with injective
derivative. The corresponding statement for the zero section is
`Bundle.isSmoothEmbedding_zeroSection`.
-/

public section

open scoped ContDiff Manifold

variable {𝕜 : Type*} [RCLike 𝕜] {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} [IsManifold I n M]

/-- The inclusion of a fibre of a `C^n` vector bundle, over a boundaryless manifold with
finite-dimensional model and with finite-dimensional model fibre, is a `C^n` embedding for
`1 ≤ n`. -/
theorem Bundle.isSmoothEmbedding_totalSpaceMk [FiniteDimensional 𝕜 E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] (V : M → Type*)
    [TopologicalSpace (Bundle.TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
    [∀ x, NormedSpace 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
    [ContMDiffVectorBundle n F V I] (hn : 1 ≤ n) (x : M) :
    Manifold.IsSmoothEmbedding 𝓘(𝕜, V x) (I.prod 𝓘(𝕜, F)) n
      (Bundle.TotalSpace.mk x : V x → Bundle.TotalSpace F V) :=
  ⟨(TauCeti.Manifold.contMDiff_totalSpaceMk x).isImmersion_of_injective_mfderiv hn
    (TauCeti.Manifold.injective_mfderiv_totalSpaceMk x),
    FiberBundle.totalSpaceMk_isEmbedding F V x⟩
