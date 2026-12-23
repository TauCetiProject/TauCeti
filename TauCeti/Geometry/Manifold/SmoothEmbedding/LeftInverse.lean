/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import TauCeti.Geometry.Manifold.Immersion.Differential
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Smooth embeddings with a left inverse

A `C^n` map between boundaryless manifolds with finite-dimensional target model, with `1 ≤ n`,
which has a global `C¹` left inverse is a `C^n` embedding
(`ContMDiff.isSmoothEmbedding_of_leftInverse`): it is an immersion by
`ContMDiff.isImmersion_of_leftInverse`, and a continuous left inverse makes it a topological
embedding. For example, a smooth section of a smooth fibre bundle is a smooth embedding; in
particular the zero section of a `C^n` vector bundle with finite-dimensional base model and fibre is
a `C^n` embedding (`Bundle.isSmoothEmbedding_zeroSection`), bundled as
`Bundle.zeroSectionSmoothEmbedding`.

The inclusion of a fibre of such a bundle is a `C^n` embedding too
(`Bundle.isSmoothEmbedding_totalSpaceMk`). It need not have a global left inverse, but its
derivative is injective.

The inclusion of a point, read as a constant map from a trivial model space, is a
smooth embedding (`TauCeti.isSmoothEmbedding_const_of_subsingleton`). This exhibits a point as a
zero-dimensional embedded submanifold.
-/

public section

open Function
open scoped Manifold ContDiff

variable {𝕜 : Type*} [RCLike 𝕜]
  {E E' H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} [I.Boundaryless] [J.Boundaryless] [IsManifold I n M] [IsManifold J n N]
  {f : M → N}

/-- A `C^n` map between boundaryless manifolds, with `1 ≤ n`, which has a `C¹` left inverse is a
`C^n` embedding. For example, a smooth section of a smooth fibre bundle is a smooth embedding. -/
theorem ContMDiff.isSmoothEmbedding_of_leftInverse [FiniteDimensional 𝕜 E'] {g : N → M}
    (hf : ContMDiff I J n f)
    (hn : 1 ≤ n) (hg : ContMDiff J I 1 g) (hgf : LeftInverse g f) :
    Manifold.IsSmoothEmbedding I J n f :=
  ⟨hf.isImmersion_of_leftInverse hn (fun _ ↦ (hg _).mdifferentiableAt one_ne_zero) hgf,
    hgf.isEmbedding hg.continuous hf.continuous⟩

/-- The zero section of a `C^n` vector bundle, over a boundaryless manifold with finite-dimensional
model and with finite-dimensional model fibre, is a `C^n` embedding for `1 ≤ n`: the bundle
projection is a smooth left inverse. -/
theorem Bundle.isSmoothEmbedding_zeroSection [FiniteDimensional 𝕜 E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] (V : M → Type*)
    [TopologicalSpace (Bundle.TotalSpace F V)] [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
    [ContMDiffVectorBundle n F V I] (hn : 1 ≤ n) :
    Manifold.IsSmoothEmbedding I (I.prod 𝓘(𝕜, F)) n (Bundle.zeroSection F V) :=
  (contMDiff_zeroSection 𝕜 V).isSmoothEmbedding_of_leftInverse hn (contMDiff_proj V)
    fun _ ↦ rfl

/-- The zero section of a `C^n` vector bundle, as a bundled smooth embedding
(`Bundle.isSmoothEmbedding_zeroSection`). -/
def Bundle.zeroSectionSmoothEmbedding [FiniteDimensional 𝕜 E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] (V : M → Type*)
    [TopologicalSpace (Bundle.TotalSpace F V)] [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
    [ContMDiffVectorBundle n F V I] (hn : 1 ≤ n) :
    TauCeti.SmoothEmbedding I (I.prod 𝓘(𝕜, F)) n M (Bundle.TotalSpace F V) :=
  .ofIsSmoothEmbedding _ (Bundle.isSmoothEmbedding_zeroSection V hn)

@[simp]
theorem Bundle.coe_zeroSectionSmoothEmbedding [FiniteDimensional 𝕜 E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] (V : M → Type*)
    [TopologicalSpace (Bundle.TotalSpace F V)] [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
    [ContMDiffVectorBundle n F V I] (hn : 1 ≤ n) :
    ⇑(Bundle.zeroSectionSmoothEmbedding (I := I) V hn) = Bundle.zeroSection F V := by
  rw [Bundle.zeroSectionSmoothEmbedding, TauCeti.SmoothEmbedding.coe_ofIsSmoothEmbedding]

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

/-- The inclusion of a point `y`, read as a constant map from a trivial model space, is a `C^n`
embedding for `1 ≤ n`: the constant map back to the unique point of the source is a smooth left
inverse. -/
theorem TauCeti.isSmoothEmbedding_const_of_subsingleton [FiniteDimensional 𝕜 E'] [Subsingleton E]
    (hn : 1 ≤ n) (y : N) : Manifold.IsSmoothEmbedding 𝓘(𝕜, E) J n (fun _ : E ↦ y) :=
  contMDiff_const.isSmoothEmbedding_of_leftInverse hn (contMDiff_const (c := (0 : E)))
    fun _ ↦ Subsingleton.elim _ _
