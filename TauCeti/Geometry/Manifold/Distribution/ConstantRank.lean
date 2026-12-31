/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.Distribution
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.ConstantRank

/-!
# Kernels of constant-rank bundle maps as distributions

Let `φ` be a `C^n` bundle map from the tangent bundle of a manifold `M`, modelled on a
finite-dimensional space, to a `C^n` vector bundle of finite rank. If the kernels of `φ` all have
dimension `r`, then they form a `C^n` distribution of rank `r` on `M`. The local frames are those of
`TauCeti.hasLocalContMDiffSubbundleFrames_ker`.

## Main results

* `TauCeti.isContMDiffDistribution_ker`: kernels of constant dimension form a distribution.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer GTM 218 (2013),
  Theorem 10.34 (kernels of constant-rank bundle homomorphisms).
-/

public section

open Bundle Module
open scoped ContDiff Manifold

namespace TauCeti

variable {𝕜 E H M F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] {V : M → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  {n : ℕ∞ω} [IsManifold I (n + 1) M] [ContMDiffVectorBundle n F V I]
  {φ : Π x : M, TangentSpace I x →L[𝕜] V x} {r : ℕ}

/-- **Kernels of constant dimension form a distribution.** If the kernels of a `C^n` bundle map `φ`
from the tangent bundle to a vector bundle of finite rank all have dimension `r`, then they form a
`C^n` distribution of rank `r`. -/
theorem isContMDiffDistribution_ker
    (hφ : ContMDiff I (I.prod 𝓘(𝕜, E →L[𝕜] F)) n
      (fun x ↦ TotalSpace.mk' (E →L[𝕜] F) (E := fun x ↦ TangentSpace I x →L[𝕜] V x) x (φ x)))
    (hr : ∀ x, finrank 𝕜 (φ x).ker = r) :
    IsContMDiffDistribution I n r fun x ↦ (φ x).ker := by
  have := TangentBundle.contMDiffVectorBundle (n := n) (I := I) (M := M)
  have hsum (x : M) : finrank 𝕜 (φ x).range + r = finrank 𝕜 E := by
    rw [← hr x, LinearMap.finrank_range_add_finrank_ker, finrank_tangentSpace]
  refine isContMDiffDistribution_iff.mpr fun x ↦ ?_
  have hx := hasLocalContMDiffSubbundleFrames_iff.mp (hasLocalContMDiffSubbundleFrames_ker
    (r := finrank 𝕜 E - r) hφ fun y ↦ by have := hsum y; omega) x
  rw [show finrank 𝕜 E - (finrank 𝕜 E - r) = r by have := hsum x; omega] at hx
  obtain ⟨U, hU, hxU, X, hX, hXn⟩ := hx
  exact ⟨U, hU, hxU, X, hXn, hX.linearIndependent, hX.span_eq⟩

end TauCeti
