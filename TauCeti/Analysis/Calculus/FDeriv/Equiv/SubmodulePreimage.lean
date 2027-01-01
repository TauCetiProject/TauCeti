/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Preimages of a subspace under a local homeomorphism

Let `φ` be an open partial homeomorphism from `X` to `Y` and `ℋ` a subspace of `Y`. The preimage
`φ⁻¹(ℋ)` is straightened by `φ`, and the restriction `ψ` of `φ⁻¹` to the part of `ℋ` in the target
of `φ` parametrizes it. The topological properties of `ψ` are in
`TauCeti.Topology.OpenPartialHomeomorph.SubsetPreimage`; this file is about its derivative.

If `ℋ` is closed, and `φ` and `φ⁻¹` are differentiable at the points in question, the velocity of
a differentiable curve in `φ⁻¹(ℋ)` is in the image of the derivative of `ψ`
(`OpenPartialHomeomorph.exists_fderiv_symm_comp_subtypeL_apply_eq`).

These are the charts by which the finite-dimensional models of the solutions of an elliptic equation
are submanifolds of a function space.
-/

public section

open Filter Topology

namespace OpenPartialHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X Y : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (ℋ : Submodule 𝕜 Y)
  (φ : OpenPartialHomeomorph X Y)

/-- Let `ψ` be the restriction of `φ⁻¹` to a closed subspace `ℋ`, and `y` a point of `ℋ` in the
target of `φ`. If `φ` is differentiable at `φ⁻¹(y)` and `φ⁻¹` is differentiable at `y`, then the
velocity at `t = 0` of a curve that is in `φ⁻¹(ℋ)` for small `t`, differentiable at `0` and starts
at `ψ(y)` is in the image of the derivative of `ψ` at `y`. -/
theorem exists_fderiv_symm_comp_subtypeL_apply_eq (hℋ : IsClosed (ℋ : Set Y))
    {y : ℋ} (hy : (y : Y) ∈ φ.target) (hφ : DifferentiableAt 𝕜 φ (φ.symm y))
    (hd : DifferentiableAt 𝕜 φ.symm (y : Y)) {c : 𝕜 → X} {v : X} (hc : HasDerivAt c v 0)
    (hc0 : c 0 = φ.symm y) (hcℋ : ∀ᶠ t in 𝓝 0, φ (c t) ∈ ℋ) :
    ∃ w : ℋ, fderiv 𝕜 (φ.symm ∘ ℋ.subtypeL) y w = v := by
  have hsrc : c 0 ∈ φ.source := hc0 ▸ φ.map_target hy
  have hy0 : φ (c 0) = y := by rw [hc0, φ.right_inv hy]
  have hφc : HasDerivAt (φ ∘ c) (fderiv 𝕜 φ (c 0) v) 0 :=
    ((hc0 ▸ hφ : DifferentiableAt 𝕜 φ (c 0)).hasFDerivAt).comp_hasDerivAt 0 hc
  -- The difference quotients of `φ ∘ c` are in the closed subspace `ℋ`, so its velocity is too.
  have hw : fderiv 𝕜 φ (c 0) v ∈ ℋ := by
    refine hℋ.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.1 hφc) ?_
    filter_upwards [hcℋ.filter_mono nhdsWithin_le_nhds] with t ht
    exact ℋ.smul_mem _ (ℋ.sub_mem ht hcℋ.self_of_nhds)
  refine ⟨⟨_, hw⟩, ?_⟩
  have hψ : HasDerivAt (φ.symm ∘ φ ∘ c) (fderiv 𝕜 φ.symm y (fderiv 𝕜 φ (c 0) v)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := φ ∘ c) 0 (by simpa [hy0] using hd.hasFDerivAt) hφc
  have h : fderiv 𝕜 (φ.symm ∘ ℋ.subtypeL) y = (fderiv 𝕜 φ.symm y).comp ℋ.subtypeL :=
    (hd.hasFDerivAt.comp y ℋ.subtypeL.hasFDerivAt).fderiv
  rw [h]
  refine hψ.unique (hc.congr_of_eventuallyEq ?_)
  filter_upwards [hc.continuousAt.eventually_mem (φ.open_source.mem_nhds hsrc)] with t ht
  exact φ.left_inv ht

end OpenPartialHomeomorph
