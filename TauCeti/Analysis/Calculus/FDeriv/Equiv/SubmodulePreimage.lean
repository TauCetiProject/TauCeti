/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import TauCeti.Analysis.Calculus.FDeriv.Submodule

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
velocity at `t = 0` of a curve that is differentiable at `0`, starts at `ψ(y)` and is in `φ⁻¹(ℋ)`
for small `t` is in the image of the derivative of `ψ` at `y`. -/
theorem exists_fderiv_symm_comp_subtypeL_apply_eq (hℋ : IsClosed (ℋ : Set Y))
    {y : ℋ} (hy : (y : Y) ∈ φ.target) (hφ : DifferentiableAt 𝕜 φ (φ.symm y))
    (hd : DifferentiableAt 𝕜 φ.symm (y : Y)) {c : 𝕜 → X} {v : X} (hc : HasDerivAt c v 0)
    (hc0 : c 0 = φ.symm y) (hcℋ : ∀ᶠ t in 𝓝 0, φ (c t) ∈ ℋ) :
    ∃ w : ℋ, fderiv 𝕜 (φ.symm ∘ ℋ.subtypeL) y w = v := by
  have hy0 : φ (c 0) = y := by rw [hc0, φ.right_inv hy]
  have hcφ : HasDerivAt (φ ∘ c) (fderiv 𝕜 φ (φ.symm y) v) 0 :=
    (hc0 ▸ hφ.hasFDerivAt : HasFDerivAt φ _ (c 0)).comp_hasDerivAt 0 hc
  -- The curve `φ ∘ c` takes values in the closed subspace `ℋ`, hence so does its velocity.
  have hmem : fderiv 𝕜 φ (φ.symm y) v ∈ ℋ := by
    simpa using hcφ.hasFDerivAt.apply_mem_of_eventually_sub_mem hℋ
      (hcℋ.mono fun t ht ↦ ℋ.sub_mem ht (show φ (c 0) ∈ ℋ from hy0 ▸ y.property)) 1
  refine ⟨⟨_, hmem⟩, ?_⟩
  have hψ : HasFDerivAt (φ.symm ∘ ℋ.subtypeL) (fderiv 𝕜 φ.symm y ∘L ℋ.subtypeL) y :=
    HasFDerivAt.comp y hd.hasFDerivAt ℋ.subtypeL.hasFDerivAt
  rw [hψ.fderiv]
  have hd' : HasFDerivAt φ.symm (fderiv 𝕜 φ.symm y) (φ (c 0)) := hy0 ▸ hd.hasFDerivAt
  refine (hd'.comp_hasDerivAt 0 hcφ).unique (hc.congr_of_eventuallyEq ?_)
  have hsrc : c 0 ∈ φ.source := hc0 ▸ φ.map_target hy
  filter_upwards [hc.continuousAt.eventually_mem (φ.open_source.mem_nhds hsrc)] with t ht
  exact φ.left_inv ht

end OpenPartialHomeomorph
