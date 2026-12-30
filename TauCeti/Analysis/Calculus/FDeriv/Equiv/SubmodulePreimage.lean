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
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import TauCeti.Analysis.Calculus.FDeriv.Submodule

/-!
# Preimages of a subspace under a local homeomorphism

Let `φ` be an open partial homeomorphism from `X` to `Y` and `ℋ` a subspace of `Y`. The preimage
`φ⁻¹(ℋ)` is straightened by `φ`, and the restriction `ψ` of `φ⁻¹` to the part of `ℋ` in the target
of `φ` parametrizes it. The topological properties of `ψ` are in
`TauCeti.Topology.OpenPartialHomeomorph.SubsetPreimage`; this file is about its derivative.

* The derivative of `ψ` is that of `φ⁻¹` on `ℋ`
  (`OpenPartialHomeomorph.hasFDerivAt_symm_comp_subtypeL`).
* If `ℋ` is closed, and `φ` and `φ⁻¹` are differentiable at the points in question, the velocity of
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

/-- If `φ` has an invertible derivative `f'` at `φ⁻¹(y)` for a point `y` of the subspace `ℋ`, then
the restriction of `φ⁻¹` to `ℋ` has the derivative `f'⁻¹` restricted to `ℋ` at `y`. -/
theorem hasFDerivAt_symm_comp_subtypeL {y : ℋ} (hy : (y : Y) ∈ φ.target) {f' : X ≃L[𝕜] Y}
    (hφ : HasFDerivAt φ (f' : X →L[𝕜] Y) (φ.symm y)) :
    HasFDerivAt (φ.symm ∘ ℋ.subtypeL) ((f'.symm : Y →L[𝕜] X) ∘L ℋ.subtypeL) y :=
  (φ.hasFDerivAt_symm hy hφ).comp y ℋ.subtypeL.hasFDerivAt

/-- Let `ψ` be the restriction of `φ⁻¹` to a closed subspace `ℋ`, and `y` a point of `ℋ` in the
target of `φ`. If `φ` is differentiable at `φ⁻¹(y)` and `φ⁻¹` is differentiable at `y`, then the
velocity at `t = 0` of a curve in `φ⁻¹(ℋ)` that is differentiable at `0` and starts at `ψ(y)` is in
the image of the derivative of `ψ` at `y`. -/
theorem exists_fderiv_symm_comp_subtypeL_apply_eq (hℋ : IsClosed (ℋ : Set Y))
    {y : ℋ} (hy : (y : Y) ∈ φ.target) (hφ : DifferentiableAt 𝕜 φ (φ.symm y))
    (hd : DifferentiableAt 𝕜 φ.symm (y : Y)) {c : 𝕜 → X} {v : X} (hc : HasDerivAt c v 0)
    (hc0 : c 0 = φ.symm y) (hcℋ : ∀ t, φ (c t) ∈ ℋ) :
    ∃ w : ℋ, fderiv 𝕜 (φ.symm ∘ ℋ.subtypeL) y w = v := by
  have hcφ : DifferentiableAt 𝕜 (φ ∘ c) 0 := (hc0 ▸ hφ).comp 0 hc.differentiableAt
  -- The curve `φ ∘ c` takes values in the closed subspace `ℋ`, so it is differentiable there.
  have hd' : HasDerivAt (fun t ↦ (⟨φ (c t), hcℋ t⟩ : ℋ))
      (deriv (fun t ↦ (⟨φ (c t), hcℋ t⟩ : ℋ)) 0) 0 :=
    (hℋ.differentiableAt_submodule_iff.2 hcφ).hasDerivAt
  have hy0 : (⟨φ (c 0), hcℋ 0⟩ : ℋ) = y := Subtype.ext (by simp [hc0, φ.right_inv hy])
  have hψ : HasFDerivAt (φ.symm ∘ ℋ.subtypeL) (fderiv 𝕜 (φ.symm ∘ ℋ.subtypeL) y)
      (⟨φ (c 0), hcℋ 0⟩ : ℋ) := by
    rw [hy0]
    exact (hd.comp y ℋ.subtypeL.differentiableAt).hasFDerivAt
  refine ⟨_, (hψ.comp_hasDerivAt 0 hd').unique (hc.congr_of_eventuallyEq ?_)⟩
  have hsrc : c 0 ∈ φ.source := hc0 ▸ φ.map_target hy
  filter_upwards [hc.continuousAt.eventually_mem (φ.open_source.mem_nhds hsrc)] with t ht
  exact φ.left_inv ht

end OpenPartialHomeomorph
