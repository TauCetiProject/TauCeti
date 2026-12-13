/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Affine substitution for self-concordant functions

`TauCeti.SelfConcordantOn.comp_continuousAffineMap` shows that if `f` is self-concordant on
`U`, then `f ∘ g` is self-concordant on `g ⁻¹' U` for any continuous affine map `g`.
`TauCeti.SelfConcordantOn.comp_affine` gives the form `y ↦ A y + b`. This lets one restrict
self-concordant functions to affine subspaces or lines.

This is the affine substitution rule of Boyd–Vandenberghe, *Convex Optimization*, §9.6.2,
p. 499, and Nemirovski, *Interior Point Polynomial Time Methods in Convex Programming*,
Proposition 2.1.1 (i), p. 18. The preimage may be empty here.
-/

public section

namespace TauCeti

open Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Precomposition by a continuous affine map preserves self-concordance on the preimage. -/
theorem SelfConcordantOn.comp_continuousAffineMap {f : E → ℝ} {U : Set E}
    (hf : SelfConcordantOn f U) (g : F →ᴬ[ℝ] E) :
    SelfConcordantOn (f ∘ g) (g ⁻¹' U) := by
  have hopen : IsOpen (g ⁻¹' U) := hf.isOpen.preimage g.continuous
  have hsmooth : ContDiffOn ℝ 3 (f ∘ g) (g ⁻¹' U) :=
    hf.contDiffOn.comp g.contDiff.contDiffOn (mapsTo_preimage g U)
  have hconvex : ConvexOn ℝ (g ⁻¹' U) (f ∘ g) :=
    hf.convexOn.comp_affineMap g.toAffineMap
  refine ⟨hopen, hsmooth, hconvex, ?_⟩
  intro y hy v
  have hy' : g y ∈ U := hy
  have hfy : ContDiffAt ℝ 3 f (g y) := hf.contDiffOn.contDiffAt (hf.isOpen.mem_nhds hy')
  have hderiv (k : ℕ) (hk : k ≤ 3) :
      iteratedFDeriv ℝ k (f ∘ g) y (fun _ ↦ v) =
        iteratedFDeriv ℝ k f (g y) (fun _ ↦ g.contLinear v) := by
    have h := g.iteratedFDeriv_comp_right hfy (k := k) (by exact_mod_cast hk)
    simpa only [Function.comp_def, ContinuousMultilinearMap.compContinuousLinearMap_apply] using
      congrArg (fun m ↦ m (fun _ ↦ v)) h
  rw [hderiv 3 le_rfl, hderiv 2 (by decide)]
  exact hf.abs_third_le (g y) hy (g.contLinear v)

/-- Substitution by `y ↦ A y + b` preserves self-concordance on the preimage. -/
theorem SelfConcordantOn.comp_affine {f : E → ℝ} {U : Set E}
    (hf : SelfConcordantOn f U) (A : F →L[ℝ] E) (b : E) :
    SelfConcordantOn (fun y ↦ f (A y + b)) {y | A y + b ∈ U} := by
  let g := A.toContinuousAffineMap + ContinuousAffineMap.const ℝ F b
  have hg_apply (z : F) : g z = A z + b := by
    simp only [g, ContinuousAffineMap.add_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
      ContinuousAffineMap.coe_const, Function.const_apply]
  have hcomp : f ∘ g = (fun y ↦ f (A y + b)) :=
    congrArg (fun k : F → E ↦ f ∘ k) (funext hg_apply)
  have hpreimage : g ⁻¹' U = {y | A y + b ∈ U} :=
    congrArg (fun k : F → E ↦ k ⁻¹' U) (funext hg_apply)
  simpa only [hcomp, hpreimage] using hf.comp_continuousAffineMap g
end TauCeti
