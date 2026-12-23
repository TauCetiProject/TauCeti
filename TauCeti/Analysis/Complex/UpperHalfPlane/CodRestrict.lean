/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Holomorphic maps into closed submodules

Codomain restriction to a closed complex submodule preserves and reflects holomorphy
on the upper half-plane.
-/

public section

namespace UpperHalfPlane

open Filter
open scoped Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A map into a closed complex submodule is holomorphic iff its ambient map is holomorphic. -/
theorem mdifferentiable_codRestrict_iff (p : Submodule ℂ E) (hp : IsClosed (p : Set E))
    {F : ℍ → E} (hF : ∀ τ, F τ ∈ p) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, p) (Set.codRestrict F p hF) ↔ MDifferentiable 𝓘(ℂ) 𝓘(ℂ, E) F := by
  constructor
  · intro h
    have hcoe : p.subtypeL ∘ Set.codRestrict F p hF = F :=
      funext fun τ ↦ Set.val_codRestrict_apply F p hF τ
    rw [← hcoe]
    exact (p.subtypeL.contMDiff (n := 1)).mdifferentiable one_ne_zero |>.comp h
  · intro h τ
    let f : ℂ → E := F ∘ ofComplex
    have hf : DifferentiableAt ℂ f τ := by
      rw [← mdifferentiableAt_iff_differentiableAt]
      exact (ofComplex_apply τ ▸ h τ).comp _ (mdifferentiableAt_ofComplex τ.im_pos)
    have hs := hf.hasDerivAt.tendsto_slope
    have hm : deriv f τ ∈ p := hp.mem_of_tendsto hs <| Eventually.of_forall fun z ↦ by
      rw [slope_def_module]
      exact p.smul_mem _ (p.sub_mem (hF (ofComplex z)) (hF (ofComplex τ)))
    have hsub : HasDerivAt (Set.codRestrict F p hF ∘ ofComplex) (⟨deriv f τ, hm⟩ : p) τ := by
      rw [hasDerivAt_iff_tendsto_slope, tendsto_subtype_rng]
      have hslope : (fun z ↦ (↑(slope (Set.codRestrict F p hF ∘ ofComplex) τ z) : E)) =
          slope f τ := by
        funext z
        simp only [f, slope_def_module, Function.comp_apply]
        let u := Set.codRestrict F p hF (ofComplex z)
        let v := Set.codRestrict F p hF (ofComplex τ)
        change (↑((z - (τ : ℂ))⁻¹ • (u - v)) : E) =
          (z - (τ : ℂ))⁻¹ • (F (ofComplex z) - F (ofComplex τ))
        calc
          _ = (z - (τ : ℂ))⁻¹ • (↑(u - v) : E) := Submodule.coe_smul _ _
          _ = _ := by rw [Submodule.coe_sub]; rfl
      rw [hslope]
      exact hs
    have hcomp : (Set.codRestrict F p hF ∘ ofComplex) ∘ ((↑) : ℍ → ℂ) =
        Set.codRestrict F p hF := by
      funext z
      simp only [Function.comp_apply, ofComplex_apply]
    rw [← hcomp]
    exact hsub.differentiableAt.mdifferentiableAt.comp τ (mdifferentiable_coe τ)

end UpperHalfPlane
