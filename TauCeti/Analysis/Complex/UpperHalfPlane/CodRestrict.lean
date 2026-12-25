/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold

/-!
# Holomorphic maps into closed submodules

Codomain restriction to a closed complex submodule preserves and reflects holomorphy
on the upper half-plane.
-/

public section

namespace Submodule

open Filter UpperHalfPlane
open scoped Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A map into a closed complex submodule is holomorphic iff its ambient map is holomorphic. -/
theorem mdifferentiable_upperHalfPlane_codRestrict_iff (p : Submodule ℂ E)
    (hp : IsClosed (p : Set E))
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
    have hf : DifferentiableAt ℂ f τ :=
      TauCeti.UpperHalfPlane.mdifferentiableAt_iff_differentiableAt_comp_ofComplex.mp (h τ)
    have hs := hf.hasDerivAt.tendsto_slope
    have hm : deriv f τ ∈ p := hp.mem_of_tendsto hs <| Eventually.of_forall fun z ↦ by
      rw [slope_def_module]
      exact p.smul_mem _ (p.sub_mem (hF (ofComplex z)) (hF (ofComplex τ)))
    have hsub : HasDerivAt (Set.codRestrict F p hF ∘ ofComplex) (⟨deriv f τ, hm⟩ : p) τ := by
      rw [hasDerivAt_iff_tendsto_slope, tendsto_subtype_rng]
      have hslope : (fun z ↦ (↑(slope (Set.codRestrict F p hF ∘ ofComplex) τ z) : E)) =
          slope f τ := by
        have hcoe : p.subtype ∘ (Set.codRestrict F p hF ∘ ofComplex) = f :=
          funext fun z ↦ Set.val_codRestrict_apply F p hF (ofComplex z)
        rw [← hcoe]
        exact funext fun z ↦
          (p.subtype.slope_comp (Set.codRestrict F p hF ∘ ofComplex) (τ : ℂ) z).symm
      rw [hslope]
      exact hs
    exact TauCeti.UpperHalfPlane.mdifferentiableAt_iff_differentiableAt_comp_ofComplex.mpr
      hsub.differentiableAt

end Submodule
