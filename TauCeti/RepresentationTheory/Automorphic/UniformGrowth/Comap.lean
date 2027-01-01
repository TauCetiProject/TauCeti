/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.Comap
public import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.Basic

/-!
# Pulling back functions of uniform moderate growth

Let `φ : P → G` be a smooth homomorphism of real Lie groups and `ψ : D' → D` a continuous
homomorphism, for instance those given on adelic points by a homomorphism of algebraic groups. If
the height on `G × D`, evaluated at `(φ x, ψ t)`, is bounded by a polynomial in the height on
`P × D'`, then the pullback along `φ × ψ` of a function of uniform moderate growth has uniform
moderate growth. The reason is that the derivatives of the pullback are pullbacks of derivatives:
`R(u) (f ∘ (φ × ψ)) = (R(dφ u) f) ∘ (φ × ψ)` for `u` in the enveloping algebra of the Lie algebra of
`P` (`TauCeti.adelicSmoothFunctions.comap_representation`).

## Main results

* `TauCeti.adelicSmoothFunctions.comap_mem_uniformGrowth`: the estimate for one exponent.
* `TauCeti.adelicSmoothFunctions.comap_mem_uniformModerateGrowth`: pullback preserves uniform
  moderate growth.
-/

public section

noncomputable section

open Asymptotics Filter Manifold
open scoped ContDiff Manifold TensorProduct

namespace TauCeti.adelicSmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {M' : Type*} [TopologicalSpace M'] {I' : ModelWithCorners ℝ E' M'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace M' P] [Group P] [LieGroup I' ∞ P]
  {D' : Type*} [Group D'] [TopologicalSpace D']
  {φ : ContMDiffMonoidMorphism I' I ∞ P G} {ψ : D' →ₜ* D}
  {H : G × D → ℝ} {H' : P × D' → ℝ} {f : adelicSmoothFunctions I G D}

/-- If `H ^ N`, pulled back along `φ × ψ`, is `O(H' ^ N')`, then pulling back takes functions whose
derivatives are all `O(H ^ N)` to functions whose derivatives are all `O(H' ^ N')`. -/
theorem comap_mem_uniformGrowth {N N' : ℝ}
    (h : (fun x ↦ H (φ x.1, ψ x.2) ^ N) =O[⊤] fun x ↦ H' x ^ N') (hf : f ∈ uniformGrowth I H N) :
    comap φ ψ f ∈ uniformGrowth I' H' N' :=
  mem_uniformGrowth.2 fun u ↦ by
    rw [← comap_representation]
    refine .trans ?_ h
    simpa [Function.comp_def] using
      (mem_uniformGrowth.1 hf _).comp_tendsto (tendsto_top (l := ⊤) (f := Prod.map φ ψ))

/-- **Pullback preserves uniform moderate growth**, if the height on `G × D` pulls back to a
function of moderate growth in the height on `P × D'`. The pullback is left invariant under every
subgroup which `φ × ψ` maps to `Γ`. -/
theorem comap_mem_uniformModerateGrowth {Γ : Subgroup (G × D)} {Γ' : Subgroup (P × D')}
    (hH : ∀ x, 1 ≤ H x) (h : HasModerateGrowth H' fun x ↦ H (φ x.1, ψ x.2))
    (hΓ : Γ' ≤ Γ.comap (φ.toMonoidHom.prodMap ψ.toMonoidHom))
    (hf : f ∈ uniformModerateGrowth I H Γ) : comap φ ψ f ∈ uniformModerateGrowth I' H' Γ' := by
  obtain ⟨hfΓ, N, hN⟩ := (mem_uniformModerateGrowth hH).1 hf
  obtain ⟨k, hk⟩ := h.exists_rpow_isBigO_pow (fun _ ↦ hH _) N
  exact mem_uniformModerateGrowth_iff_mem_iSup.2
    ⟨leftInvariant_antitone hΓ (comap_mem_leftInvariant φ ψ hfΓ),
      Submodule.mem_iSup_of_mem (k : ℝ) (comap_mem_uniformGrowth (by simpa using hk) hN)⟩

end TauCeti.adelicSmoothFunctions
