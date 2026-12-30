/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.Basic

/-!
# Local naturality of the exterior derivative within a set

The exterior derivative commutes with pullback when the map sends the source set into the target
set locally at the point. This version of Mathlib's `extDerivWithin_pullback` lets coordinate
changes be used only on their chart overlaps, without conditions on their total extensions.

The source set can have boundary: it need only have unique derivatives and accumulate at the
point from its interior. The latter condition guarantees symmetry of the second derivative.

The flat pullback `(ζ ∘ g) (dg)` of a form `ζ` along a map `g` only depends on the germ of `g`
(`TauCeti.compContinuousLinearMap_fderiv_congr`), satisfies the chain rule
(`TauCeti.compContinuousLinearMap_fderiv_comp`) and vanishes over the zeros of `ζ`
(`TauCeti.compContinuousLinearMap_apply_eq_zero`).

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 14.
-/

public section

open Set Filter
open scoped Topology

namespace TauCeti

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {k : ℕ} {r : WithTop ℕ∞} {ω : F → F [⋀^Fin k]→L[𝕜] G}
  {f : E → F} {s : Set E} {t : Set F} {x : E}

/-- Exterior differentiation within a set commutes with pullback if the map sends that set into
the target set near the base point. No condition is imposed away from that neighbourhood. -/
theorem extDerivWithin_pullback_of_preimage_mem_nhdsWithin
    (hω : DifferentiableWithinAt 𝕜 ω t (f x)) (hf : ContDiffWithinAt 𝕜 r f s x)
    (hr : minSmoothness 𝕜 2 ≤ r) (hs : UniqueDiffOn 𝕜 s)
    (hxc : x ∈ closure (interior s)) (hxs : x ∈ s) (hst : f ⁻¹' t ∈ 𝓝[s] x) :
    extDerivWithin (fun y ↦ (ω (f y)).compContinuousLinearMap (fderivWithin 𝕜 f s y)) s x =
      (extDerivWithin ω t (f x)).compContinuousLinearMap (fderivWithin 𝕜 f s x) := by
  obtain ⟨u, hu, hxu, hut⟩ := mem_nhdsWithin.mp hst
  have hux : u ∈ 𝓝 x := hu.mem_nhds hxu
  have heq : s ∩ u =ᶠ[𝓝 x] s := by
    filter_upwards [hux] with y hy
    simp [hy]
  have hxc' : x ∈ closure (interior (s ∩ u)) := by
    rw [mem_closure_iff_nhds] at hxc ⊢
    intro v hv
    obtain ⟨y, ⟨hyv, hyu⟩, hys⟩ := hxc (v ∩ u) (inter_mem hv hux)
    refine ⟨y, hyv, ?_⟩
    simpa only [interior_inter, hu.interior_eq, mem_inter_iff] using And.intro hys hyu
  have hderiv : (fun y ↦ fderivWithin 𝕜 f (s ∩ u) y) =ᶠ[𝓝[s] x]
      (fun y ↦ fderivWithin 𝕜 f s y) := by
    filter_upwards [nhdsWithin_le_nhds hux] with y hy
    exact fderivWithin_inter (hu.mem_nhds hy)
  have hpull : (fun y ↦ (ω (f y)).compContinuousLinearMap (fderivWithin 𝕜 f (s ∩ u) y))
      =ᶠ[𝓝[s] x] (fun y ↦ (ω (f y)).compContinuousLinearMap (fderivWithin 𝕜 f s y)) := by
    filter_upwards [hderiv] with y hy
    rw [hy]
  have hlocal := extDerivWithin_pullback hω (hf.mono inter_subset_left) hr (hs.inter hu)
    hxc' ⟨hxs, hxu⟩ (fun y hy ↦ hut ⟨hy.2, hy.1⟩)
  rw [extDerivWithin_congr_set heq, fderivWithin_inter hux] at hlocal
  exact hpull.extDerivWithin_eq (by rw [fderivWithin_inter hux]) |>.symm.trans hlocal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- The flat pullback of a form at a point only depends on the germ of the map. -/
theorem compContinuousLinearMap_fderiv_congr (ζ : F → F [⋀^Fin k]→L[𝕜] G) {g g' : V → F}
    {c : V} (h : g =ᶠ[𝓝 c] g') :
    (ζ (g c)).compContinuousLinearMap (fderiv 𝕜 g c) =
      (ζ (g' c)).compContinuousLinearMap (fderiv 𝕜 g' c) := by
  rw [h.fderiv_eq, h.self_of_nhds]

/-- The chain rule for flat pullbacks of forms: `g^* (ψ^* ζ) = (ψ ∘ g)^* ζ` at a point. -/
theorem compContinuousLinearMap_fderiv_comp {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (ζ : W → W [⋀^Fin k]→L[𝕜] G) {ψ : F → W} {g : V → F} {c : V}
    (hψ : DifferentiableAt 𝕜 ψ (g c)) (hg : DifferentiableAt 𝕜 g c) :
    ((ζ (ψ (g c))).compContinuousLinearMap (fderiv 𝕜 ψ (g c))).compContinuousLinearMap
        (fderiv 𝕜 g c) = (ζ ((ψ ∘ g) c)).compContinuousLinearMap (fderiv 𝕜 (ψ ∘ g) c) := by
  ext v
  rw [fderiv_comp c hψ hg]
  simp [Function.comp_def]

/-- The flat pullback of a form vanishes at the points over which the form vanishes. -/
theorem compContinuousLinearMap_apply_eq_zero (ζ : F → F [⋀^Fin k]→L[𝕜] G) {y : F}
    (h : ζ y = 0) (L : V →L[𝕜] F) (b : Fin k → V) : (ζ y).compContinuousLinearMap L b = 0 := by
  simp [h]

end TauCeti
