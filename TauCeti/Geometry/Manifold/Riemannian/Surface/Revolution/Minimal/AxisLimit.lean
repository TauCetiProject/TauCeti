/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Surface.Revolution.Minimal.Profile

/-!
# Rotational minimal profiles approaching the axis

A regular minimal revolution profile of positive radius that approaches the axis is
horizontal. Indeed, the catenoid branch of the planar-or-catenoid alternative has a
strictly positive lower bound on the radius. A continuous zero-radius endpoint fixes
the height of the profile and gives an axis point in the closure of its ambient image.
-/

public section

open Set
open scoped ContDiff

namespace TauCeti.SurfaceOfRevolution

/-- A preconnected regular minimal profile with arbitrarily small positive radius has
constant height. No regularity at an axis point is needed. -/
theorem profile_height_eq_const_of_zero_mem_closure_radius_image {f g : ℝ → ℝ} {s : Set ℝ}
    (hc : IsPreconnected s) (hf : ∀ v ∈ s, ContDiffAt ℝ 2 f v) (hg : ∀ v ∈ s, ContDiffAt ℝ 2 g v)
    (hr : ∀ v ∈ s, 0 < f v) (hreg : ∀ v ∈ s, 0 < profileSpeedSq f g v)
    (hmin : ∀ v ∈ s, IsMinimalProfileAt f g v) (haxis : 0 ∈ closure (f '' s)) :
    ∃ b : ℝ, ∀ v ∈ s, g v = b := by
  rcases profile_plane_or_catenoid hc hf hg hr hreg hmin with h | ⟨a, ha, b, h⟩
  · exact h
  · have hlower : f '' s ⊆ Ici a := by
      rintro _ ⟨v, hv, rfl⟩
      rw [mem_Ici, h v hv]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.one_le_cosh _) ha.le
    exact (ha.not_ge ((closure_minimal hlower isClosed_Ici) haxis)).elim

/-- If a regular minimal profile extends continuously to a point of radius zero, the
profile has the height of that point and the resulting axis point is in the closure
of the ambient image. -/
theorem profile_height_eq_endpoint_and_axis_mem_closure_image {f g : ℝ → ℝ} {s : Set ℝ} {v₀ : ℝ}
    (hc : IsPreconnected s) (hf : ∀ v ∈ s, ContDiffAt ℝ 2 f v) (hg : ∀ v ∈ s, ContDiffAt ℝ 2 g v)
    (hr : ∀ v ∈ s, 0 < f v) (hreg : ∀ v ∈ s, 0 < profileSpeedSq f g v)
    (hmin : ∀ v ∈ s, IsMinimalProfileAt f g v) (hv₀ : v₀ ∈ closure s)
    (hf₀ : ContinuousWithinAt f s v₀) (hg₀ : ContinuousWithinAt g s v₀) (hfz : f v₀ = 0) :
    (∀ v ∈ s, g v = g v₀) ∧
      g v₀ • EuclideanSpace.basisFun (Fin 3) ℝ 2 ∈
        closure (parametrization f g '' ((univ : Set ℝ) ×ˢ s)) := by
  have haxis : 0 ∈ closure (f '' s) := hfz ▸ hf₀.mem_closure_image hv₀
  obtain ⟨b, hb⟩ := profile_height_eq_const_of_zero_mem_closure_radius_image
    hc hf hg hr hreg hmin haxis
  have hsub : g '' s ⊆ {b} := by
    rintro _ ⟨v, hv, rfl⟩
    exact hb v hv
  have hheight : g v₀ = b :=
    (closure_minimal hsub isClosed_singleton) (hg₀.mem_closure_image hv₀)
  refine ⟨fun v hv ↦ (hb v hv).trans hheight.symm, ?_⟩
  have hcont : ContinuousWithinAt (fun v ↦ parametrization f g (0, v)) s v₀ := by
    simpa only [parametrization_zero_angle] using
      (hf₀.fun_smul (g := fun _ ↦ EuclideanSpace.basisFun (Fin 3) ℝ 0)
        continuousWithinAt_const).fun_add
        (hg₀.fun_smul (g := fun _ ↦ EuclideanSpace.basisFun (Fin 3) ℝ 2) continuousWithinAt_const)
  have hsubset : (fun v ↦ parametrization f g (0, v)) '' s ⊆
      parametrization f g '' ((univ : Set ℝ) ×ˢ s) := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨(0, v), ⟨mem_univ _, hv⟩, rfl⟩
  simpa only [parametrization_zero_angle, hfz, zero_smul, zero_add] using
    closure_mono hsubset (hcont.mem_closure_image hv₀)

end TauCeti.SurfaceOfRevolution
