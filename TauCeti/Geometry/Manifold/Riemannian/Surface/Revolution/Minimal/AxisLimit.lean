/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Surface.Revolution.Minimal.Profile
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Rotational minimal profiles approaching the axis

A regular minimal revolution profile of positive radius that approaches the axis is
horizontal. Indeed, the catenoid branch of the planar-or-catenoid alternative has a
strictly positive lower bound on the radius. The ambient image of the horizontal branch
is specified by its height and the set of radii attained by the profile.
-/

public section

open Set
open scoped ContDiff

namespace TauCeti.SurfaceOfRevolution

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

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

private theorem parametrization_coordinates (f g : ℝ → ℝ) (u v : ℝ) :
    (parametrization f g (u, v)) 0 = f v * Real.cos u ∧
      (parametrization f g (u, v)) 1 = f v * Real.sin u ∧
      (parametrization f g (u, v)) 2 = g v := by
  simp [parametrization_def, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.basisFun_apply]

/-- For a constant-height profile with nonnegative radius, the revolution image consists
of exactly the points at that height whose horizontal radius is attained by the profile. -/
theorem image_parametrization_eq_horizontal_of_height_eq_const {f g : ℝ → ℝ} {s : Set ℝ} {b : ℝ}
    (hr : ∀ v ∈ s, 0 ≤ f v) (hg : ∀ v ∈ s, g v = b) :
    parametrization f g '' ((univ : Set ℝ) ×ˢ s) =
      {p : ℝ³ | p 2 = b ∧ √(p 0 ^ 2 + p 1 ^ 2) ∈ f '' s} := by
  ext p
  constructor
  · rintro ⟨⟨u, v⟩, ⟨_, hv⟩, rfl⟩
    obtain ⟨hx, hy, hz⟩ := parametrization_coordinates f g u v
    refine ⟨hz.trans (hg v hv), v, hv, ?_⟩
    rw [hx, hy, mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one,
      Real.sqrt_sq (hr v hv)]
  · rintro ⟨hp, v, hv, hradius⟩
    let z : ℂ := ⟨p 0, p 1⟩
    have hnorm : ‖z‖ = f v := by
      rw [hradius]
      simp [z, Complex.norm_def, Complex.normSq_apply, pow_two]
    have hc : f v * Real.cos z.arg = p 0 :=
      hnorm ▸ Complex.norm_mul_cos_arg z
    have hs : f v * Real.sin z.arg = p 1 :=
      hnorm ▸ Complex.norm_mul_sin_arg z
    obtain ⟨hx, hy, hz⟩ := parametrization_coordinates f g z.arg v
    refine ⟨(z.arg, v), ⟨mem_univ _, hv⟩, ?_⟩
    ext i
    fin_cases i
    · exact hx.trans hc
    · exact hy.trans hs
    · exact hz.trans ((hg v hv).trans hp.symm)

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
    simpa only [parametrization_def, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, zero_smul,
      add_zero] using
      (hf₀.fun_smul (g := fun _ ↦ EuclideanSpace.basisFun (Fin 3) ℝ 0)
        continuousWithinAt_const).fun_add
        (hg₀.fun_smul (g := fun _ ↦ EuclideanSpace.basisFun (Fin 3) ℝ 2) continuousWithinAt_const)
  have hsubset : (fun v ↦ parametrization f g (0, v)) '' s ⊆
      parametrization f g '' ((univ : Set ℝ) ×ˢ s) := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨(0, v), ⟨mem_univ _, hv⟩, rfl⟩
  simpa [parametrization_def, hfz] using
    closure_mono hsubset (hcont.mem_closure_image hv₀)

end TauCeti.SurfaceOfRevolution
