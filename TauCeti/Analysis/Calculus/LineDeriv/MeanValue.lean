/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.RCLike.Basic
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Calculus.MeanValue

/-!
# The mean value inequality for directional derivatives

Mathlib's mean value inequality on a convex set,
`Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'`, assumes Fréchet derivatives over `ℝ` or
`ℂ`. Along a segment only the derivative in the direction of the segment matters, so the same
estimate holds for directional (Gâteaux) derivatives: if on a convex set `s` the map `f` has
derivative `f' z` within `s` at `z` in the direction `y - x`, and `‖f' z - φ‖ ≤ C` on `s`, then
`‖f y - f x - φ‖ ≤ C` for `x, y ∈ s` (`Convex.norm_image_sub_le_of_norm_hasLineDerivWithinAt_le'`).
Here `f' z` and `φ` are vectors, the derivatives in the one direction `y - x`, so nothing is assumed
about other directions, and the domain need not carry a norm.

For a map with Fréchet derivatives within `s`, this gives a mean value inequality that needs no
operator norm bound, only a bound on the derivative in the direction of the chord along the segment
joining the two points (`Convex.norm_image_sub_le_of_norm_hasFDerivWithin_apply_le`). This is useful
on lower-dimensional simplices, where derivatives are determined only on tangent directions, and
when estimating a parametrized map in terms of the size of its geometric chord.

As another consequence, a map that has directional derivatives `f' z v` in every direction `v` at
every point `z` near `x`, given by continuous linear maps `f' z` depending continuously on `z` at
`x`, is strictly differentiable at `x` with derivative `f' x`
(`TauCeti.hasStrictFDerivAt_of_hasLineDerivAt_of_continuousAt`). This is the directional form of
Mathlib's `hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt`, and its proof follows Mathlib's.
None of these results needs the spaces to be complete or finite-dimensional. The strict derivative
is what the Dennis–Moré characterization of superlinear convergence uses, whose sources assume only
Gâteaux derivatives.
-/

public section

open Asymptotics Filter Metric Set
open scoped Topology

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F}

/-- **The mean value inequality for directional derivatives**, over `𝕜 = ℝ` or `ℂ`. Let `s` be
convex, let `f` have derivative `f' z` within `s` in the direction `y - x` at every `z ∈ s`, and let
`‖f' z - φ‖ ≤ C` for `z ∈ s`. Then `‖f y - f x - φ‖ ≤ C` if `x, y ∈ s`. -/
theorem Convex.norm_image_sub_le_of_norm_hasLineDerivWithinAt_le' [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] {s : Set E} (hs : Convex ℝ s) {f' : E → F} {x y : E} {φ : F}
    {C : ℝ} (hf : ∀ z ∈ s, HasLineDerivWithinAt 𝕜 f (f' z) s z (y - x))
    (bound : ∀ z ∈ s, ‖f' z - φ‖ ≤ C) (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x - φ‖ ≤ C := by
  -- The parameters `t : 𝕜` with `x + t (y - x) ∈ s` form a convex set containing `0` and `1`.
  have hconv : Convex ℝ ((fun t : 𝕜 ↦ x + t • (y - x)) ⁻¹' s) :=
    (hs.translate_preimage_right x).linear_preimage
      ((LinearMap.toSpanSingleton 𝕜 E (y - x)).restrictScalars ℝ)
  -- There `t ↦ f (x + t (y - x))` has derivative `f' (x + t (y - x))`, within `C` of `φ`.
  simpa using hconv.norm_image_sub_le_of_norm_hasDerivWithin_le'
    (f := fun t : 𝕜 ↦ f (x + t • (y - x))) (φ := φ) (x := 0) (y := 1)
    (fun t ht ↦ (hf _ ht).hasDerivWithinAt_add_smul) (fun t ht ↦ bound _ ht)
    (by simpa using hx) (by simpa using hy)

/-- The mean value inequality with a bound only in the direction of the chord. The bound
is needed only on the segment joining the endpoints. In particular, neither an operator norm
bound nor a full-dimensional domain is required. Derivatives may be taken over a real or
complex scalar field. -/
theorem Convex.norm_image_sub_le_of_norm_hasFDerivWithin_apply_le
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {f : E → F}
    {f' : E → E →L[𝕜] F} {x y : E} {C : ℝ} (hs : Convex ℝ s)
    (hf : ∀ z ∈ s, HasFDerivWithinAt f (f' z) s z)
    (hbound : ∀ z ∈ segment ℝ x y, ‖f' z (y - x)‖ ≤ C)
    (hx : x ∈ s) (hy : y ∈ s) : ‖f y - f x‖ ≤ C := by
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  have hsub : segment ℝ x y ⊆ s := hs.segment_subset hx hy
  simpa using (convex_segment x y).norm_image_sub_le_of_norm_hasLineDerivWithinAt_le' (φ := 0)
    (fun z hz ↦ ((hf z (hsub hz)).mono hsub).hasLineDerivWithinAt (y - x))
    (by simpa using hbound) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)

namespace TauCeti

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f' : E → E →L[𝕜] F}

/-- **Continuous directional derivatives give a strict derivative**, over `𝕜 = ℝ` or `ℂ`. If `f`
has derivative `f' z v` in every direction `v` at every point `z` near `x`, and `f'` is continuous
at `x`, then `f` is strictly differentiable at `x` with derivative `f' x`. -/
theorem hasStrictFDerivAt_of_hasLineDerivAt_of_continuousAt {x : E}
    (hder : ∀ᶠ z in 𝓝 x, ∀ v, HasLineDerivAt 𝕜 f (f' z v) z v) (hcont : ContinuousAt f' x) :
    HasStrictFDerivAt f (f' x) x := by
  rw [hasStrictFDerivAt_iff_isLittleO, isLittleO_iff]
  refine fun c hc ↦ eventually_nhds_iff_ball.mpr ?_
  -- Choose a ball on which the directional derivatives exist and `‖f' z - f' x‖ < c`.
  obtain ⟨ε, ε0, hε⟩ := Metric.mem_nhds_iff.mp (inter_mem hder (hcont <| ball_mem_nhds _ hc))
  refine ⟨ε, ε0, ?_⟩
  rintro ⟨a, b⟩ h
  rw [← ball_prod_same, prodMk_mem_set_prod_eq] at h
  have hf' : ∀ z ∈ ball x ε, ‖f' z - f' x‖ ≤ c := fun z hz ↦ by
    rw [← dist_eq_norm]
    exact (hε hz).2.le
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  exact (convex_ball x ε).norm_image_sub_le_of_norm_hasLineDerivWithinAt_le'
    (fun z hz ↦ ((hε hz).1 (a - b)).hasLineDerivWithinAt _)
    (fun z hz ↦ (f' z - f' x).le_of_opNorm_le (hf' z hz) (a - b)) h.2 h.1

end TauCeti
