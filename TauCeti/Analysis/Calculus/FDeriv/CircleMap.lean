/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap

/-!
# Images of circles under differentiable maps

The loop `θ ↦ u(z₀ + ρ e^{iθ})` traced by a map `u : ℂ → E` along the circle of radius `ρ` about
`z₀` has speed at most `ρ ‖du‖`. Since any two points of the circle are joined by an arc of
angle at most `π`, the image of the circle has diameter at most `π ρ` times a bound on `‖du‖`
along it. Consequently, if `|z - z₀| ‖du(z)‖ → 0` as `z → z₀`, the images of the
circles about `z₀` shrink to points as their radius tends to `0`.

The same holds for the upper half of a circle about a point `z₀` of the real axis: its points
are joined by arcs of angle at most `π` inside the half-circle, along which only derivatives
within the closed upper half-plane are needed.

If `u` is only differentiable within a set containing the circle near a given angle, for instance
a closed disc whose boundary is the circle, the velocity of the loop at that angle is still given
by the derivative of `u` within that set.

## Main results

* `TauCeti.deriv_comp_circleMap_eq_fderivWithin`: the velocity of the loop
  `θ ↦ u(z₀ + ρ e^{iθ})` is the derivative of `u` within any set containing the nearby arc of the
  circle, applied to the tangent vector `i ρ e^{iθ}`.
* `TauCeti.continuous_deriv_comp_circleMap`: for `u` of class `C¹` on an open set containing the
  circle, the velocity of the loop `θ ↦ u(z₀ + ρ e^{iθ})` is continuous.
* `TauCeti.norm_sub_le_of_norm_fderiv_le_circle`: if `‖du‖ ≤ L` along the arc of the circle of
  radius `ρ` about `z₀` between the angles `θ₁` and `θ₂`, then the images of its endpoints are at
  distance at most `L ρ |θ₂ - θ₁|`.
* `TauCeti.diam_image_sphere_le_of_norm_fderiv_le`: if `‖du‖ ≤ M` on the circle of radius `ρ`
  about `z₀`, then the image of that circle has diameter at most `π ρ M`.
* `TauCeti.tendsto_diam_image_sphere_nhdsGT_zero_of_tendsto`: if `u` is differentiable near
  `z₀` (except possibly at `z₀`) and `|z - z₀| ‖du(z)‖ → 0` as `z → z₀`, then the diameter of
  the image of the circle of radius `ρ` about `z₀` tends to `0` as `ρ → 0`.
* `TauCeti.tendsto_diam_image_sphere_comp_equivRealProdCLM_nhdsGT_zero`: the same for a map on
  `ℝ × ℝ`, read in the complex coordinate `Complex.equivRealProdCLM`.
* `TauCeti.norm_sub_le_of_norm_fderiv_le_annulus`: if `‖du‖ ≤ L` on the closed annulus
  `r₁ ≤ |z - z₀| ≤ r₂`, then any two of its points have images at distance at most
  `L (π r₂ + (r₂ - r₁))`, joining them by an arc of a circle and a segment of a ray.
* `TauCeti.diam_image_inter_sphere_le_of_norm_fderivWithin_le` and
  `TauCeti.tendsto_diam_image_inter_sphere_nhdsGT_zero_of_tendsto`: the same for the upper half
  of the circle about a point `z₀` of the real axis, for maps differentiable only within the
  closed upper half-plane. These are the half-circles about a boundary puncture of a half-disc.
* `TauCeti.exists_pos_mapsTo_thickening_inter_of_tendsto`: if moreover `u` maps the real axis into
  `L` and the punctured half-disc about `z₀` into `K`, then it maps small punctured half-discs into
  any given thickening of `L ∩ K`.
-/

public section

namespace TauCeti

open Complex Metric Set Filter Topology
open scoped Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℂ → E} {z₀ : ℂ}

/-- If `u : ℂ → E` is differentiable within a set `s` containing the arc of the circle of radius `ρ`
about `z₀` near the angle `θ`, then the velocity at `θ` of the loop `θ ↦ u(z₀ + ρ e^{iθ})` is the
derivative of `u` within `s` applied to the tangent vector `i ρ e^{iθ}` of the circle. -/
theorem deriv_comp_circleMap_eq_fderivWithin {s : Set ℂ} {ρ θ : ℝ}
    (hs : ∀ᶠ t in 𝓝 θ, circleMap z₀ ρ t ∈ s)
    (hu : DifferentiableWithinAt ℝ u s (circleMap z₀ ρ θ)) :
    deriv (fun θ ↦ u (circleMap z₀ ρ θ)) θ =
      fderivWithin ℝ u s (circleMap z₀ ρ θ) (circleMap 0 ρ θ * I) :=
  (hu.hasFDerivWithinAt.comp_hasDerivAt θ (hasDerivAt_circleMap z₀ ρ θ) hs).deriv

/-- If `u : ℂ → E` is of class `C¹` on an open set `s` containing the circle of radius `|ρ|` about
`z₀`, then the velocity `θ ↦ (u ∘ circleMap z₀ ρ)'(θ)` of the loop traced by `u` is continuous. -/
theorem continuous_deriv_comp_circleMap {s : Set ℂ} {ρ : ℝ} (hs : IsOpen s)
    (hsub : sphere z₀ |ρ| ⊆ s) (hu : ContDiffOn ℝ 1 u s) :
    Continuous fun θ ↦ deriv (fun t ↦ u (circleMap z₀ ρ t)) θ := by
  have hmem (θ : ℝ) : circleMap z₀ ρ θ ∈ s := hsub (circleMap_mem_sphere' z₀ ρ θ)
  have heq : (fun θ ↦ deriv (fun t ↦ u (circleMap z₀ ρ t)) θ) =
      fun θ ↦ fderiv ℝ u (circleMap z₀ ρ θ) (circleMap 0 ρ θ * I) := funext fun θ ↦
    (((hu.differentiableOn one_ne_zero _ (hmem θ)).differentiableAt
      (hs.mem_nhds (hmem θ))).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_circleMap z₀ ρ θ)).deriv
  rw [heq]
  exact ((hu.continuousOn_fderiv_of_isOpen hs le_rfl).comp_continuous
    (continuous_circleMap z₀ ρ) hmem).clm_apply (by fun_prop)

/-- If `u : ℂ → E` is differentiable with `‖du‖ ≤ L` along the arc of the circle of radius
`ρ ≥ 0` about `z₀` between the angles `θ₁` and `θ₂`, then the images of the endpoints of the arc
are at distance at most `L ρ |θ₂ - θ₁|`. -/
theorem norm_sub_le_of_norm_fderiv_le_circle {ρ L θ₁ θ₂ : ℝ} (hρ : 0 ≤ ρ)
    (hu : ∀ θ ∈ uIcc θ₁ θ₂, DifferentiableAt ℝ u (circleMap z₀ ρ θ))
    (hL : ∀ θ ∈ uIcc θ₁ θ₂, ‖fderiv ℝ u (circleMap z₀ ρ θ)‖ ≤ L) :
    ‖u (circleMap z₀ ρ θ₂) - u (circleMap z₀ ρ θ₁)‖ ≤ L * ρ * |θ₂ - θ₁| := by
  refine (convex_uIcc θ₁ θ₂).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun θ ↦ u (circleMap z₀ ρ θ))
    (fun θ hθ ↦ ((hu θ hθ).hasFDerivAt.comp_hasDerivAt θ
      (hasDerivAt_circleMap z₀ ρ θ)).hasDerivWithinAt) (fun θ hθ ↦ ?_) left_mem_uIcc
    right_mem_uIcc |>.trans_eq (by rw [Real.norm_eq_abs])
  calc _ ≤ ‖fderiv ℝ u (circleMap z₀ ρ θ)‖ * ‖circleMap 0 ρ θ * I‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ L * ρ := by
      rw [norm_mul, norm_I, mul_one, norm_circleMap_zero, abs_of_nonneg hρ]
      gcongr
      exact hL θ hθ

/-- Along a convex set `T` of angles, on which the arc `θ ↦ circleMap z₀ ρ θ` stays in `s` and
`u : ℂ → E` is differentiable within `s` with `‖du‖ ≤ M`, the points of the arc at angles at most
`π` apart have images at distance at most `π ρ M`. -/
private theorem norm_sub_circleMap_le_pi_mul {s : Set ℂ} {T : Set ℝ} {ρ M θ φ : ℝ}
    (hT : Convex ℝ T) (hρ : 0 ≤ ρ) (hTs : MapsTo (circleMap z₀ ρ) T s)
    (hu : ∀ ψ ∈ T, DifferentiableWithinAt ℝ u s (circleMap z₀ ρ ψ))
    (hM : ∀ ψ ∈ T, ‖fderivWithin ℝ u s (circleMap z₀ ρ ψ)‖ ≤ M)
    (hθ : θ ∈ T) (hφ : φ ∈ T) (hθφ : ‖φ - θ‖ ≤ π) :
    ‖u (circleMap z₀ ρ φ) - u (circleMap z₀ ρ θ)‖ ≤ π * ρ * M := by
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM θ hθ)
  -- On `T` the arc `θ ↦ u (circleMap z₀ ρ θ)` has speed at most `ρ M`.
  calc ‖u (circleMap z₀ ρ φ) - u (circleMap z₀ ρ θ)‖ ≤ ρ * M * ‖φ - θ‖ := by
        refine hT.norm_image_sub_le_of_norm_hasDerivWithin_le (f := u ∘ circleMap z₀ ρ)
          (fun x hx ↦ (hu x hx).hasFDerivWithinAt.comp_hasDerivWithinAt x
            (hasDerivAt_circleMap z₀ ρ x).hasDerivWithinAt hTs) (fun x hx ↦ ?_) hθ hφ
        refine ((fderivWithin ℝ u s _).le_opNorm _).trans ?_
        simpa [norm_circleMap_zero, abs_of_nonneg hρ, mul_comm] using
          mul_le_mul_of_nonneg_left (hM x hx) hρ
    _ ≤ ρ * M * π := mul_le_mul_of_nonneg_left hθφ (mul_nonneg hρ hM₀)
    _ = π * ρ * M := by ring

/-- Let `s ∩ sphere z₀ ρ` be pieces of circles about `z₀` whose images have diameter at most
`π ρ M` whenever `u` is differentiable within `s` on them with `‖du‖ ≤ M`. If `u` is
differentiable within `s` near `z₀` (except possibly at `z₀`) and `|z - z₀| ‖du(z)‖ → 0` as
`z → z₀` in `s`, then these diameters tend to `0` as `ρ → 0`. -/
private theorem tendsto_diam_image_inter_sphere_nhdsGT_zero_of_diam_le {s : Set ℂ}
    (hdiam : ∀ ⦃ρ M : ℝ⦄, 0 < ρ → (∀ z ∈ s ∩ sphere z₀ ρ, DifferentiableWithinAt ℝ u s z) →
      (∀ z ∈ s ∩ sphere z₀ ρ, ‖fderivWithin ℝ u s z‖ ≤ M) →
      diam (u '' (s ∩ sphere z₀ ρ)) ≤ π * ρ * M)
    (hu : ∀ᶠ z in 𝓝[s \ {z₀}] z₀, DifferentiableWithinAt ℝ u s z)
    (hd : Tendsto (fun z ↦ ‖z - z₀‖ * ‖fderivWithin ℝ u s z‖) (𝓝[s \ {z₀}] z₀) (𝓝 0)) :
    Tendsto (fun ρ ↦ diam (u '' (s ∩ sphere z₀ ρ))) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨r₀, hr₀, hsub⟩ := Metric.mem_nhdsWithin_iff.1
    (hu.and (hd.eventually (gt_mem_nhds (by positivity : 0 < η / 8))))
  filter_upwards [Ioo_mem_nhdsGT hr₀] with ρ ⟨hρ₀, hρ₁⟩
  -- On `s ∩ sphere z₀ ρ`, `u` is differentiable within `s` with `ρ ‖du‖ < η / 8`.
  have harc (z : ℂ) (hz : z ∈ s ∩ sphere z₀ ρ) :
      DifferentiableWithinAt ℝ u s z ∧ ρ * ‖fderivWithin ℝ u s z‖ < η / 8 := by
    rw [← mem_sphere_iff_norm.1 hz.2]
    exact hsub ⟨sphere_subset_ball hρ₁ hz.2, hz.1, ne_of_mem_sphere hz.2 hρ₀.ne'⟩
  have h := hdiam (M := η / 8 / ρ) hρ₀ (fun z hz ↦ (harc z hz).1) fun z hz ↦ by
    rw [le_div_iff₀ hρ₀, mul_comm]
    exact (harc z hz).2.le
  rw [dist_zero_right, Real.norm_of_nonneg diam_nonneg]
  calc diam (u '' (s ∩ sphere z₀ ρ)) ≤ π * ρ * (η / 8 / ρ) := h
    _ = π / 8 * η := by field_simp
    _ < η := by nlinarith [Real.pi_le_four]

/-- If `u : ℂ → E` is differentiable on the circle of radius `ρ ≥ 0` about `z₀`, with
`‖du‖ ≤ M` there, then the image of that circle has diameter at most `π ρ M`. -/
theorem diam_image_sphere_le_of_norm_fderiv_le {ρ M : ℝ} (hρ : 0 ≤ ρ)
    (hu : ∀ z ∈ sphere z₀ ρ, DifferentiableAt ℝ u z)
    (hM : ∀ z ∈ sphere z₀ ρ, ‖fderiv ℝ u z‖ ≤ M) :
    diam (u '' sphere z₀ ρ) ≤ π * ρ * M := by
  have hcmem (θ : ℝ) : circleMap z₀ ρ θ ∈ sphere z₀ ρ := circleMap_mem_sphere z₀ hρ θ
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM _ (hcmem 0))
  refine diam_le_of_forall_dist_le (by positivity) ?_
  have hsph : range (circleMap z₀ ρ) = sphere z₀ ρ := by
    rw [range_circleMap, abs_of_nonneg hρ]
  rw [← hsph]
  rintro _ ⟨_, ⟨θ, rfl⟩, rfl⟩ _ ⟨_, ⟨φ, rfl⟩, rfl⟩
  -- Any two points of the circle are joined by an arc of angle at most `π`.
  obtain ⟨ψ, hψ, hφψ⟩ := (periodic_circleMap z₀ ρ).exists_mem_Ico Real.two_pi_pos φ (θ - π)
  rw [dist_eq_norm', hφψ]
  have h : |ψ - θ| ≤ π := by
    rw [abs_le]
    constructor <;> linarith [hψ.1, hψ.2]
  calc ‖u (circleMap z₀ ρ ψ) - u (circleMap z₀ ρ θ)‖ ≤ M * ρ * |ψ - θ| :=
      norm_sub_le_of_norm_fderiv_le_circle hρ (fun x _ ↦ hu _ (hcmem x)) fun x _ ↦ hM _ (hcmem x)
    _ ≤ M * ρ * π := mul_le_mul_of_nonneg_left h (mul_nonneg hM₀ hρ)
    _ = π * ρ * M := by ring

/-- If `u : ℂ → E` is differentiable near `z₀`, except possibly at `z₀`, and
`|z - z₀| ‖du(z)‖ → 0` as `z → z₀`, then the image of the circle of radius `ρ` about `z₀` has
diameter tending to `0` as `ρ → 0⁺`. -/
theorem tendsto_diam_image_sphere_nhdsGT_zero_of_tendsto
    (hu : ∀ᶠ z in 𝓝[≠] z₀, DifferentiableAt ℝ u z)
    (hd : Tendsto (fun z ↦ ‖z - z₀‖ * ‖fderiv ℝ u z‖) (𝓝[≠] z₀) (𝓝 0)) :
    Tendsto (fun ρ ↦ diam (u '' sphere z₀ ρ)) (𝓝[>] 0) (𝓝 0) := by
  simpa only [univ_inter] using tendsto_diam_image_inter_sphere_nhdsGT_zero_of_diam_le
    (s := univ) (fun ρ M hρ hu hM ↦ by
      simp only [univ_inter, differentiableWithinAt_univ, fderivWithin_univ] at hu hM ⊢
      exact diam_image_sphere_le_of_norm_fderiv_le hρ.le hu hM)
    (by simpa only [← compl_eq_univ_sdiff, differentiableWithinAt_univ] using hu)
    (by simpa only [← compl_eq_univ_sdiff, fderivWithin_univ] using hd)

/-- `TauCeti.tendsto_diam_image_sphere_nhdsGT_zero_of_tendsto` for a map `f` on `ℝ × ℝ` read in
the complex coordinate `Complex.equivRealProdCLM`: if `f` is differentiable near `p`, except
possibly at `p`, and `‖z - p‖ ‖df(z)‖ → 0` as `z → p`, then the image under `f` of the circle of
radius `ρ` about the point with real coordinates `p` has diameter tending to `0` as `ρ → 0⁺`. -/
theorem tendsto_diam_image_sphere_comp_equivRealProdCLM_nhdsGT_zero {f : ℝ × ℝ → E}
    {p : ℝ × ℝ} (hf : ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℝ f z)
    (hd : Tendsto (fun z ↦ ‖z - p‖ * ‖fderiv ℝ f z‖) (𝓝[≠] p) (𝓝 0)) :
    Tendsto (fun ρ ↦ diam ((fun w ↦ f (equivRealProdCLM w)) '' sphere (equivRealProdCLM.symm p) ρ))
      (𝓝[>] 0) (𝓝 0) := by
  rw [← map_equivRealProdCLM_nhdsNE] at hf hd
  refine tendsto_diam_image_sphere_nhdsGT_zero_of_tendsto
    ((eventually_map.1 hf).mono fun w hw ↦ hw.comp w equivRealProdCLM.differentiableAt) ?_
  -- `‖w - w₀‖ ≤ 2 ‖z - p‖` and `‖d(f ∘ equivRealProdCLM)(w)‖ ≤ ‖df(z)‖ ‖equivRealProdCLM‖` at the
  -- point `z` with complex coordinate `w`.
  set C := ‖(equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)‖
  have h := (tendsto_map'_iff.1 hd).const_mul (2 * C)
  rw [mul_zero] at h
  refine squeeze_zero (fun _ ↦ by positivity) (fun w ↦ ?_) h
  have hfd : fderiv ℝ (fun w ↦ f (equivRealProdCLM w)) w =
      (fderiv ℝ f (equivRealProdCLM w)).comp (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) :=
    equivRealProdCLM.comp_right_fderiv
  rw [hfd]
  calc ‖w - equivRealProdCLM.symm p‖ *
        ‖(fderiv ℝ f (equivRealProdCLM w)).comp (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)‖
      ≤ (2 * ‖equivRealProdCLM w - p‖) * (‖fderiv ℝ f (equivRealProdCLM w)‖ * C) :=
        mul_le_mul (norm_sub_equivRealProdCLM_symm_le_two_mul w p)
          (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) (by positivity)
    _ = 2 * C * (‖equivRealProdCLM w - p‖ * ‖fderiv ℝ f (equivRealProdCLM w)‖) := by ring

/-- If `u : ℂ → E` is differentiable on the closed annulus `r₁ ≤ |z - z₀| ≤ r₂`, with
`‖du‖ ≤ L` there, then any two points of the annulus have images at distance at most
`L (π r₂ + (r₂ - r₁))`: the inner of the two points is joined to the ray through the outer one by
an arc of its circle, of length at most `π r₂`, and then to the outer point along that ray, a
segment of length at most `r₂ - r₁`. -/
theorem norm_sub_le_of_norm_fderiv_le_annulus {r₁ r₂ L : ℝ}
    (hu : ∀ z, r₁ ≤ ‖z - z₀‖ → ‖z - z₀‖ ≤ r₂ → DifferentiableAt ℝ u z)
    (hL : ∀ z, r₁ ≤ ‖z - z₀‖ → ‖z - z₀‖ ≤ r₂ → ‖fderiv ℝ u z‖ ≤ L) {w₁ w₂ : ℂ}
    (hw₁ : r₁ ≤ ‖w₁ - z₀‖ ∧ ‖w₁ - z₀‖ ≤ r₂) (hw₂ : r₁ ≤ ‖w₂ - z₀‖ ∧ ‖w₂ - z₀‖ ≤ r₂) :
    ‖u w₁ - u w₂‖ ≤ L * (π * r₂ + (r₂ - r₁)) := by
  wlog hle : ‖w₁ - z₀‖ ≤ ‖w₂ - z₀‖ generalizing w₁ w₂
  · rw [norm_sub_rev]
    exact this hw₂ hw₁ (le_of_not_ge hle)
  set ρ₁ := ‖w₁ - z₀‖
  set ρ₂ := ‖w₂ - z₀‖
  set θ := arg (w₂ - z₀)
  have hρ₁ : 0 ≤ ρ₁ := norm_nonneg _
  have hL₀ : 0 ≤ L := (norm_nonneg _).trans (hL w₁ hw₁.1 hw₁.2)
  have hmem {ρ : ℝ} (hρ : ρ ∈ Icc ρ₁ ρ₂) : r₁ ≤ ‖circleMap z₀ ρ θ - z₀‖ ∧
      ‖circleMap z₀ ρ θ - z₀‖ ≤ r₂ := by
    rw [norm_circleMap_sub_center _ (hρ₁.trans hρ.1)]
    exact ⟨hw₁.1.trans hρ.1, hρ.2.trans hw₂.2⟩
  -- Along the arc of the circle of radius `ρ₁` from `w₁` to the ray through `w₂`.
  have harc : ‖u w₁ - u (circleMap z₀ ρ₁ θ)‖ ≤ π * ρ₁ * L := by
    have hsph : ∀ z ∈ sphere z₀ ρ₁, r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂ := fun z hz ↦ by
      rw [mem_sphere_iff_norm.1 hz]
      exact ⟨hw₁.1, hw₁.2⟩
    have hcont : ContinuousOn u (sphere z₀ ρ₁) := fun z hz ↦
      (hu z (hsph z hz).1 (hsph z hz).2).continuousAt.continuousWithinAt
    rw [← dist_eq_norm]
    refine (dist_le_diam_of_mem ((isCompact_sphere z₀ ρ₁).image_of_continuousOn hcont).isBounded
      (mem_image_of_mem u (mem_sphere_iff_norm.2 rfl))
      (mem_image_of_mem u (circleMap_mem_sphere z₀ hρ₁ θ))).trans ?_
    exact diam_image_sphere_le_of_norm_fderiv_le hρ₁ (fun z hz ↦ hu z (hsph z hz).1 (hsph z hz).2)
      fun z hz ↦ hL z (hsph z hz).1 (hsph z hz).2
  -- Along the ray at the angle of `w₂`, from radius `ρ₁` to radius `ρ₂`.
  have hray : ‖u w₂ - u (circleMap z₀ ρ₁ θ)‖ ≤ L * (ρ₂ - ρ₁) := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun ρ ↦ u (circleMap z₀ ρ θ))
      (f' := fun ρ ↦ fderiv ℝ u (circleMap z₀ ρ θ) (exp (θ * I))) (C := L)
      (fun ρ hρ ↦ ((hu _ (hmem hρ).1 (hmem hρ).2).hasFDerivAt.comp_hasDerivAt ρ
        (hasDerivAt_circleMap_radius z₀ ρ θ)).hasDerivWithinAt)
      (fun ρ hρ ↦ ((fderiv ℝ u _).le_opNorm _).trans (by
        rw [norm_exp_ofReal_mul_I, mul_one]
        exact hL _ (hmem (Ico_subset_Icc_self hρ)).1 (hmem (Ico_subset_Icc_self hρ)).2))
      ρ₂ ⟨hle, le_rfl⟩
    rwa [circleMap_norm_sub_arg_sub] at h
  calc ‖u w₁ - u w₂‖ ≤ ‖u w₁ - u (circleMap z₀ ρ₁ θ)‖ + ‖u w₂ - u (circleMap z₀ ρ₁ θ)‖ := by
        rw [← norm_neg (u w₂ - _), neg_sub]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ π * ρ₁ * L + L * (ρ₂ - ρ₁) := add_le_add harc hray
    _ ≤ π * r₂ * L + L * (r₂ - r₁) := by
        gcongr
        · exact hw₁.2
        · exact hw₂.2
        · exact hw₁.1
    _ = L * (π * r₂ + (r₂ - r₁)) := by ring

/-- A point of the upper half of the circle of radius `ρ` about a point `z₀` of the real axis is
`circleMap z₀ ρ θ` for an angle `θ ∈ [0, π]`, namely the argument of `z - z₀`. -/
theorem exists_mem_Icc_circleMap_eq_of_mem_inter_sphere (hz₀ : z₀.im = 0) {ρ : ℝ} {z : ℂ}
    (hz : z ∈ {z : ℂ | 0 ≤ z.im} ∩ sphere z₀ ρ) :
    ∃ θ ∈ Icc 0 π, circleMap z₀ ρ θ = z := by
  refine ⟨arg (z - z₀), ⟨arg_nonneg_iff.2 (by simpa [hz₀] using hz.1), arg_le_pi _⟩, ?_⟩
  rw [circleMap, ← mem_sphere_iff_norm.1 hz.2, norm_mul_exp_arg_mul_I, add_sub_cancel]

/-- If `u : ℂ → E` is differentiable within the closed upper half-plane at the points of the
upper half of the circle of radius `ρ ≥ 0` about a point `z₀` of the real axis, with
`‖du‖ ≤ M` there, then the image of that half-circle has diameter at most `π ρ M`. -/
theorem diam_image_inter_sphere_le_of_norm_fderivWithin_le {ρ M : ℝ} (hz₀ : z₀.im = 0)
    (hρ : 0 ≤ ρ)
    (hu : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ sphere z₀ ρ, DifferentiableWithinAt ℝ u {z | 0 ≤ z.im} z)
    (hM : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ sphere z₀ ρ, ‖fderivWithin ℝ u {z | 0 ≤ z.im} z‖ ≤ M) :
    diam (u '' ({z : ℂ | 0 ≤ z.im} ∩ sphere z₀ ρ)) ≤ π * ρ * M := by
  set H : Set ℂ := {z | 0 ≤ z.im}
  have hcmem (θ : ℝ) (hθ : θ ∈ Icc 0 π) : circleMap z₀ ρ θ ∈ H ∩ sphere z₀ ρ :=
    ⟨by simpa [H, circleMap, hz₀] using
        mul_nonneg hρ (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2),
      circleMap_mem_sphere z₀ hρ θ⟩
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM _ (hcmem 0 ⟨le_rfl, Real.pi_pos.le⟩))
  refine diam_le_of_forall_dist_le (by positivity) ?_
  rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩
  obtain ⟨θ, hθ, rfl⟩ := exists_mem_Icc_circleMap_eq_of_mem_inter_sphere hz₀ hz
  obtain ⟨φ, hφ, rfl⟩ := exists_mem_Icc_circleMap_eq_of_mem_inter_sphere hz₀ hz'
  rw [dist_eq_norm']
  refine norm_sub_circleMap_le_pi_mul (convex_Icc 0 π) hρ (fun x hx ↦ (hcmem x hx).1)
    (fun x hx ↦ hu _ (hcmem x hx)) (fun x hx ↦ hM _ (hcmem x hx)) hθ hφ ?_
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hθ.1, hθ.2, hφ.1, hφ.2]

/-- If `u : ℂ → E` is differentiable within the closed upper half-plane near a point `z₀` of the
real axis (except possibly at `z₀`), and `|z - z₀| ‖du(z)‖ → 0` as `z → z₀` in the closed upper
half-plane, then the diameter of the image of the upper half of the circle of radius `ρ` about
`z₀` tends to `0` as `ρ → 0`. -/
theorem tendsto_diam_image_inter_sphere_nhdsGT_zero_of_tendsto (hz₀ : z₀.im = 0)
    (hu : ∀ᶠ z in 𝓝[{z | 0 ≤ z.im} \ {z₀}] z₀, DifferentiableWithinAt ℝ u {z | 0 ≤ z.im} z)
    (hd : Tendsto (fun z ↦ ‖z - z₀‖ * ‖fderivWithin ℝ u {z | 0 ≤ z.im} z‖)
      (𝓝[{z | 0 ≤ z.im} \ {z₀}] z₀) (𝓝 0)) :
    Tendsto (fun ρ ↦ diam (u '' ({z : ℂ | 0 ≤ z.im} ∩ sphere z₀ ρ))) (𝓝[>] 0) (𝓝 0) :=
  tendsto_diam_image_inter_sphere_nhdsGT_zero_of_diam_le
    (fun _ _ hρ ↦ diam_image_inter_sphere_le_of_norm_fderivWithin_le hz₀ hρ.le) hu hd

/-- **Near a boundary puncture a map approaches its boundary condition.** Let `u : ℂ → E` be
differentiable within the closed upper half-plane at the points of the punctured half-disc
`{0 ≤ im z} ∩ B_R(z₀) \ {z₀}` about a point `z₀` of the real axis, mapping the real axis into `L`
and the punctured half-disc into `K`. If `|z - z₀| ‖du(z)‖ → 0` as `z → z₀` in the closed upper
half-plane, the images of the half-circles about `z₀` shrink, so `u` maps some smaller punctured
half-disc into the `δ`-thickening of `L ∩ K`. -/
theorem exists_pos_mapsTo_thickening_inter_of_tendsto {L K : Set E} {R δ : ℝ} (hz₀ : z₀.im = 0)
    (hR : 0 < R)
    (hu : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball z₀ R \ {z₀}),
      DifferentiableWithinAt ℝ u {z | 0 ≤ z.im} z)
    (huL : ∀ z ∈ ball z₀ R \ {z₀}, z.im = 0 → u z ∈ L)
    (huK : MapsTo u ({z | 0 ≤ z.im} ∩ (ball z₀ R \ {z₀})) K)
    (hd : Tendsto (fun z ↦ ‖z - z₀‖ * ‖fderivWithin ℝ u {z | 0 ≤ z.im} z‖)
      (𝓝[{z | 0 ≤ z.im} \ {z₀}] z₀) (𝓝 0)) (hδ : 0 < δ) :
    ∃ r > 0, r ≤ R ∧ MapsTo u ({z | 0 ≤ z.im} ∩ (ball z₀ r \ {z₀})) (thickening δ (L ∩ K)) := by
  have hdiam := tendsto_diam_image_inter_sphere_nhdsGT_zero_of_tendsto hz₀ (by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds z₀ hR)] with z hz hzR
    exact hu z ⟨hz.1, hzR, hz.2⟩) hd
  obtain ⟨r, hr, hdiam⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hdiam.eventually (gt_mem_nhds hδ))
  refine ⟨min r R, lt_min hr hR, min_le_right _ _, fun z hz ↦ ?_⟩
  set ρ := ‖z - z₀‖
  have hρ : 0 < ρ := norm_pos_iff.2 (sub_ne_zero.2 hz.2.2)
  have hρr : ρ < min r R := by simpa only [mem_ball, dist_eq_norm] using hz.2.1
  -- Compare `u z` with the value at the point `z₀ + ρ` of the axis on the same half-circle.
  have hS : {z : ℂ | 0 ≤ z.im} ∩ sphere z₀ ρ ⊆ {z | 0 ≤ z.im} ∩ (ball z₀ R \ {z₀}) :=
    fun y hy ↦ ⟨hy.1, sphere_subset_ball (hρr.trans_le (min_le_right _ _)) hy.2,
      ne_of_mem_sphere hy.2 hρ.ne'⟩
  have hx : z₀ + (ρ : ℂ) ∈ {z : ℂ | 0 ≤ z.im} ∩ sphere z₀ ρ :=
    ⟨by simp [hz₀], by simp [abs_of_pos hρ]⟩
  have hzS : z ∈ {z : ℂ | 0 ≤ z.im} ∩ sphere z₀ ρ := ⟨hz.1, by simp [ρ]⟩
  have hcpt : IsCompact (u '' ({z : ℂ | 0 ≤ z.im} ∩ sphere z₀ ρ)) :=
    ((isCompact_sphere z₀ ρ).inter_left (isClosed_le continuous_const continuous_im)
      ).image_of_continuousOn fun y hy ↦ (hu y (hS hy)).continuousWithinAt.mono inter_subset_left
  refine mem_thickening_iff.2 ⟨u (z₀ + ρ), ⟨huL _ (hS hx).2 (by simp [hz₀]), huK (hS hx)⟩, ?_⟩
  exact (dist_le_diam_of_mem hcpt.isBounded (mem_image_of_mem u hzS)
    (mem_image_of_mem u hx)).trans_lt (hdiam ⟨hρ, hρr.trans_le (min_le_left _ _)⟩)

end TauCeti
