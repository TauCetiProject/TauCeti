/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.DivergenceTheorem.Ball
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Analysis.PDE.Harnack.Basic

/-!
# Harmonic functions on a punctured ball: spherical means and Harnack ratios

Let `E` be a finite-dimensional real inner product space of dimension `n` with an additive Haar
measure `μ`, and let `u` be harmonic on the punctured ball `B_R(x₀) ∖ {x₀}`. This file proves the
two lemmas on such functions that lead to Bôcher's theorem on isolated singularities of positive
harmonic functions.

* **Spherical means.** For `n ≠ 2` the integral of `u` over the sphere of radius `s` about `x₀`,
  against the surface measure `μ.toSphere` of the unit sphere `S`, has the form `α + β s ^ (2 - n)`
  for `0 < s < R` (`InnerProductSpace.HarmonicOnNhd.exists_integral_toSphere_eq_add_mul_rpow`).
* **Harnack ratios on spheres.** If `n ≥ 2`, there is `c > 0`, depending only on `E`, such that
  every nonnegative harmonic `u` on `B_R(x₀) ∖ {x₀}` satisfies `c u(y) ≤ u(x)` whenever
  `0 < ‖x - x₀‖ = ‖y - x₀‖ ≤ R / 2`
  (`TauCeti.harnack_inequality_sphere_of_harmonicOnNhd_ball_sdiff_singleton`).

## The argument

Let `x₀ = 0`; the general case follows by translation. The source differentiates the spherical mean
in the radius; here no derivative in the radius is taken. A `C¹` vector field `V` that is divergence
free on `B_R ∖ {0}` has the same flux `Φ_V(s) = s ^ (n - 1) ∫_{θ ∈ S} ⟪V (s θ), θ⟫` through all the
spheres `‖x‖ = s`, `0 < s < R` (`TauCeti.flux_sphere_eq_of_trace_fderiv_eq_zero`).
Apply this to the two fields of Green's second identity, `∇u` and
`u ∇g - g ∇u` with `g(x) = ‖x‖ ^ (2 - n)`, which are divergence free because `Δu = 0` and
`Δg = 0` away from the origin. With `F(s) = ∫_{θ ∈ S} u (s θ)`, the second flux is
`(2 - n) F(s) - s ^ (2 - n) Φ_{∇u}(s)`; both fluxes are constant, so
`F(s) = α + β s ^ (2 - n)`.

For the Harnack ratio, Harnack's inequality on the compact sphere `‖x‖ = 1 / 2` inside the
connected punctured unit ball (`IsCompact.harnack_inequality`) gives a constant `C` valid for all
nonnegative harmonic functions; it applies to the functions `z ↦ u (x₀ + l z)`, `0 < l ≤ R`, which
carries it to every sphere `‖x - x₀‖ = l / 2`.

## Main results

* `InnerProductSpace.HarmonicOnNhd.exists_integral_toSphere_eq_add_mul_rpow`: the spherical
  integrals of a function harmonic on a punctured ball are `α + β s ^ (2 - n)`.
* `TauCeti.harnack_inequality_sphere_of_harmonicOnNhd_ball_sdiff_singleton`: Harnack's inequality
  on the spheres about the puncture.

## References

* S. Axler, P. Bourdon, W. Ramey, *Harmonic Function Theory*, 2nd edition, Springer GTM 137,
  2001, Lemmas 3.10 and 3.11, pp. 51–52.
-/

public section

open MeasureTheory Metric Set Module InnerProductSpace Laplacian
open scoped RealInnerProductSpace Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace TauCeti

/-- The field `u ∇g - g ∇u` of Green's second identity for `g = ‖x‖ ^ (2 - n)`, written as
`(2 - n) u(x) ‖x‖ ^ (-n) x - ‖x‖ ^ (2 - n) ∇u(x)`, where `n` is the dimension of `E`. -/
private noncomputable def greenField (u : E → ℝ) (x : E) : E :=
  ((2 - finrank ℝ E : ℝ) * u x) • (‖x‖ ^ (-(finrank ℝ E : ℝ)) • x) -
    ‖x‖ ^ (2 - (finrank ℝ E : ℝ)) • ∇ u x

/-- Away from the origin, the Green field of a `C²` function is `C¹`. -/
private theorem contDiffAt_greenField {u : E → ℝ} {x : E} (hx : x ≠ 0) (hu : ContDiffAt ℝ 2 u x) :
    ContDiffAt ℝ 1 (greenField u) x := by
  unfold greenField
  exact ((contDiffAt_const.mul (hu.of_le one_le_two)).smul
    ((contDiffAt_norm_rpow_of_ne _ hx).smul contDiffAt_id)).sub
      ((contDiffAt_norm_rpow_of_ne _ hx).smul (hu.gradient_right (m := 1) le_rfl))

/-- The Green field of `u` is divergence free where `u` is `C²` with `Δu = 0`, away from the
origin. -/
private theorem trace_fderiv_greenField_eq_zero {u : E → ℝ} {x : E} (hx : x ≠ 0)
    (hu : ContDiffAt ℝ 2 u x) (hΔ : Δ u x = 0) :
    LinearMap.trace ℝ E (fderiv ℝ (greenField u) x : E →ₗ[ℝ] E) = 0 := by
  have hdu : DifferentiableAt ℝ u x := hu.differentiableAt (by simp)
  have hχ : DifferentiableAt ℝ (fun y ↦ (2 - (finrank ℝ E : ℝ)) * u y) x := hdu.const_mul _
  have hφ : DifferentiableAt ℝ (fun y : E ↦ ‖y‖ ^ (-(finrank ℝ E : ℝ)) • y) x :=
    (hasFDerivAt_norm_rpow_smul_self_of_ne _ hx).differentiableAt
  have hg : DifferentiableAt ℝ (fun y : E ↦ ‖y‖ ^ (2 - (finrank ℝ E : ℝ))) x :=
    (hasFDerivAt_norm_rpow_of_ne _ hx).differentiableAt
  have hgu : DifferentiableAt ℝ (∇ u) x :=
    (hu.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  -- The field `‖y‖ ^ (-n) y` is divergence free, so only the derivative of `u` contributes.
  have hdiv : LinearMap.trace ℝ E
      (fderiv ℝ (fun y : E ↦ ‖y‖ ^ (-(finrank ℝ E : ℝ)) • y) x : E →ₗ[ℝ] E) = 0 := by
    rw [fderiv_norm_rpow_smul_self_of_ne _ hx, trace_rpow_smul_id_add_smulRight]
    ring
  have h₁ : LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ ((2 - finrank ℝ E : ℝ) * u y) •
      (‖y‖ ^ (-(finrank ℝ E : ℝ)) • y)) x : E →ₗ[ℝ] E) =
        (2 - finrank ℝ E : ℝ) * ‖x‖ ^ (-(finrank ℝ E : ℝ)) * ⟪∇ u x, x⟫ := by
    rw [trace_fderiv_smul hχ hφ, hdiv, fderiv_const_mul hdu]
    simp only [smul_apply, map_smul, inner_gradient_left, smul_eq_mul]
    ring
  -- The field `∇u` is divergence free, so only the derivative of `‖y‖ ^ (2 - n)` contributes.
  have h₂ : LinearMap.trace ℝ E
      (fderiv ℝ (fun y ↦ ‖y‖ ^ (2 - (finrank ℝ E : ℝ)) • ∇ u y) x : E →ₗ[ℝ] E) =
        (2 - finrank ℝ E : ℝ) * ‖x‖ ^ (-(finrank ℝ E : ℝ)) * ⟪∇ u x, x⟫ := by
    rw [trace_fderiv_smul hg hgu, ← laplacian_eq_trace_fderiv_gradient, hΔ,
      fderiv_norm_rpow_of_ne _ hx]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, sub_sub_cancel_left, mul_zero,
      zero_add, real_inner_comm]
  unfold greenField
  rw [fderiv_fun_sub (hχ.fun_smul hφ) (hg.fun_smul hgu), ContinuousLinearMap.toLinearMap_sub,
    map_sub, h₁, h₂, sub_self]

/-- **Harnack's inequality on the spheres about a puncture.** Let `E` have dimension at least `2`.
There is a constant `c > 0`, depending only on `E`, such that for every centre `x₀` and radius `R`,
every function `u` harmonic and nonnegative on `ball x₀ R \ {x₀}` satisfies `c u(y) ≤ u(x)`
whenever `0 < ‖x - x₀‖ = ‖y - x₀‖` and `2 ‖x - x₀‖ ≤ R`. -/
theorem harnack_inequality_sphere_of_harmonicOnNhd_ball_sdiff_singleton (hE : 1 < finrank ℝ E) :
    ∃ c > 0, ∀ {x₀ : E} {R : ℝ} {u : E → ℝ}, HarmonicOnNhd u (ball x₀ R \ {x₀}) →
      (∀ z ∈ ball x₀ R \ {x₀}, 0 ≤ u z) →
        ∀ {x y : E}, x ≠ x₀ → ‖x - x₀‖ = ‖y - x₀‖ → 2 * ‖x - x₀‖ ≤ R → c * u y ≤ u x := by
  have hU : IsOpen (ball (0 : E) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hK : sphere (0 : E) 2⁻¹ ⊆ ball 0 1 \ {0} := fun z hz ↦
    ⟨sphere_subset_ball (by norm_num) hz, fun h ↦ by
      rw [mem_singleton_iff.1 h, mem_sphere_zero_iff_norm, norm_zero] at hz; norm_num at hz⟩
  obtain ⟨C, hC, h⟩ := (isCompact_sphere (0 : E) 2⁻¹).harnack_inequality hU
    (isConnected_ball_sdiff_singleton (Module.lt_rank_of_lt_finrank hE) 0 one_pos).isPreconnected
    hK
  refine ⟨(C + 1)⁻¹, by positivity, fun {x₀ R u} hu hu0 {x y} hx hxy hxR ↦ ?_⟩
  have hx0 : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  -- `w z = u (x₀ + l z)`, `l = 2 ‖x - x₀‖`, is harmonic and nonnegative on `ball 0 1 \ {0}`
  set l : ℝ := 2 * ‖x - x₀‖ with hl
  have hl0 : 0 < l := by positivity
  have hsub {z : E} (hz : z ∈ ball (0 : E) 1 \ {0}) : x₀ + l • z ∈ ball x₀ R \ {x₀} := by
    refine ⟨?_, fun h ↦ hz.2 ?_⟩
    · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hl0.le]
      exact (mul_lt_of_lt_one_right hl0 (mem_ball_zero_iff.1 hz.1)).trans_le hxR
    · exact (smul_eq_zero.1 (add_eq_left.1 (mem_singleton_iff.1 h))).resolve_left hl0.ne'
  have hw : HarmonicOnNhd (fun z ↦ u (x₀ + l • z)) (ball 0 1 \ {0}) :=
    ((harmonicOnNhd_comp_const_add_smul_iff x₀ hl0.ne').2 hu).mono fun z hz ↦ hsub hz
  have hmem {z : E} (hz : ‖z - x₀‖ = ‖x - x₀‖) : l⁻¹ • (z - x₀) ∈ sphere (0 : E) 2⁻¹ := by
    rw [mem_sphere_zero_iff_norm, norm_smul, hz, norm_inv, Real.norm_of_nonneg hl0.le, hl]
    field_simp
  have key := h _ hw (fun z hz ↦ hu0 _ (hsub hz)) _ (hmem hxy.symm) _ (hmem rfl)
  simp only [smul_smul, mul_inv_cancel₀ hl0.ne', one_smul, add_sub_cancel] at key
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith [hu0 x ⟨mem_ball_iff_norm.2 (by linarith), hx⟩]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The flux `s ^ (n - 1) ∫_{θ ∈ S} ⟪V (s θ), θ⟫ dμ.toSphere` of the field `V` through the sphere
of radius `s` about the origin, where `n` is the dimension of `E` and `S` is the unit sphere. -/
private noncomputable def sphereFlux (μ : Measure E) (V : E → E) (s : ℝ) : ℝ :=
  s ^ (finrank ℝ E - 1) * ∫ θ : sphere (0 : E) 1, ⟪V (s • (θ : E)), θ⟫ ∂μ.toSphere

/-- `TauCeti.flux_sphere_eq_of_trace_fderiv_eq_zero` at the origin, in terms of `sphereFlux`. -/
private theorem sphereFlux_eq_of_trace_fderiv_eq_zero {R : ℝ} {V : E → E}
    (hV : ∀ x ∈ ball (0 : E) R \ {0}, ContDiffAt ℝ 1 V x)
    (hdiv : ∀ x ∈ ball (0 : E) R \ {0}, LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) = 0)
    {s t : ℝ} (hs : s ∈ Ioo 0 R) (ht : t ∈ Ioo 0 R) : sphereFlux μ V s = sphereFlux μ V t := by
  simpa only [sphereFlux, zero_add] using
    flux_sphere_eq_of_trace_fderiv_eq_zero (μ := μ) 0 hV hdiv hs ht

/-- The flux of the Green field of `u` through the sphere of radius `s > 0` is `(2 - n)` times the
spherical integral of `u` minus `s ^ (2 - n)` times the flux of `∇u`. -/
private theorem sphereFlux_greenField [Nontrivial E] {u : E → ℝ} {s : ℝ} (hs : 0 < s)
    (hu : ∀ θ : sphere (0 : E) 1, ContinuousAt u (s • (θ : E)))
    (hgu : ∀ θ : sphere (0 : E) 1, ContinuousAt (∇ u) (s • (θ : E))) :
    sphereFlux μ (greenField u) s =
      (2 - finrank ℝ E : ℝ) * ∫ θ : sphere (0 : E) 1, u (s • (θ : E)) ∂μ.toSphere -
        s ^ (2 - (finrank ℝ E : ℝ)) * sphereFlux μ (∇ u) s := by
  have hf : Continuous fun θ : sphere (0 : E) 1 ↦ s • (θ : E) :=
    continuous_const.smul continuous_subtypeVal
  have i₁ : Integrable (fun θ : sphere (0 : E) 1 ↦ u (s • (θ : E))) μ.toSphere :=
    (continuous_iff_continuousAt.2 fun θ ↦ (hu θ).comp (f := fun θ : sphere (0 : E) 1 ↦ s • (θ : E))
      hf.continuousAt).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i₂ : Integrable (fun θ : sphere (0 : E) 1 ↦ ⟪∇ u (s • (θ : E)), θ⟫) μ.toSphere :=
    (continuous_iff_continuousAt.2 fun θ ↦ ((hgu θ).comp
      (f := fun θ : sphere (0 : E) 1 ↦ s • (θ : E)) hf.continuousAt).inner
        continuous_subtypeVal.continuousAt).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hs1 : s ^ (finrank ℝ E - 1) * s ^ (-(finrank ℝ E : ℝ)) * s = 1 := by
    rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel Module.finrank_pos, Real.rpow_neg hs.le,
      Real.rpow_natCast, mul_inv_cancel₀ (pow_pos hs _).ne']
  simp only [sphereFlux, greenField, norm_smul_of_mem_sphere hs.le, inner_sub_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one]
  rw [integral_sub ((i₁.const_mul _).mul_const _) (i₂.const_mul _), integral_mul_const,
    integral_const_mul, integral_const_mul]
  linear_combination (2 - finrank ℝ E : ℝ) *
    (∫ θ : sphere (0 : E) 1, u (s • (θ : E)) ∂μ.toSphere) * hs1

/-- The case `x₀ = 0` of `exists_integral_toSphere_eq_add_mul_rpow`. -/
private theorem exists_integral_toSphere_eq_add_mul_rpow_zero (hn : finrank ℝ E ≠ 2)
    {u : E → ℝ} {R : ℝ} (hu : HarmonicOnNhd u (ball (0 : E) R \ {0})) :
    ∃ α β : ℝ, ∀ s ∈ Ioo 0 R,
      ∫ θ : sphere (0 : E) 1, u (s • (θ : E)) ∂μ.toSphere =
        α + β * s ^ (2 - (finrank ℝ E : ℝ)) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨0, 0, fun s _ ↦ by simp [integral_of_isEmpty]⟩
  rcases le_or_gt R 0 with hR | hR
  · exact ⟨0, 0, fun s hs ↦ absurd (hs.1.trans hs.2) hR.not_gt⟩
  have h2 : (2 - finrank ℝ E : ℝ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hn.symm)
  have hmem {s : ℝ} (hs : s ∈ Ioo 0 R) (θ : sphere (0 : E) 1) : s • (θ : E) ∈ ball 0 R \ {0} := by
    refine ⟨mem_ball_zero_iff.2 ?_, fun h ↦ ?_⟩
    · rw [norm_smul_of_mem_sphere hs.1.le]; exact hs.2
    · have := norm_smul_of_mem_sphere hs.1.le θ
      rw [mem_singleton_iff.1 h, norm_zero] at this
      exact hs.1.ne this
  have hR2 : R / 2 ∈ Ioo 0 R := ⟨half_pos hR, half_lt_self hR⟩
  have hgrad (x : E) (hx : x ∈ ball (0 : E) R \ {0}) : ContDiffAt ℝ 1 (∇ u) x :=
    (hu x hx).1.gradient_right (m := 1) le_rfl
  -- the fluxes of `∇u` and of the Green field are constant
  refine ⟨sphereFlux μ (greenField u) (R / 2) / (2 - finrank ℝ E : ℝ),
    sphereFlux μ (∇ u) (R / 2) / (2 - finrank ℝ E : ℝ), fun s hs ↦ ?_⟩
  have e₁ : sphereFlux μ (∇ u) s = sphereFlux μ (∇ u) (R / 2) :=
    sphereFlux_eq_of_trace_fderiv_eq_zero hgrad (fun x hx ↦ by
      rw [← laplacian_eq_trace_fderiv_gradient]; exact (hu x hx).2.self_of_nhds) hs hR2
  have e₂ : sphereFlux μ (greenField u) s = sphereFlux μ (greenField u) (R / 2) :=
    sphereFlux_eq_of_trace_fderiv_eq_zero (fun x hx ↦ contDiffAt_greenField hx.2 (hu x hx).1)
      (fun x hx ↦ trace_fderiv_greenField_eq_zero hx.2 (hu x hx).1 (hu x hx).2.self_of_nhds) hs hR2
  have h := sphereFlux_greenField (μ := μ) hs.1
    (fun θ ↦ (hu _ (hmem hs θ)).1.continuousAt) fun θ ↦ (hgrad _ (hmem hs θ)).continuousAt
  rw [e₁, e₂] at h
  field_simp
  linear_combination -h

/-- **Spherical integrals on a punctured ball.** Let `E` have dimension `n ≠ 2`. If `u` is harmonic
on `ball x₀ R \ {x₀}`, there are reals `α`, `β` with
`∫_{θ ∈ S} u (x₀ + s θ) dμ.toSphere = α + β s ^ (2 - n)` for every `0 < s < R`, where `S` is the
unit sphere with the surface measure `μ.toSphere`. -/
theorem _root_.InnerProductSpace.HarmonicOnNhd.exists_integral_toSphere_eq_add_mul_rpow
    (hn : finrank ℝ E ≠ 2) {u : E → ℝ} {x₀ : E} {R : ℝ}
    (hu : HarmonicOnNhd u (ball x₀ R \ {x₀})) :
    ∃ α β : ℝ, ∀ s ∈ Ioo 0 R,
      ∫ θ : sphere (0 : E) 1, u (x₀ + s • (θ : E)) ∂μ.toSphere =
        α + β * s ^ (2 - (finrank ℝ E : ℝ)) := by
  have hpre : (· + x₀) ⁻¹' (ball x₀ R \ {x₀}) = ball (0 : E) R \ {0} := by
    ext y
    simp
  have h := exists_integral_toSphere_eq_add_mul_rpow_zero (μ := μ) hn
    (hpre ▸ (harmonicOnNhd_comp_add_right_iff x₀).2 hu)
  simpa only [add_comm x₀] using h

end TauCeti
