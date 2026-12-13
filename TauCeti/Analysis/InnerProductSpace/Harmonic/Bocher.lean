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
measure `μ`, and let `u` be harmonic on the punctured ball `B_R ∖ {0}`. This file proves the two
lemmas on such functions that lead to Bôcher's theorem on isolated singularities of positive
harmonic functions.

* **Spherical means.** For `n ≠ 2` the integral of `u` over the sphere of radius `s`, against the
  surface measure `μ.toSphere` of the unit sphere `S`, has the form `α + β s ^ (2 - n)` for
  `0 < s < R` (`InnerProductSpace.HarmonicOnNhd.exists_integral_toSphere_eq_add_mul_rpow`).
* **Harnack ratios on spheres.** If `n ≥ 2`, there is `c > 0`, depending only on `E`, such that
  every nonnegative harmonic `u` on `B_R ∖ {0}` satisfies `c u(y) ≤ u(x)` whenever
  `0 < ‖x‖ = ‖y‖ ≤ R / 2` (`TauCeti.exists_pos_forall_mul_le_of_norm_eq`).

## The argument

The source differentiates the spherical mean in the radius; here no derivative in the radius is
taken. A `C¹` vector field `V` that is divergence free on `B_R ∖ {0}` has the same flux
`Φ_V(s) = s ^ (n - 1) ∫_{θ ∈ S} ⟪V (s θ), θ⟫` through all the spheres `‖x‖ = s`, `0 < s < R`, by
the divergence theorem on spherical shells (`TauCeti.flux_sphere_eq_of_trace_fderiv_eq_zero`).
Apply this to the two fields of Green's second identity, `∇u` and
`u ∇g - g ∇u` with `g(x) = ‖x‖ ^ (2 - n)`, which are divergence free because `Δu = 0` and
`Δg = 0` away from the origin. With `F(s) = ∫_{θ ∈ S} u (s θ)`, the second flux is
`(2 - n) F(s) - s ^ (2 - n) Φ_{∇u}(s)`; both fluxes are constant, so
`F(s) = α + β s ^ (2 - n)`.

For the Harnack ratio, Harnack's inequality on the compact sphere `‖x‖ = R / 2` inside the
connected punctured ball (`IsCompact.harnack_inequality`) gives a constant `C` valid for all
nonnegative harmonic functions; it applies to the dilates `u (t x)`, `0 < t ≤ 1`, which carries it
to every sphere `‖x‖ = t R / 2`.

## Main results

* `TauCeti.flux_sphere_eq_of_trace_fderiv_eq_zero`: a divergence-free field on a punctured ball
  has the same flux through all spheres about the centre.
* `InnerProductSpace.HarmonicOnNhd.exists_integral_toSphere_eq_add_mul_rpow`: the spherical
  integrals of a function harmonic on a punctured ball are `α + β s ^ (2 - n)`.
* `TauCeti.exists_pos_forall_mul_le_of_norm_eq`: Harnack's inequality on the spheres about the
  puncture.

## References

* S. Axler, P. Bourdon, W. Ramey, *Harmonic Function Theory*, 2nd edition, Springer GTM 137,
  2001, Lemmas 3.10 and 3.11, pp. 51–52.
-/

public section

open MeasureTheory Metric Set Module InnerProductSpace Laplacian
open scoped RealInnerProductSpace Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace TauCeti

/-- The divergence of the field `u ∇g - g ∇u` of Green's second identity, for `g = ‖x‖ ^ (2 - n)`,
written as `(2 - n) u(x) ‖x‖ ^ (-n) x - ‖x‖ ^ (2 - n) ∇u(x)`, vanishes where `u` is `C²` with
`Δu = 0`, away from the origin. -/
private theorem trace_fderiv_green_eq_zero {u : E → ℝ} {x : E} (hx : x ≠ 0)
    (hu : ContDiffAt ℝ 2 u x) (hΔ : Δ u x = 0) :
    LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ ((2 - finrank ℝ E : ℝ) * u y) •
      (‖y‖ ^ (-(finrank ℝ E : ℝ)) • y) - ‖y‖ ^ (2 - (finrank ℝ E : ℝ)) • ∇ u y) x
        : E →ₗ[ℝ] E) = 0 := by
  have hdu : DifferentiableAt ℝ u x := hu.differentiableAt (by simp)
  have hχ : DifferentiableAt ℝ (fun y ↦ (2 - (finrank ℝ E : ℝ)) * u y) x := hdu.const_mul _
  have hφ : DifferentiableAt ℝ (fun y : E ↦ ‖y‖ ^ (-(finrank ℝ E : ℝ)) • y) x :=
    (hasFDerivAt_norm_rpow_smul_self_of_ne _ hx).differentiableAt
  have hg : DifferentiableAt ℝ (fun y : E ↦ ‖y‖ ^ (2 - (finrank ℝ E : ℝ))) x :=
    (hasFDerivAt_norm_rpow_of_ne _ hx).differentiableAt
  have hgu : DifferentiableAt ℝ (∇ u) x :=
    (hu.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [fderiv_fun_sub (hχ.fun_smul hφ) (hg.fun_smul hgu), ContinuousLinearMap.toLinearMap_sub,
    map_sub, trace_fderiv_smul hχ hφ, trace_fderiv_smul hg hgu,
    ← laplacian_eq_trace_fderiv_gradient, hΔ, fderiv_norm_rpow_smul_self_of_ne _ hx,
    trace_rpow_smul_id_add_smulRight, fderiv_norm_rpow_of_ne _ hx, fderiv_const_mul hdu]
  simp only [smul_apply, innerSL_apply_apply, map_smul, smul_eq_mul]
  rw [real_inner_comm (∇ u x) x, inner_gradient_left, sub_sub_cancel_left]
  ring

/-- **Harnack's inequality on the spheres about a puncture.** Let `E` have dimension at least `2`.
There is a constant `c > 0`, depending only on `E`, such that every function `u` harmonic and
nonnegative on `ball 0 R \ {0}` satisfies `c u(y) ≤ u(x)` whenever `0 < ‖x‖ = ‖y‖` and
`2 ‖x‖ ≤ R`. -/
theorem exists_pos_forall_mul_le_of_norm_eq (hE : 1 < finrank ℝ E) :
    ∃ c > 0, ∀ {R : ℝ} {u : E → ℝ}, HarmonicOnNhd u (ball 0 R \ {0}) →
      (∀ z ∈ ball (0 : E) R \ {0}, 0 ≤ u z) →
        ∀ {x y : E}, x ≠ 0 → ‖x‖ = ‖y‖ → 2 * ‖x‖ ≤ R → c * u y ≤ u x := by
  have hU : IsOpen (ball (0 : E) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hK : sphere (0 : E) 2⁻¹ ⊆ ball 0 1 \ {0} := fun z hz ↦
    ⟨sphere_subset_ball (by norm_num) hz, fun h ↦ by
      rw [mem_singleton_iff.1 h, mem_sphere_zero_iff_norm, norm_zero] at hz; norm_num at hz⟩
  obtain ⟨C, hC, h⟩ := (isCompact_sphere (0 : E) 2⁻¹).harnack_inequality hU
    (isConnected_ball_sdiff_singleton (Module.lt_rank_of_lt_finrank hE) 0 one_pos).isPreconnected
    hK
  refine ⟨(C + 1)⁻¹, by positivity, fun {R u} hu hu0 {x y} hx hxy hxR ↦ ?_⟩
  -- the dilate `w z = u (λ z)`, `λ = 2 ‖x‖`, is harmonic and nonnegative on `ball 0 1 \ {0}`
  set l : ℝ := 2 * ‖x‖ with hl
  have hl0 : 0 < l := by positivity
  have hsub {z : E} (hz : z ∈ ball (0 : E) 1 \ {0}) : l • z ∈ ball (0 : E) R \ {0} := by
    refine ⟨mem_ball_zero_iff.2 ?_, fun h ↦ hz.2 ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg hl0.le]
      exact (mul_lt_of_lt_one_right hl0 (mem_ball_zero_iff.1 hz.1)).trans_le hxR
    · exact (smul_eq_zero.1 (mem_singleton_iff.1 h)).resolve_left hl0.ne'
  have hw : HarmonicOnNhd (fun z ↦ u (l • z)) (ball 0 1 \ {0}) :=
    ((harmonicOnNhd_comp_smul_right_iff l hl0.ne').2 hu).mono fun z hz ↦ hsub hz
  have hmem {z : E} (hz : ‖z‖ = ‖x‖) : l⁻¹ • z ∈ sphere (0 : E) 2⁻¹ := by
    rw [mem_sphere_zero_iff_norm, norm_smul, hz, norm_inv, Real.norm_of_nonneg hl0.le, hl]
    field_simp [norm_ne_zero_iff.2 hx]
  have key := h _ hw (fun z hz ↦ hu0 _ (hsub hz)) _ (hmem hxy.symm) _ (hmem rfl)
  simp only [smul_smul, mul_inv_cancel₀ hl0.ne', one_smul] at key
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith [hu0 x ⟨mem_ball_zero_iff.2 (by linarith [norm_pos_iff.2 hx]), hx⟩]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Flux conservation on a punctured ball.** A vector field `V` that is `C¹` and divergence free
on `ball c R \ {c}` has the same flux `s ^ (n - 1) ∫_{θ ∈ S} ⟪V (c + s θ), θ⟫ dμ.toSphere`
through every sphere `‖x - c‖ = s`, `0 < s < R`, where `n` is the dimension of `E`. -/
theorem flux_sphere_eq_of_trace_fderiv_eq_zero (c : E) {R : ℝ} {V : E → E}
    (hV : ∀ x ∈ ball c R \ {c}, ContDiffAt ℝ 1 V x)
    (hdiv : ∀ x ∈ ball c R \ {c}, LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) = 0)
    {s t : ℝ} (hs : s ∈ Ioo 0 R) (ht : t ∈ Ioo 0 R) :
    s ^ (finrank ℝ E - 1) * ∫ θ : sphere (0 : E) 1, ⟪V (c + s • (θ : E)), θ⟫ ∂μ.toSphere =
      t ^ (finrank ℝ E - 1) * ∫ θ : sphere (0 : E) 1, ⟪V (c + t • (θ : E)), θ⟫ ∂μ.toSphere := by
  wlog hst : s ≤ t generalizing s t
  · exact (this ht hs (le_of_not_ge hst)).symm
  have hsub {x : E} (hx : s ≤ dist x c) (hxt : dist x c < R) : x ∈ ball c R \ {c} :=
    ⟨hxt, fun h ↦ (hs.1.trans_le hx).ne' (by rw [mem_singleton_iff.1 h, dist_self])⟩
  have h := setIntegral_ball_sdiff_closedBall_trace_fderiv (μ := μ) c hs.1.le hst
    fun x hx ↦ hV x (hsub (not_lt.1 hx.2) ((mem_closedBall.1 hx.1).trans_lt ht.2))
  rw [setIntegral_eq_zero_of_forall_eq_zero fun x (hx : x ∈ ball c t \ closedBall c s) ↦ hdiv x
    (hsub (not_le.1 hx.2).le ((mem_ball.1 hx.1).trans ht.2))] at h
  linarith

/-- The flux of the Green field `u ∇g - g ∇u`, `g = ‖x‖ ^ (2 - n)`, through the sphere of radius
`s > 0` is `(2 - n)` times the spherical integral of `u` minus `s ^ (2 - n)` times the flux of
`∇u`. -/
private theorem flux_green_eq [Nontrivial E] {u : E → ℝ} {s : ℝ} (hs : 0 < s)
    (hu : ∀ θ : sphere (0 : E) 1, ContinuousAt u (s • (θ : E)))
    (hgu : ∀ θ : sphere (0 : E) 1, ContinuousAt (∇ u) (s • (θ : E))) :
    s ^ (finrank ℝ E - 1) * ∫ θ : sphere (0 : E) 1,
      ⟪((2 - finrank ℝ E : ℝ) * u (s • (θ : E))) •
        (‖s • (θ : E)‖ ^ (-(finrank ℝ E : ℝ)) • s • (θ : E)) -
        ‖s • (θ : E)‖ ^ (2 - (finrank ℝ E : ℝ)) • ∇ u (s • (θ : E)), θ⟫ ∂μ.toSphere =
      (2 - finrank ℝ E : ℝ) * ∫ θ : sphere (0 : E) 1, u (s • (θ : E)) ∂μ.toSphere -
        s ^ (2 - (finrank ℝ E : ℝ)) * (s ^ (finrank ℝ E - 1) *
          ∫ θ : sphere (0 : E) 1, ⟪∇ u (s • (θ : E)), θ⟫ ∂μ.toSphere) := by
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
  simp only [norm_smul_of_mem_sphere hs.le, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one]
  rw [integral_sub ((i₁.const_mul _).mul_const _) (i₂.const_mul _), integral_mul_const,
    integral_const_mul, integral_const_mul]
  linear_combination (2 - finrank ℝ E : ℝ) *
    (∫ θ : sphere (0 : E) 1, u (s • (θ : E)) ∂μ.toSphere) * hs1

/-- **Spherical integrals on a punctured ball.** Let `E` have dimension `n ≠ 2`. If `u` is harmonic
on `ball 0 R \ {0}`, there are reals `α`, `β` with
`∫_{θ ∈ S} u (s θ) dμ.toSphere = α + β s ^ (2 - n)` for every `0 < s < R`, where `S` is the unit
sphere with the surface measure `μ.toSphere`. -/
theorem _root_.InnerProductSpace.HarmonicOnNhd.exists_integral_toSphere_eq_add_mul_rpow
    (hn : finrank ℝ E ≠ 2) {u : E → ℝ} {R : ℝ} (hu : HarmonicOnNhd u (ball (0 : E) R \ {0})) :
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
  have hne {x : E} (hx : x ∈ ball (0 : E) R \ {0}) : x ≠ 0 := hx.2
  have hR2 : R / 2 ∈ Ioo 0 R := ⟨half_pos hR, half_lt_self hR⟩
  -- the fluxes of `∇u` and of the Green field `u ∇g - g ∇u`, `g = ‖x‖ ^ (2 - n)`, are constant
  have hV₁ (x : E) (hx : x ∈ ball (0 : E) R \ {0}) : ContDiffAt ℝ 1 (∇ u) x :=
    (hu x hx).1.gradient_right (m := 1) le_rfl
  have e₁ {s : ℝ} (hs : s ∈ Ioo 0 R) := flux_sphere_eq_of_trace_fderiv_eq_zero (μ := μ) 0 hV₁
    (fun x hx ↦ by rw [← laplacian_eq_trace_fderiv_gradient]; exact (hu x hx).2.self_of_nhds)
    hs hR2
  have e₂ {s : ℝ} (hs : s ∈ Ioo 0 R) := flux_sphere_eq_of_trace_fderiv_eq_zero (μ := μ) 0
    (V := fun y ↦ ((2 - finrank ℝ E : ℝ) * u y) • (‖y‖ ^ (-(finrank ℝ E : ℝ)) • y) -
      ‖y‖ ^ (2 - (finrank ℝ E : ℝ)) • ∇ u y)
    (fun x hx ↦ ((contDiffAt_const.mul ((hu x hx).1.of_le one_le_two)).smul
      ((contDiffAt_norm_rpow_of_ne _ (hne hx)).smul contDiffAt_id)).sub
        ((contDiffAt_norm_rpow_of_ne _ (hne hx)).smul (hV₁ x hx)))
    (fun x hx ↦ trace_fderiv_green_eq_zero (hne hx) (hu x hx).1 (hu x hx).2.self_of_nhds) hs hR2
  simp only [zero_add] at e₁ e₂
  have hflux {s : ℝ} (hs : s ∈ Ioo 0 R) := flux_green_eq (μ := μ) hs.1
    (fun θ ↦ (hu _ (hmem hs θ)).1.continuousAt) fun θ ↦ (hV₁ _ (hmem hs θ)).continuousAt
  refine ⟨((R / 2) ^ (finrank ℝ E - 1) * ∫ θ : sphere (0 : E) 1,
        ⟪((2 - finrank ℝ E : ℝ) * u ((R / 2) • (θ : E))) •
          (‖(R / 2) • (θ : E)‖ ^ (-(finrank ℝ E : ℝ)) • (R / 2) • (θ : E)) -
          ‖(R / 2) • (θ : E)‖ ^ (2 - (finrank ℝ E : ℝ)) • ∇ u ((R / 2) • (θ : E)), θ⟫
            ∂μ.toSphere) / (2 - finrank ℝ E : ℝ),
    ((R / 2) ^ (finrank ℝ E - 1) * ∫ θ : sphere (0 : E) 1, ⟪∇ u ((R / 2) • (θ : E)), θ⟫
      ∂μ.toSphere) / (2 - finrank ℝ E : ℝ), fun s hs ↦ ?_⟩
  have h := (hflux hs).symm.trans (e₂ hs)
  rw [e₁ hs] at h
  field_simp
  linear_combination h

end TauCeti
