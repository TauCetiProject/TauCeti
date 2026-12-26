/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.PDE.Helmholtz.Kernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.GreenShell
import TauCeti.Analysis.PDE.Helmholtz.Origin
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# The Helmholtz kernel is a fundamental solution

Let `V` have dimension `d ≥ 2` and let `k > 0`. The outgoing kernel `Φ_k`
(`TauCeti.helmholtzKernel`) solves `ΔΦ_k + k²Φ_k = 0` away from the origin, and it is locally
integrable. This file proves that it is a fundamental solution of `-(Δ + k²)`:
for every complex function `φ` of class `C²` with compact support,

`∫ Φ_k(x) (Δφ(x) + k²φ(x)) dx = -φ(0)`,

that is, `(Δ + k²)Φ_k = -δ₀` in the sense of distributions
(`TauCeti.integral_helmholtzKernel_mul_helmholtz`), and with the pole moved to `y`,
`∫ Φ_k(x - y) (Δφ(x) + k²φ(x)) dx = -φ(y)`
(`TauCeti.integral_helmholtzKernel_sub_mul_helmholtz`).

## The argument

Choose `R` with the support of `φ` inside the ball `B_R`. On the shell `ε < |x| < R`, Green's
second identity (`TauCeti.setIntegral_ball_sdiff_closedBall_mul_laplacian_sub_mul_laplacian`)
and `ΔΦ_k = -k²Φ_k` turn the integral of `Φ_k (Δφ + k²φ)` into the flux
`-∫_{|x| = ε} (Φ_k ∂_r φ - φ ∂_r Φ_k) dS`; the outer sphere contributes nothing. Both `Φ_k` and
`∂_r Φ_k` are constant on spheres, and the sphere of radius `ε` has area `ε^{d-1} |S^{d-1}|`.
As `ε → 0`, the limits at the source `ε^{d-1} Φ_k → 0` and `ε^{d-1} ∂_r Φ_k → -1/|S^{d-1}|`
(`TauCeti.tendsto_helmholtzKernel_nhds_zero`) make the flux tend to `φ(0)`. The shell integrals
tend to the whole integral by dominated convergence, since `Φ_k` is locally integrable.

## References

* D. Colton, R. Kress, *Inverse Acoustic and Electromagnetic Scattering Theory*, 4th ed.,
  Springer, 2019, Section 2.1.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Section 2.2.1, Theorem 1, for the same
  argument with the Laplace kernel.
-/

public section

open Filter Topology Module Complex MeasureTheory Metric Set
open scoped Laplacian RealInnerProductSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℝ}

/-- The outward radial derivative of `Φ_k` depends only on `|x|`. -/
private theorem fderiv_helmholtzKernel_radial_eq (hk : 0 < k) {x y : V} (hx : x ≠ 0)
    (h : ‖x‖ = ‖y‖) :
    fderiv ℝ (helmholtzKernel V k) x (‖x‖⁻¹ • x) =
      fderiv ℝ (helmholtzKernel V k) y (‖y‖⁻¹ • y) := by
  have hy : y ≠ 0 := norm_ne_zero_iff.1 (h ▸ norm_ne_zero_iff.2 hx)
  have hunit {z : V} (hz : z ≠ 0) : ‖z‖⁻¹ * ⟪z, ‖z‖⁻¹ • z⟫ = 1 := by
    have := norm_ne_zero_iff.2 hz
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  rw [fderiv_helmholtzKernel_apply hk hx, fderiv_helmholtzKernel_apply hk hy, hunit hx, hunit hy, h]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- On the sphere of radius `ε > 0`, `Φ_k` and `∂_r Φ_k` are constant, so the flux
`∫_{|x| = ε} (Φ_k ∂_r φ - φ ∂_r Φ_k) dS` is `ε^{d-1}` times these constants paired with the
sphere means of `∂_θ φ(εθ)` and `φ(εθ)`, read at the point `εθ₀` of the sphere. -/
private theorem integral_sphere_flux_eq (hk : 0 < k) {φ : V → ℂ} (hφ : ContDiff ℝ 1 φ)
    {θ₀ : V} (hθ₀ : ‖θ₀‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∫ x in sphere (0 : V) ε, (helmholtzKernel V k x * fderiv ℝ φ x (‖x‖⁻¹ • x) -
        φ x * fderiv ℝ (helmholtzKernel V k) x (‖x‖⁻¹ • x)) ∂μHE[finrank ℝ V - 1] =
      (‖ε • θ₀‖ : ℂ) ^ (finrank ℝ V - 1) * helmholtzKernel V k (ε • θ₀) *
          ∫ θ : sphere (0 : V) 1, fderiv ℝ φ (ε • (θ : V)) θ ∂(volume : Measure V).toSphere -
        (‖ε • θ₀‖ : ℂ) ^ (finrank ℝ V - 1) *
          fderiv ℝ (helmholtzKernel V k) (ε • θ₀) (‖ε • θ₀‖⁻¹ • ε • θ₀) *
          ∫ θ : sphere (0 : V) 1, φ (ε • (θ : V)) ∂(volume : Measure V).toSphere := by
  have hεθ₀ : ‖ε • θ₀‖ = ε := by rw [norm_smul, hθ₀, mul_one, Real.norm_of_nonneg hε.le]
  have hnorm (θ : sphere (0 : V) 1) : ‖ε • (θ : V)‖ = ‖ε • θ₀‖ := by
    rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hε.le, hεθ₀]
  have hdir (θ : sphere (0 : V) 1) : ‖ε • (θ : V)‖⁻¹ • ε • (θ : V) = θ := by
    rw [hnorm, hεθ₀, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
  have hint {f : sphere (0 : V) 1 → ℂ} (hf : Continuous f) :
      Integrable f (volume : Measure V).toSphere :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  rw [setIntegral_sphere_eq_smul_integral_toSphere 0 hε]
  simp only [zero_add]
  rw [integral_congr_ae (ae_of_all _ fun θ : sphere (0 : V) 1 ↦ by
    rw [fderiv_helmholtzKernel_radial_eq hk (smul_ne_zero hε.ne' (ne_zero_of_mem_unit_sphere θ))
        (hnorm θ), hdir θ, helmholtzKernel_eq_of_norm_eq k (hnorm θ)]),
    integral_sub (hint ?_) (hint ?_), integral_const_mul, integral_mul_const]
  · simp only [hεθ₀, real_smul, ofReal_pow]
    ring
  · exact continuous_const.mul (((hφ.continuous_fderiv one_ne_zero).comp
      (continuous_const.smul continuous_subtypeVal)).clm_apply continuous_subtypeVal)
  · exact (hφ.continuous.comp (continuous_const.smul continuous_subtypeVal)).mul
      continuous_const

/-- **The flux through a small sphere.** For a `C¹` function `φ`, the flux
`∫_{|x| = ε} (Φ_k ∂_r φ - φ ∂_r Φ_k) dS` tends to `φ(0)` as `ε → 0⁺`. -/
private theorem tendsto_integral_sphere_flux (hd : 2 ≤ finrank ℝ V) (hk : 0 < k) {φ : V → ℂ}
    (hφ : ContDiff ℝ 1 φ) :
    Tendsto (fun ε ↦ ∫ x in sphere (0 : V) ε, (helmholtzKernel V k x * fderiv ℝ φ x (‖x‖⁻¹ • x) -
        φ x * fderiv ℝ (helmholtzKernel V k) x (‖x‖⁻¹ • x)) ∂μHE[finrank ℝ V - 1])
      (𝓝[>] 0) (𝓝 (φ 0)) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set σ := (volume : Measure V).toSphere
  obtain ⟨θ₀, hθ₀⟩ := exists_norm_eq V zero_le_one
  have hθ : Continuous fun p : ℝ × sphere (0 : V) 1 ↦ (p.2 : V) :=
    continuous_subtypeVal.comp continuous_snd
  have hpt : Continuous fun p : ℝ × sphere (0 : V) 1 ↦ p.1 • (p.2 : V) := continuous_fst.smul hθ
  -- The sphere means `A ε` of `∂_θ φ (εθ)` and `B ε` of `φ (εθ)` are continuous in `ε`.
  set A : ℝ → ℂ := fun ε ↦ ∫ θ : sphere (0 : V) 1, fderiv ℝ φ (ε • (θ : V)) θ ∂σ
  set B : ℝ → ℂ := fun ε ↦ ∫ θ : sphere (0 : V) 1, φ (ε • (θ : V)) ∂σ
  have hA : Continuous A := by
    simpa [Measure.restrict_univ] using continuous_parametric_integral_of_continuous (μ := σ)
      (f := fun ε (θ : sphere (0 : V) 1) ↦ fderiv ℝ φ (ε • (θ : V)) θ)
      (((hφ.continuous_fderiv one_ne_zero).comp hpt).clm_apply hθ) isCompact_univ
  have hB : Continuous B := by
    simpa [Measure.restrict_univ] using continuous_parametric_integral_of_continuous (μ := σ)
      (f := fun ε (θ : sphere (0 : V) 1) ↦ φ (ε • (θ : V))) (hφ.continuous.comp hpt) isCompact_univ
  have hcurve : Tendsto (fun ε : ℝ ↦ ε • θ₀) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous fun ε : ℝ ↦ ε • θ₀ := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact smul_ne_zero (ne_of_gt hε) (norm_ne_zero_iff.1 (by rw [hθ₀]; exact one_ne_zero))
  -- The limits at the source: `ε^{d-1} Φ_k → 0` and `ε^{d-1} ∂_r Φ_k → -1/|S^{d-1}|`.
  obtain ⟨h0, h1, -, -⟩ := tendsto_helmholtzKernel_nhds_zero hd hk
  have hlim := ((h0.comp hcurve).mul ((hA.tendsto 0).mono_left nhdsWithin_le_nhds)).sub
    ((h1.comp hcurve).mul ((hB.tendsto 0).mono_left nhdsWithin_le_nhds))
  have hS : (σ.real univ : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero, measureReal_def]
    exact ENNReal.toReal_ne_zero.2 ⟨isOpen_univ.measure_ne_zero σ
      ⟨⟨θ₀, mem_sphere_zero_iff_norm.2 hθ₀⟩, trivial⟩, measure_ne_top σ univ⟩
  have hval : 0 * A 0 - -(σ.real univ : ℂ)⁻¹ * B 0 = φ 0 := by
    simp only [B, zero_smul, integral_const, real_smul, zero_mul, zero_sub, neg_mul, neg_neg]
    field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [integral_sphere_flux_eq hk hφ hθ₀ hε, Function.comp_apply, Function.comp_apply]

/-- On the shell `ε < |x| < R` outside which `φ` vanishes, Green's second identity and
`ΔΦ_k = -k²Φ_k` turn the integral of `Φ_k (Δφ + k²φ)` into minus the flux through the inner
sphere. -/
private theorem setIntegral_shell_eq_neg_flux (hk : 0 < k) {φ : V → ℂ} (hφ : ContDiff ℝ 2 φ)
    {R ε : ℝ} (hRφ : tsupport φ ⊆ ball 0 R) (hε : ε ∈ Ioo 0 R) :
    ∫ x in ball 0 R \ closedBall 0 ε, helmholtzKernel V k x * (Δ φ x + (k : ℂ) ^ 2 * φ x) =
      -∫ x in sphere (0 : V) ε, (helmholtzKernel V k x * fderiv ℝ φ x (‖x‖⁻¹ • x) -
        φ x * fderiv ℝ (helmholtzKernel V k) x (‖x‖⁻¹ • x)) ∂μHE[finrank ℝ V - 1] := by
  have hne {x : V} (hx : x ∉ ball 0 ε) : x ≠ 0 := by
    rintro rfl
    exact hx (mem_ball_self hε.1)
  have h := setIntegral_ball_sdiff_closedBall_mul_laplacian_sub_mul_laplacian (c := (0 : V))
    hε.1.le hε.2.le (fun x hx ↦ contDiffAt_helmholtzKernel hk (hne hx.2))
    fun x _ ↦ hφ.contDiffAt
  simp only [sub_zero] at h
  -- The outer sphere lies outside the support of `φ`.
  rw [setIntegral_eq_zero_of_forall_eq_zero (t := sphere (0 : V) R) fun x hx ↦ by
    have hx' : x ∉ tsupport φ := fun h' ↦ (mem_ball.1 (hRφ h')).ne (mem_sphere.1 hx)
    simp [image_eq_zero_of_notMem_tsupport hx', fderiv_of_notMem_tsupport ℝ hx'],
    zero_sub] at h
  rw [← h]
  refine setIntegral_congr_fun (measurableSet_ball.diff measurableSet_closedBall) fun x hx ↦ ?_
  simp only [laplacian_helmholtzKernel hk (hne fun h' ↦ hx.2 (ball_subset_closedBall h'))]
  ring

/-- **The Helmholtz kernel is a fundamental solution of `-(Δ + k²)`.** Let `V` have dimension
`d ≥ 2` and let `k > 0`. For every complex function `φ` of class `C²` with compact support,
`∫ Φ_k(x) (Δφ(x) + k²φ(x)) dx = -φ(0)`; that is, `(Δ + k²)Φ_k = -δ₀` in the sense of
distributions. -/
theorem integral_helmholtzKernel_mul_helmholtz (hd : 2 ≤ finrank ℝ V) (hk : 0 < k) {φ : V → ℂ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∫ x, helmholtzKernel V k x * (Δ φ x + (k : ℂ) ^ 2 * φ x) = -φ 0 := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set F : V → ℂ := fun x ↦ helmholtzKernel V k x * (Δ φ x + (k : ℂ) ^ 2 * φ x)
  obtain ⟨-, -, hloc, -⟩ := tendsto_helmholtzKernel_nhds_zero hd hk
  have hF : Integrable F :=
    hloc.integrable_smul_right_of_hasCompactSupport (g := fun x ↦ Δ φ x + (k : ℂ) ^ 2 * φ x)
      (hφ.continuous_laplacian.add (continuous_const.mul hφ.continuous))
      (hc.laplacian.add hc.mul_left)
  have hF0 (x : V) (hx : x ∉ tsupport φ) : F x = 0 := by
    simp [F, laplacian_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨R, hR, hRφ⟩ := hc.isCompact.isBounded.subset_ball_lt 0 0
  have hshell (ε : ℝ) : MeasurableSet (ball (0 : V) R \ closedBall 0 ε) :=
    measurableSet_ball.diff measurableSet_closedBall
  -- The shell integrals tend to the whole integral, by dominated convergence.
  have hlim : Tendsto (fun ε ↦ ∫ x in ball 0 R \ closedBall 0 ε, F x) (𝓝[>] 0)
      (𝓝 (∫ x, F x)) := by
    simp_rw [← integral_indicator (hshell _)]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖F x‖)
      (Eventually.of_forall fun ε ↦ hF.aestronglyMeasurable.indicator (hshell ε))
      (Eventually.of_forall fun ε ↦ ae_of_all _ fun x ↦ norm_indicator_le_norm_self _ _)
      hF.norm ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : V))] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.2 hx)] with ε hε
    by_cases hxR : x ∈ ball (0 : V) R
    · rw [indicator_of_mem (mem_sdiff_of_mem hxR (by simpa using hε.2))]
    · rw [indicator_of_notMem fun h : x ∈ ball (0 : V) R \ closedBall 0 ε ↦ hxR h.1,
        hF0 x fun h ↦ hxR (hRφ h)]
  refine tendsto_nhds_unique hlim ((tendsto_integral_sphere_flux hd hk
    (hφ.of_le one_le_two)).neg.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
  exact (setIntegral_shell_eq_neg_flux hk hφ hRφ hε).symm

/-- **The Helmholtz kernel with pole `y` is a fundamental solution of `-(Δ + k²)`.** Let `V`
have dimension `d ≥ 2` and let `k > 0`. For every complex function `φ` of class `C²` with compact
support, `∫ Φ_k(x - y) (Δφ(x) + k²φ(x)) dx = -φ(y)`. -/
theorem integral_helmholtzKernel_sub_mul_helmholtz (hd : 2 ≤ finrank ℝ V) (hk : 0 < k)
    {φ : V → ℂ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (y : V) :
    ∫ x, helmholtzKernel V k (x - y) * (Δ φ x + (k : ℂ) ^ 2 * φ x) = -φ y := by
  have h := integral_helmholtzKernel_mul_helmholtz hd hk (φ := fun x ↦ φ (x + y))
    (hφ.comp (contDiff_id.add contDiff_const)) (hc.comp_homeomorph (Homeomorph.addRight y))
  rw [laplacian_comp_add_right, zero_add] at h
  rw [← h, ← integral_add_right_eq_self _ y]
  simp

end TauCeti
