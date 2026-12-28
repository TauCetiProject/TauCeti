/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.PDE.Helmholtz.Kernel
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.GreenShell
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Analysis.PDE.Helmholtz.Origin
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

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
(`TauCeti.integral_helmholtzKernel_sub_mul_helmholtz`). Along the way,
`TauCeti.setIntegral_ball_sdiff_closedBall_helmholtzKernel_sub_mul_helmholtz` is Green's second
identity for `Φ_k(· − x)` on a shell not containing the pole `x`.

## The argument

Choose `R` with the support of `φ` inside the ball `B_R`. On the shell `ε < |x| < R`, Green's
second identity (`TauCeti.setIntegral_ball_sdiff_closedBall_mul_laplacian_sub_mul_laplacian`)
and `ΔΦ_k = -k²Φ_k` turn the integral of `Φ_k (Δφ + k²φ)` into minus the flux
`∫_{|x| = ε} (Φ_k ∂_r φ - φ ∂_r Φ_k) dS`; the outer sphere contributes nothing. Both `Φ_k` and
`∂_r Φ_k` are constant on spheres, and the sphere of radius `ε` has area `ε^{d-1} |S^{d-1}|`.
As `ε → 0`, the limits at the source `ε^{d-1} Φ_k → 0` and `ε^{d-1} ∂_r Φ_k → -1/|S^{d-1}|`
(`TauCeti.tendsto_helmholtzKernel_nhds_zero`) make the flux tend to `φ(0)`, so the shell integrals
tend to `-φ(0)`. They also tend to the whole integral, by dominated convergence, since `Φ_k` is
locally integrable.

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

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- On the sphere of radius `ε > 0`, `Φ_k` and `∂_r Φ_k` are constant, so the flux
`∫_{|x| = ε} (Φ_k ∂_r φ - φ ∂_r Φ_k) dS` is `ε^{d-1}` times these constants paired with the
integrals of `∂_θ φ(εθ)` and `φ(εθ)` over the unit sphere (against `volume.toSphere`), read at the
point `εθ₀` of the sphere. -/
private theorem integral_sphere_flux_eq {φ : V → ℂ} (hφ : ContDiff ℝ 1 φ)
    {θ₀ : V} (hθ₀ : ‖θ₀‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∫ x in sphere (0 : V) ε, (helmholtzKernel V k x * fderiv ℝ φ x (‖x‖⁻¹ • x) -
        φ x * fderiv ℝ (helmholtzKernel V k) x (‖x‖⁻¹ • x)) ∂μHE[finrank ℝ V - 1] =
      (‖ε • θ₀‖ : ℂ) ^ (finrank ℝ V - 1) * helmholtzKernel V k (ε • θ₀) *
          ∫ θ : sphere (0 : V) 1, fderiv ℝ φ (ε • (θ : V)) θ ∂(volume : Measure V).toSphere -
        (‖ε • θ₀‖ : ℂ) ^ (finrank ℝ V - 1) *
          fderiv ℝ (helmholtzKernel V k) (ε • θ₀) (‖ε • θ₀‖⁻¹ • ε • θ₀) *
          ∫ θ : sphere (0 : V) 1, φ (ε • (θ : V)) ∂(volume : Measure V).toSphere := by
  have hεθ₀ : ‖ε • θ₀‖ = ε :=
    norm_smul_of_mem_sphere hε.le ⟨θ₀, mem_sphere_zero_iff_norm.2 hθ₀⟩
  have hnorm (θ : sphere (0 : V) 1) : ‖ε • (θ : V)‖ = ‖ε • θ₀‖ :=
    (norm_smul_of_mem_sphere hε.le θ).trans hεθ₀.symm
  have hdir (θ : sphere (0 : V) 1) : ‖ε • (θ : V)‖⁻¹ • ε • (θ : V) = θ := by
    rw [hnorm, hεθ₀, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
  have hint {f : sphere (0 : V) 1 → ℂ} (hf : Continuous f) :
      Integrable f (volume : Measure V).toSphere :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  rw [setIntegral_sphere_eq_smul_integral_toSphere 0 hε]
  simp only [zero_add]
  rw [integral_congr_ae (ae_of_all _ fun θ : sphere (0 : V) 1 ↦ by
    rw [fderiv_helmholtzKernel_inv_norm_smul_eq_of_norm_eq k (hnorm θ), hdir θ,
      helmholtzKernel_eq_of_norm_eq k (hnorm θ)]),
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
  -- The integrals `A ε` of `∂_θ φ (εθ)` and `B ε` of `φ (εθ)` over the unit sphere (against
  -- `volume.toSphere`) are continuous in `ε`.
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
  have hS : (σ.real univ : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (volume : Measure V).toSphere_real_univ_pos.ne'
  have hval : 0 * A 0 - -(σ.real univ : ℂ)⁻¹ * B 0 = φ 0 := by
    simp only [B, zero_smul, integral_const, real_smul, zero_mul, zero_sub, neg_mul, neg_neg]
    field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [integral_sphere_flux_eq hφ hθ₀ hε, Function.comp_apply, Function.comp_apply]

/-- **Green's second identity for the kernel on a shell.** Let `k > 0`, and let `φ` be `C²` on a
closed shell `s₁ ≤ |y| ≤ s₂` that does not contain the pole `x`. Then the integral of
`Φ_k(· − x) (Δφ + k²φ)` over the open shell is the flux
`∫_{|y| = s} (Φ_k(· − x) ∂_r φ − φ ∂_r Φ_k(· − x)) dS` through the outer sphere minus that through
the inner sphere. -/
theorem setIntegral_ball_sdiff_closedBall_helmholtzKernel_sub_mul_helmholtz (hk : 0 < k) {x : V}
    {φ : V → ℂ} {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂)
    (hx : x ∉ closedBall (0 : V) s₂ \ ball 0 s₁)
    (hφ : ∀ y ∈ closedBall (0 : V) s₂ \ ball 0 s₁, ContDiffAt ℝ 2 φ y) :
    ∫ y in ball (0 : V) s₂ \ closedBall 0 s₁,
        helmholtzKernel V k (y - x) * (Δ φ y + (k : ℂ) ^ 2 * φ y) =
      (∫ y in sphere (0 : V) s₂, (helmholtzKernel V k (y - x) * fderiv ℝ φ y (‖y‖⁻¹ • y) -
        φ y * fderiv ℝ (fun z ↦ helmholtzKernel V k (z - x)) y (‖y‖⁻¹ • y))
          ∂μHE[finrank ℝ V - 1]) -
      ∫ y in sphere (0 : V) s₁, (helmholtzKernel V k (y - x) * fderiv ℝ φ y (‖y‖⁻¹ • y) -
        φ y * fderiv ℝ (fun z ↦ helmholtzKernel V k (z - x)) y (‖y‖⁻¹ • y))
          ∂μHE[finrank ℝ V - 1] := by
  have hK := isHelmholtzOn_helmholtzKernel_sub hk x
  have hne {y : V} (hy : y ∈ closedBall (0 : V) s₂ \ ball 0 s₁) : y ≠ x :=
    fun h ↦ hx (h ▸ hy)
  have h := setIntegral_ball_sdiff_closedBall_mul_laplacian_sub_mul_laplacian (c := (0 : V))
    (u := fun y ↦ helmholtzKernel V k (y - x)) (w := φ) hs₁ hs
    (fun y hy ↦ hK.contDiffAt isOpen_compl_singleton (hne hy)) hφ
  simp only [sub_zero] at h
  rw [← h]
  refine setIntegral_congr_fun (measurableSet_ball.diff measurableSet_closedBall) fun y hy ↦ ?_
  have hy' : y ≠ x := hne ⟨ball_subset_closedBall hy.1, fun h' ↦ hy.2 (ball_subset_closedBall h')⟩
  simp only [hK.laplacian y hy']
  ring

/-- If `φ` is supported in the ball of radius `R` and `0 < ε < R`, the integral of
`Φ_k (Δφ + k²φ)` over the shell `ε < |x| < R` is minus the flux
`∫_{|x| = ε} (Φ_k ∂_r φ - φ ∂_r Φ_k) dS` through the inner sphere. -/
private theorem setIntegral_shell_eq_neg_flux (hk : 0 < k) {φ : V → ℂ} (hφ : ContDiff ℝ 2 φ)
    {R ε : ℝ} (hRφ : tsupport φ ⊆ ball 0 R) (hε : ε ∈ Ioo 0 R) :
    ∫ x in ball 0 R \ closedBall 0 ε, helmholtzKernel V k x * (Δ φ x + (k : ℂ) ^ 2 * φ x) =
      -∫ x in sphere (0 : V) ε, (helmholtzKernel V k x * fderiv ℝ φ x (‖x‖⁻¹ • x) -
        φ x * fderiv ℝ (helmholtzKernel V k) x (‖x‖⁻¹ • x)) ∂μHE[finrank ℝ V - 1] := by
  have h := setIntegral_ball_sdiff_closedBall_helmholtzKernel_sub_mul_helmholtz (x := 0) hk
    hε.1.le hε.2.le (fun h ↦ h.2 (mem_ball_self hε.1)) fun x _ ↦ hφ.contDiffAt
  simp only [sub_zero] at h
  -- The outer sphere lies outside the support of `φ`.
  rw [h, setIntegral_eq_zero_of_forall_eq_zero (t := sphere (0 : V) R) fun x hx ↦ by
    have hx' : x ∉ tsupport φ := fun h' ↦ (mem_ball.1 (hRφ h')).ne (mem_sphere.1 hx)
    simp [image_eq_zero_of_notMem_tsupport hx', fderiv_of_notMem_tsupport ℝ hx'], zero_sub]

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
  -- The shell integrals tend to the whole integral, since `F` vanishes off `ball 0 R`.
  have hlim : Tendsto (fun ε ↦ ∫ x in ball 0 R \ closedBall 0 ε, F x) (𝓝[>] 0)
      (𝓝 (∫ x, F x)) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      fun x hx ↦ hF0 x fun h ↦ hx (hRφ h)]
    exact hF.integrableOn.tendsto_integral_sdiff_closedBall_nhdsGT (measure_singleton _)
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
