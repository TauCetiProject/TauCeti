/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.GreenFunction.Ball
public import TauCeti.Analysis.PDE.GreenFunction.Disk
public import Mathlib.Analysis.Distribution.TestFunction
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution

/-!
# Distributional Laplacian of the Green kernels of the unit ball and of a disc

For a pole in the closed unit ball, the Green kernel is the Newtonian fundamental solution
minus a correction harmonic throughout the ball. Thus its distributional negative Laplacian
is the Dirac mass at the pole (`TauCeti.integral_laplacian_mul_ballGreenKernel`). This is the
interior equation for the Dirichlet Green function; its zero boundary values are proved with the
kernel construction.

The same holds for the Green kernel `TauCeti.planarGreenKernelDisk c ρ` of the planar disc
`ball c ρ` with its pole `w` in the disc: it is `Φ(· - w) + (2π)⁻¹ log ρ` plus a function
harmonic in the disc, where `Φ = TauCeti.planarNewtonianKernel`, so
`∫ G(w, a) Δφ(a) da = -φ(w)` for every test function `φ` on the disc
(`TauCeti.integral_planarGreenKernelDisk_mul_laplacian`).

This weak Green equation characterizes the kernel's interior response to a point source;
see Evans, *Partial Differential Equations*, Section 2.2.
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped Distributions RealInnerProductSpace

variable {n : ℕ}

/-- For `n = 1` or `n ≥ 3`, the unit-ball Green kernel has distributional negative Laplacian
equal to a Dirac mass at its pole. The test function is supported strictly inside the ball, so no
boundary term appears. -/
@[simp]
theorem integral_laplacian_mul_ballGreenKernel (hn : n ≠ 2) (hn0 : n ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 1)
    (φ : 𝓓((⟨ball 0 1, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    ∫ y, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y * ballGreenKernel n x y =
      -(φ : EuclideanSpace ℝ (Fin n) → ℝ) x := by
  let ψ := LineDeriv.laplacianCLM ℝ (EuclideanSpace ℝ (Fin n)) _ φ
  have hψ : ∀ y, (ψ : EuclideanSpace ℝ (Fin n) → ℝ) y = Δ (φ : _ → ℝ) y :=
    fun y => TestFunction.laplacianCLM_apply φ y
  have hc : LocallyIntegrableOn (ballGreenCorrector n x)
      (⟨ball 0 1, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n))) volume :=
    (harmonicOnNhd_ballGreenCorrector hx).contDiffOn.continuousOn.locallyIntegrableOn
      (⟨ball 0 1, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n))).isOpen.measurableSet
  have hcint : Integrable (fun y => Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y *
      ballGreenCorrector n x y) volume := by
    simpa only [← hψ, smul_eq_mul] using ψ.integrable_smul hc
  have hni : Integrable (fun y => Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y *
      newtonianKernel n (y - x)) volume := by
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y => Δ (φ : _ → ℝ) (y + x)
    have hgcont : Continuous g := by
      have hψcont : Continuous (ψ : EuclideanSpace ℝ (Fin n) → ℝ) := ψ.contDiff.continuous
      have hgeq : g = (ψ : EuclideanSpace ℝ (Fin n) → ℝ) ∘ (fun y => y + x) :=
        funext fun y => (hψ (y + x)).symm
      rw [hgeq]
      exact hψcont.comp (continuous_id.add continuous_const)
    have hgcpt : HasCompactSupport g := by
      have hψcpt : HasCompactSupport (ψ : EuclideanSpace ℝ (Fin n) → ℝ) := ψ.hasCompactSupport
      have hgeq : g = (ψ : EuclideanSpace ℝ (Fin n) → ℝ) ∘ (Homeomorph.addRight x) :=
        funext fun y => (hψ (y + x)).symm
      rw [hgeq]
      exact hψcpt.comp_homeomorph (Homeomorph.addRight x)
    have hgi : Integrable (fun y => newtonianKernel n y * g y) volume :=
      (locallyIntegrable_newtonianKernel n).integrable_smul_right_of_hasCompactSupport
        hgcont hgcpt
    have hgi' : Integrable (fun y => newtonianKernel n (y - x) * g (y - x)) volume :=
      hgi.comp_sub_right x
    simpa only [g, sub_add_cancel, mul_comm] using hgi'
  have hcorrector : ∫ y, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y *
      ballGreenCorrector n x y = 0 := by
    simpa only [smul_eq_mul] using
      (harmonicOnNhd_ballGreenCorrector hx).integral_laplacian_smul_eq_zero (μ := volume) φ
  simp_rw [ballGreenKernel_def, mul_sub]
  rw [integral_sub hni hcint, hcorrector, sub_zero]
  exact integral_laplacian_mul_newtonianKernel_sub hn hn0 (φ.contDiff.of_le (by norm_num))
    φ.hasCompactSupport x

/-- **The Green kernel inverts the Laplacian against test functions.** For a test function `φ`
supported in the disc and a pole `w` in the disc, `∫ G(w, a) Δφ(a) da = -φ(w)`: the
distributional Laplacian of `G(w, ·)` in the disc is `-δ_w`. -/
theorem integral_planarGreenKernelDisk_mul_laplacian {c : ℂ} {ρ : ℝ} {Ω : Opens ℂ}
    (hΩ : (Ω : Set ℂ) ⊆ ball c ρ) (φ : 𝓓(Ω, ℝ)) {w : ℂ} (hw : w ∈ ball c ρ) :
    ∫ a, planarGreenKernelDisk c ρ w a * Δ (φ : ℂ → ℝ) a = -(φ : ℂ → ℝ) w := by
  have hρ : 0 < ρ := pos_of_mem_ball hw
  have hφ : ContDiff ℝ 2 (φ : ℂ → ℝ) := φ.contDiff.of_le (by simp)
  have hw' : ‖w - c‖ < ρ := mem_ball_iff_norm.1 hw
  -- The regular part `H = G(w, ·) - Φ(ρ⁻¹ • (· - w))` of the kernel is harmonic in the disc.
  set H : ℂ → ℝ := fun a ↦ planarGreenKernelDisk c ρ w a - planarNewtonianKernel (ρ⁻¹ • (a - w))
  have hH : HarmonicOnNhd H Ω := fun a ha ↦
    harmonicAt_planarGreenKernelDisk_sub_newtonianKernel hρ hw' (mem_ball_iff_norm.1 (hΩ ha))
  have hHi : Integrable fun a ↦ Δ (φ : ℂ → ℝ) a • H a :=
    φ.integrable_laplacian_smul le_top
      (hH.contDiffOn.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet)
  have hNi := integrable_laplacian_mul_planarNewtonianKernel_sub hφ φ.hasCompactSupport w
  have hΔi : Integrable (Δ (φ : ℂ → ℝ)) :=
    hφ.continuous_laplacian.integrable_of_hasCompactSupport φ.hasCompactSupport.laplacian
  -- Off the pole, `Φ(ρ⁻¹ • (a - w)) = Φ(a - w) + (2π)⁻¹ log ρ`.
  have hsplit : (fun a ↦ planarGreenKernelDisk c ρ w a * Δ (φ : ℂ → ℝ) a) =ᵐ[volume]
      fun a ↦ Δ (φ : ℂ → ℝ) a • H a + (Δ (φ : ℂ → ℝ) a * planarNewtonianKernel (a - w) +
        (2 * Real.pi)⁻¹ * Real.log ρ * Δ (φ : ℂ → ℝ) a) := by
    filter_upwards [volume.ae_ne w] with a ha
    simp only [H, smul_eq_mul,
      planarNewtonianKernel_smul (inv_ne_zero hρ.ne') (sub_ne_zero.2 ha), Real.log_inv]
    ring
  have hNΔi : Integrable fun a ↦ Δ (φ : ℂ → ℝ) a * planarNewtonianKernel (a - w) +
      (2 * Real.pi)⁻¹ * Real.log ρ * Δ (φ : ℂ → ℝ) a := hNi.add (hΔi.const_mul _)
  rw [integral_congr_ae hsplit, integral_add hHi hNΔi,
    hH.integral_laplacian_smul_eq_zero φ, integral_add hNi (hΔi.const_mul _), integral_const_mul,
    integral_laplacian_mul_planarNewtonianKernel_sub hφ φ.hasCompactSupport w,
    integral_laplacian_eq_zero_of_hasCompactSupport hφ φ.hasCompactSupport]
  ring

end TauCeti

end
