/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.TransmissionLimit
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Boundary.Function
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Boundary.Uniqueness
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Boundary transmission for square-integrable Dirac scattering

The reciprocal transmission is bounded and holomorphic. Boundary uniqueness shows that its
nontangential limits are nonzero almost everywhere. Inverting these limits gives the transmission
boundary values.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §5.
-/

public noncomputable section

open Complex MeasureTheory Set Filter
open UpperHalfPlane (upperHalfPlaneSet)
open scoped Topology

namespace TauCeti

variable {q : ℝ → ℂ}

/-- The boundary transmission is the reciprocal of the boundary value of reciprocal transmission. -/
def diracScatteringABoundary (q : ℝ → ℂ) (x : ℝ) : ℂ :=
  (upperHalfPlaneBoundaryFun (fun z ↦ (diracScatteringALimit q z)⁻¹) x)⁻¹

/-- The boundary transmission is obtained by inverting the trace of the reciprocal. -/
theorem diracScatteringABoundary_def (q : ℝ → ℂ) (x : ℝ) :
    diracScatteringABoundary q x =
      (upperHalfPlaneBoundaryFun (fun z ↦ (diracScatteringALimit q z)⁻¹) x)⁻¹ := by
  rw [diracScatteringABoundary]

/-- Boundary transmission for the zero potential is one. -/
@[simp]
theorem diracScatteringABoundary_zero_potential (x : ℝ) :
    diracScatteringABoundary 0 x = 1 := by
  simp only [diracScatteringABoundary_def, diracScatteringALimit_zero_potential, inv_one,
    upperHalfPlaneBoundaryFun_const]

/-- For a potential square-integrable on the positive half-line, reciprocal transmission is
holomorphic on the upper half-plane. -/
theorem differentiableOn_inv_diracScatteringALimit (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    DifferentiableOn ℂ (fun z ↦ (diracScatteringALimit q z)⁻¹) upperHalfPlaneSet :=
  (differentiableOn_diracScatteringALimit hq).inv fun z _ ↦ diracScatteringALimit_ne_zero q z

/-- For a potential square-integrable on the positive half-line, reciprocal transmission has norm
at most one on the upper half-plane. -/
theorem norm_inv_diracScatteringALimit_le_one (hq : MemLp q 2 (volume.restrict (Ici 0)))
    (z : ℂ) (hz : z ∈ upperHalfPlaneSet) : ‖(diracScatteringALimit q z)⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  have hzim : 0 < z.im := hz
  exact inv_le_one_of_one_le₀ (one_le_norm_diracScatteringALimit (hq.locallyIntegrableOn one_le_two)
    (integrableOn_mul_diracScatteringRiccati hq hzim) hzim.le)

private theorem ae_reciprocalTransmissionBoundary_ne_zero
    (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    ∀ᵐ x : ℝ, upperHalfPlaneBoundaryFun (fun z ↦ (diracScatteringALimit q z)⁻¹) x ≠ 0 := by
  exact ae_upperHalfPlaneBoundaryFun_ne_zero (differentiableOn_inv_diracScatteringALimit hq)
    (norm_inv_diracScatteringALimit_le_one hq)
    ⟨I, by simp, inv_ne_zero (diracScatteringALimit_ne_zero q I)⟩

/-- For a potential square-integrable on the positive half-line, for almost every `x` the boundary
transmission at `x` is nonzero and is the limit of the transmission through every nontangential
cone at `x`. -/
theorem ae_tendsto_diracScatteringABoundary (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    ∀ᵐ x : ℝ, diracScatteringABoundary q x ≠ 0 ∧
      ∀ α : ℝ, 0 < α → Tendsto (diracScatteringALimit q) (nontangentialFilter α x)
        (𝓝 (diracScatteringABoundary q x)) := by
  filter_upwards [ae_reciprocalTransmissionBoundary_ne_zero hq,
    ae_tendsto_nontangentialFilter_upperHalfPlaneBoundaryFun
      (differentiableOn_inv_diracScatteringALimit hq)
      (norm_inv_diracScatteringALimit_le_one hq)] with x hx ht
  refine ⟨inv_ne_zero hx, fun α _ ↦ ?_⟩
  simpa only [diracScatteringABoundary, inv_inv] using (ht α).inv₀ hx

/-- Boundary transmission is almost everywhere measurable. -/
theorem aemeasurable_diracScatteringABoundary (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    AEMeasurable (diracScatteringABoundary q) := by
  have h := aestronglyMeasurable_upperHalfPlaneBoundaryFun
    (differentiableOn_inv_diracScatteringALimit hq) (norm_inv_diracScatteringALimit_le_one hq)
  unfold diracScatteringABoundary
  exact measurable_inv.comp_aemeasurable h.aemeasurable

end TauCeti
