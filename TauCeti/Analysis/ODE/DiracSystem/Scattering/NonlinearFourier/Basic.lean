/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Reflection.Integrable
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Boundary.Function

/-!
# The boundary function of the non-linear Fourier transform

For a potential `q` square-integrable on `[0, ∞)`, the non-linear Fourier transform `q^` is the
infinite-time reflection coefficient `ρ(∞, ·) = TauCeti.diracScatteringRhoLimit q`, holomorphic on
the upper half-plane `ℂ₊` with `|q^| ≤ 1` there. Its **boundary function**
`q^* = TauCeti.diracNonlinearFourierBoundary q` is the nontangential boundary function of `q^` on
`ℝ` (`TauCeti.upperHalfPlaneBoundaryFun`). By Fatou's theorem for bounded holomorphic functions,

* `q^ → q^*(x)` nontangentially through cones of every aperture for almost every `x`
  (`TauCeti.ae_tendsto_nontangentialFilter_diracNonlinearFourierBoundary`);
* `|q^*| ≤ 1` almost everywhere and `q^ = P[q^*]` on `ℂ₊`.

For a truncated potential, vanishing almost everywhere after a time `T ≥ 0`, the transform
`q^ = ρ(T, ·)` extends continuously to the closed half-plane, and its boundary function is
`x ↦ b(T, x) / a(T, x)` (`TauCeti.diracNonlinearFourierBoundary_eq_of_ae_eq_zero`). For a potential
integrable on `[0, ∞)`, `q^*` is the restriction of `q^` to `ℝ`, it is the uniform limit on `ℝ` of
the reflection ratios `ρ(t, ·)`, and it tends to zero at infinity.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793.
-/

public section

noncomputable section

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

variable {q : ℝ → ℂ}

/-- The **boundary function** `q^*` of the non-linear Fourier transform `q^ = ρ(∞, ·)` of a
potential `q`: the nontangential boundary function on `ℝ` of `TauCeti.diracScatteringRhoLimit q`. -/
def diracNonlinearFourierBoundary (q : ℝ → ℂ) (x : ℝ) : ℂ :=
  upperHalfPlaneBoundaryFun (diracScatteringRhoLimit q) x

/-- The defining formula of `TauCeti.diracNonlinearFourierBoundary`. -/
theorem diracNonlinearFourierBoundary_def (q : ℝ → ℂ) (x : ℝ) :
    diracNonlinearFourierBoundary q x = upperHalfPlaneBoundaryFun (diracScatteringRhoLimit q) x :=
  (rfl)

/-- The zero potential has zero non-linear Fourier transform on the boundary. -/
@[simp]
theorem diracNonlinearFourierBoundary_zero_potential (x : ℝ) :
    diracNonlinearFourierBoundary 0 x = 0 := by
  have h : diracScatteringRhoLimit (0 : ℝ → ℂ) = fun _ ↦ 0 :=
    funext diracScatteringRhoLimit_zero_potential
  rw [diracNonlinearFourierBoundary_def, h, upperHalfPlaneBoundaryFun_const]

/-- If the non-linear Fourier transforms of two potentials agree on the upper half-plane, then so do
their boundary functions on `ℝ`. -/
theorem diracNonlinearFourierBoundary_eq_of_eqOn {p : ℝ → ℂ}
    (h : EqOn (diracScatteringRhoLimit q) (diracScatteringRhoLimit p) upperHalfPlaneSet) :
    diracNonlinearFourierBoundary q = diracNonlinearFourierBoundary p := by
  ext x
  rw [diracNonlinearFourierBoundary_def, diracNonlinearFourierBoundary_def,
    upperHalfPlaneBoundaryFun_congr h]

/-- The boundary function of the non-linear Fourier transform depends only on the
almost-everywhere class of the potential on the positive half-line. -/
theorem diracNonlinearFourierBoundary_congr_ae {p : ℝ → ℂ}
    (he : q =ᵐ[volume.restrict (Ici 0)] p) (x : ℝ) :
    diracNonlinearFourierBoundary q x = diracNonlinearFourierBoundary p x :=
  congrFun (diracNonlinearFourierBoundary_eq_of_eqOn fun z _ ↦
    diracScatteringRhoLimit_congr_ae he z) x

section SquareIntegrable

variable (hq : MemLp q 2 (volume.restrict (Ici 0)))
include hq

/-- The non-linear Fourier transform of a square-integrable potential is bounded by one on `ℂ₊`,
in the form used by the boundary-function API. -/
private theorem norm_diracScatteringRhoLimit_le_one' :
    ∀ z ∈ upperHalfPlaneSet, ‖diracScatteringRhoLimit q z‖ ≤ 1 :=
  fun _ hz ↦ norm_diracScatteringRhoLimit_le_one hq hz

/-- **Boundary values of the non-linear Fourier transform.** For a square-integrable potential,
`q^ → q^*(x)` nontangentially, through cones of every aperture, for almost every `x`. -/
theorem ae_tendsto_nontangentialFilter_diracNonlinearFourierBoundary :
    ∀ᵐ x, ∀ α : ℝ, Tendsto (diracScatteringRhoLimit q) (nontangentialFilter α x)
      (𝓝 (diracNonlinearFourierBoundary q x)) :=
  ae_tendsto_nontangentialFilter_upperHalfPlaneBoundaryFun
    (differentiableOn_diracScatteringRhoLimit hq) (norm_diracScatteringRhoLimit_le_one' hq)

/-- For a square-integrable potential, `q^*` is almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_diracNonlinearFourierBoundary :
    AEStronglyMeasurable (diracNonlinearFourierBoundary q) :=
  aestronglyMeasurable_upperHalfPlaneBoundaryFun (differentiableOn_diracScatteringRhoLimit hq)
    (norm_diracScatteringRhoLimit_le_one' hq)

/-- For a square-integrable potential, `|q^*| ≤ 1` almost everywhere. -/
theorem ae_norm_diracNonlinearFourierBoundary_le_one :
    ∀ᵐ x, ‖diracNonlinearFourierBoundary q x‖ ≤ 1 :=
  ae_norm_upperHalfPlaneBoundaryFun_le (differentiableOn_diracScatteringRhoLimit hq)
    (norm_diracScatteringRhoLimit_le_one' hq)

/-- For a square-integrable potential, `q^* ∈ L^∞(ℝ)`. -/
theorem memLp_top_diracNonlinearFourierBoundary :
    MemLp (diracNonlinearFourierBoundary q) ⊤ :=
  memLp_top_upperHalfPlaneBoundaryFun (differentiableOn_diracScatteringRhoLimit hq)
    (norm_diracScatteringRhoLimit_le_one' hq)

/-- For a square-integrable potential, `q^*` is integrable for the Poisson measure
`dx / (1 + x ^ 2)`. -/
theorem integrable_upperHalfPlanePoissonMeasure_diracNonlinearFourierBoundary :
    Integrable (diracNonlinearFourierBoundary q) upperHalfPlanePoissonMeasure :=
  integrable_upperHalfPlanePoissonMeasure_upperHalfPlaneBoundaryFun
    (differentiableOn_diracScatteringRhoLimit hq) (norm_diracScatteringRhoLimit_le_one' hq)

/-- For a square-integrable potential, the non-linear Fourier transform is the Poisson integral
of its boundary function on `ℂ₊`. -/
theorem diracScatteringRhoLimit_eq_upperHalfPlanePoissonIntegralFun {z : ℂ} (hz : 0 < z.im) :
    diracScatteringRhoLimit q z =
      upperHalfPlanePoissonIntegralFun (diracNonlinearFourierBoundary q) z :=
  eq_upperHalfPlanePoissonIntegralFun_upperHalfPlaneBoundaryFun
    (differentiableOn_diracScatteringRhoLimit hq) (norm_diracScatteringRhoLimit_le_one' hq) hz

end SquareIntegrable

/-- **Truncations.** If `q` is integrable on `[0, T]` and vanishes almost everywhere after
`T ≥ 0`, then the boundary function of `q^` is `x ↦ b(T, x) / a(T, x)`. -/
theorem diracNonlinearFourierBoundary_eq_of_ae_eq_zero {T : ℝ} (hq : IntegrableOn q (Icc 0 T))
    (hT : 0 ≤ T) (h0 : ∀ᵐ u ∂volume.restrict (Ioi T), q u = 0) (x : ℝ) :
    diracNonlinearFourierBoundary q x = diracScatteringB q T x / diracScatteringA q T x := by
  rw [diracNonlinearFourierBoundary_def, upperHalfPlaneBoundaryFun_eq_of_continuousOn
    (continuousOn_diracScatteringRhoLimit_of_ae_eq_zero hq hT h0),
    diracScatteringRhoLimit_eq_diracScatteringRho_of_ae_eq_zero hq hT (by simp) h0,
    diracScatteringRho_def]

section Integrable

variable (hq : IntegrableOn q (Ici 0))
include hq

/-- For a potential integrable on `[0, ∞)`, the boundary function of `q^` is its restriction
to `ℝ`. -/
theorem diracNonlinearFourierBoundary_eq_of_integrable (x : ℝ) :
    diracNonlinearFourierBoundary q x = diracScatteringRhoLimit q x :=
  upperHalfPlaneBoundaryFun_eq_of_continuousOn
    (continuousOn_diracScatteringRhoLimit_of_integrable hq) x

/-- For a potential integrable on `[0, ∞)`, `q^*` is continuous. -/
theorem continuous_diracNonlinearFourierBoundary_of_integrable :
    Continuous (diracNonlinearFourierBoundary q) := by
  rw [funext (diracNonlinearFourierBoundary_eq_of_integrable hq)]
  exact (continuousOn_diracScatteringRhoLimit_of_integrable hq).comp_continuous
    continuous_ofReal fun _ ↦ by simp

/-- For a potential integrable on `[0, ∞)`, `q^*` is the uniform limit on `ℝ` of the reflection
ratios `ρ(t, x) = b(t, x) / a(t, x)` as `t → ∞`. -/
theorem tendstoUniformly_diracScatteringRho_diracNonlinearFourierBoundary_of_integrable :
    TendstoUniformly (fun t (x : ℝ) ↦ diracScatteringRho q t x)
      (diracNonlinearFourierBoundary q) atTop := by
  have h := (tendstoUniformlyOn_diracScatteringRho_of_integrable hq).comp ((↑) : ℝ → ℂ)
  have hpre : ((↑) : ℝ → ℂ) ⁻¹' {z | 0 ≤ z.im} = univ := by ext; simp
  rw [hpre, tendstoUniformlyOn_univ] at h
  rw [funext (diracNonlinearFourierBoundary_eq_of_integrable hq)]
  exact h

/-- For a potential integrable on `[0, ∞)`, `q^*(x) → 0` as `|x| → ∞`. -/
theorem tendsto_diracNonlinearFourierBoundary_cocompact_of_integrable :
    Tendsto (diracNonlinearFourierBoundary q) (cocompact ℝ) (𝓝 0) := by
  rw [funext (diracNonlinearFourierBoundary_eq_of_integrable hq)]
  refine (tendsto_diracScatteringRhoLimit_cocompact_of_integrable hq).comp ?_
  exact tendsto_inf.2 ⟨Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact,
    tendsto_principal.2 (Eventually.of_forall fun _ ↦ by simp)⟩

end Integrable

end TauCeti
