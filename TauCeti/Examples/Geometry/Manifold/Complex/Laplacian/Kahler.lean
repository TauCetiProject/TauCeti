/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction.Standard
public import TauCeti.Geometry.Manifold.Complex.Laplacian.Kahler
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Examples: the complex Laplacian of a Kähler metric

* On a complex inner product space `V` of dimension `n` with its standard metric `ω`,
  `2 Δ_ω |z|² = 4n`, the Euclidean Laplacian of `|z|²`.
* On `ℂ`, `u = cos (2π x)` satisfies `Δ_ω u = -2π² u`, half its Euclidean Laplacian `-4π² u`.
* Every Hermitian metric on a Riemann surface is closed, so `2 Δ_κ` is the Laplace-Beltrami operator
  there, and on a compact connected Riemann surface the kernel of `Δ_κ` is the constants.
-/

public section

open Bundle Complex Module TauCeti
open scoped ContDiff Manifold InnerProductSpace TauCeti.ComplexManifold

namespace TauCeti.KahlerLaplacianExamples

section Standard

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- `2 Δ_ω |z|² = 4n`. -/
example (x : V) :
    2 * complexLaplacian V (standardHermitianMetric V) (fun z ↦ ‖z‖ ^ 2) x = 4 * finrank ℂ V := by
  have hφ : ContDiffAt ℝ 2 (fun z : V ↦ ‖z‖ ^ 2) x := by
    let : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
    exact (contDiff_norm_sq ℝ).contDiffAt
  rw [complexLaplacian_standardHermitianMetric_eq_sum hφ (stdOrthonormalBasis ℂ V)]
  simp [leviForm_norm_sq]
  ring

/-- `Δ_ω cos (2π x) = -2π² cos (2π x)` on `ℂ`, for `x = Re z`. -/
example (z : ℂ) :
    complexLaplacian ℂ (standardHermitianMetric ℂ) (fun w ↦ Real.cos (2 * Real.pi * w.re)) z =
      -(2 * Real.pi ^ 2) * Real.cos (2 * Real.pi * z.re) := by
  have hu : ContDiff ℝ 2 fun w : ℂ ↦ Real.cos (2 * Real.pi * w.re) :=
    Real.contDiff_cos.comp (contDiff_const.mul reCLM.contDiff)
  have hlin (w : ℂ) : HasFDerivAt (fun w : ℂ ↦ 2 * Real.pi * w.re) ((2 * Real.pi) • reCLM) w :=
    reCLM.hasFDerivAt.const_mul _
  have h1 : fderiv ℝ (fun w : ℂ ↦ Real.cos (2 * Real.pi * w.re)) =
      fun w ↦ (-Real.sin (2 * Real.pi * w.re)) • ((2 * Real.pi) • reCLM) :=
    funext fun w ↦ (hlin w).cos.fderiv
  have hsin : HasFDerivAt (fun w : ℂ ↦ -Real.sin (2 * Real.pi * w.re))
      (-(Real.cos (2 * Real.pi * z.re) • ((2 * Real.pi) • reCLM))) z :=
    (hlin z).sin.neg
  have h2 : fderiv ℝ (fun w : ℂ ↦ (-Real.sin (2 * Real.pi * w.re)) • ((2 * Real.pi) • reCLM)) z =
      (-(Real.cos (2 * Real.pi * z.re) • ((2 * Real.pi) • reCLM))).smulRight
        ((2 * Real.pi) • reCLM) :=
    (hsin.smul_const ((2 * Real.pi) • reCLM)).fderiv
  rw [complexLaplacian_standardHermitianMetric hu.contDiffAt]
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply,
    h1, h2]
  simp
  ring

end Standard

section RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ∞ X]
  {κ : SmoothTwoForm 𝓘(ℝ, ℂ) X} {u : X → ℝ}

/-- Every two-form on a Riemann surface is closed. -/
theorem isClosed_of_riemannSurface (κ : SmoothTwoForm 𝓘(ℝ, ℂ) X) : κ.IsClosed :=
  SmoothForm.isClosed_of_finrank_le finrank_real_complex.le κ

/-- On a Riemann surface `2 Δ_κ` is the Laplace-Beltrami operator, for every metric `κ`. -/
example (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold ℂ X)) {x : X}
    (hu : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) 2 u x) :
    letI : RiemannianBundle (fun y : X ↦ TangentSpace 𝓘(ℝ, ℂ) y) :=
      ⟨hκ.metric.toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun y : X ↦ TangentSpace 𝓘(ℝ, ℂ) y) :=
      Bundle.instIsContMDiffRiemannianBundle hκ.metric
    2 * complexLaplacian ℂ κ u x = Manifold.laplaceBeltrami 𝓘(ℝ, ℂ) u x :=
  hκ.two_mul_complexLaplacian_eq_laplaceBeltrami_of_isClosed (isClosed_of_riemannSurface κ) hu

/-- On a compact connected Riemann surface, such as `ℂ/(ℤ + iℤ)`, the kernel of the complex
Laplacian is the constants. -/
example [CompactSpace X] [ConnectedSpace X]
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold ℂ X))
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) 2 u) :
    (∀ x, complexLaplacian ℂ κ u x = 0) ↔ ∃ a : ℝ, u = fun _ ↦ a :=
  hκ.complexLaplacian_eq_zero_iff_exists_eq_const hu

end RiemannSurface

end TauCeti.KahlerLaplacianExamples
