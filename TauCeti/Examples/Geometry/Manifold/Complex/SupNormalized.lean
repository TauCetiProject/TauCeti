/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction.Standard
public import TauCeti.Geometry.Manifold.Complex.SupNormalized
import Mathlib.Analysis.InnerProductSpace.Laplacian
import TauCeti.Geometry.Manifold.Complex.FormPowIntegral.Volume

/-!
# Examples: `L¹` bounds for functions normalized by their supremum

* If the Hermitian form of `α` is nonnegative, `ψ = 0` satisfies the hypotheses of the bound for
  quasi-plurisubharmonic functions, and its integral is `0`.
* The normalization `sup φ = 0` is needed: the constants `-M` have `Δ_κ (-M) = 0`, and the integrals
  of `M` are unbounded.
* On `ℂ` with its standard metric, `φ = -(A / 2) x ^ 2` satisfies `Δ_ω φ = -A / 2 ≥ -A` for
  `A > 0`. The function `-φ ≥ 0` has `Δ_ω (-φ) = A / 2 > 0`, so it is not superharmonic. Adding the
  barrier `(A / 2) (R ^ 2 - |z| ^ 2)` gives a function with complex Laplacian `-A / 2 ≤ 0`.
-/

public section

open Complex Module TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti.SupNormalizedExamples

section Compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {κ : SmoothTwoForm 𝓘(ℝ, E) X} {α : RoughForm 𝓘(ℝ, E) X ℝ 2}

/-- For `α ≥ 0`, the function `ψ = 0` is quasi-plurisubharmonic with supremum and integral zero. -/
example [Nonempty X] (hα : ∀ (x : X) (v : E), 0 ≤ (twoFormHermitianForm E α x v v).re) :
    (∀ (x : X) (v : E), 0 ≤ (ddbarHermitianForm E α (fun _ ↦ 0) x v v).re) ∧
      ⨆ _ : X, (0 : ℝ) = 0 ∧ formPowIntegral κ (fun _ ↦ -(0 : ℝ)) = 0 := by
  refine ⟨fun x v ↦ ?_, ciSup_const, ?_⟩
  · simpa [ddbarHermitianForm_def, manifoldLeviForm_const] using hα x v
  · simp only [neg_zero]
    exact formPowIntegral_zero κ

/-- The constants `-M` with `M ≥ 0` satisfy `Δ_κ (-M) ≥ -A` for every `A ≥ 0`, but the integrals of
`M` exceed every bound. -/
example [CompactSpace X] [Nonempty X]
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X)) {A : ℝ} (hA : 0 ≤ A)
    (C : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x, -A ≤ complexLaplacian E κ (fun _ ↦ -M) x) ∧
      C < formPowIntegral κ (fun _ ↦ -(-M)) := by
  have hV := hκ.formPowIntegral_one_pos
  refine ⟨(|C| + 1) / formPowIntegral κ 1, by positivity, fun x ↦ ?_, ?_⟩
  · rw [complexLaplacian_const]
    exact neg_nonpos.2 hA
  · rw [neg_neg, ← div_mul_cancel₀ (formPowIntegral κ _) hV.ne', div_formPowIntegral_const κ hV.ne',
      div_mul_cancel₀ _ hV.ne']
    linarith [le_abs_self C]

end Compact

section Plane

/-- `Δ_ω (a x ^ 2 + b |z| ^ 2 + c) = a + 2 b` on `ℂ`. -/
theorem complexLaplacian_quadratic (a b c : ℝ) (z : ℂ) :
    complexLaplacian ℂ (standardHermitianMetric ℂ)
      (fun w ↦ a * w.re ^ 2 + b * (w.re ^ 2 + w.im ^ 2) + c) z = a + 2 * b := by
  have h1 (w : ℂ) : HasFDerivAt (fun w : ℂ ↦ a * w.re ^ 2 + b * (w.re ^ 2 + w.im ^ 2) + c)
      ((2 * (a + b) * w.re) • reCLM + (2 * b * w.im) • imCLM) w := by
    have hre : HasFDerivAt (fun w : ℂ ↦ w.re) reCLM w := reCLM.hasFDerivAt
    have him : HasFDerivAt (fun w : ℂ ↦ w.im) imCLM w := imCLM.hasFDerivAt
    refine ((((hre.pow 2).const_mul a).add (((hre.pow 2).add (him.pow 2)).const_mul b)).add_const
      c).congr_fderiv ?_
    ext v
    simp
    ring
  have h2 : HasFDerivAt (fun w : ℂ ↦ (2 * (a + b) * w.re) • reCLM + (2 * b * w.im) • imCLM)
      (((2 * (a + b)) • reCLM).smulRight reCLM + ((2 * b) • imCLM).smulRight imCLM) z :=
    ((reCLM.hasFDerivAt.const_mul _).smul_const reCLM).add
      ((imCLM.hasFDerivAt.const_mul _).smul_const imCLM)
  have hf : ContDiff ℝ 2 fun w : ℂ ↦ a * w.re ^ 2 + b * (w.re ^ 2 + w.im ^ 2) + c := by
    have hre : ContDiff ℝ 2 fun w : ℂ ↦ w.re := reCLM.contDiff
    have him : ContDiff ℝ 2 fun w : ℂ ↦ w.im := imCLM.contDiff
    fun_prop
  rw [complexLaplacian_standardHermitianMetric hf.contDiffAt,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, funext fun w ↦ (h1 w).fderiv, h2.fderiv]
  simp
  ring

/-- For `φ = -(A / 2) x ^ 2` on `ℂ`, `Δ_ω φ = -A / 2`. -/
example (A : ℝ) (z : ℂ) : complexLaplacian ℂ (standardHermitianMetric ℂ)
    (fun w ↦ -(A / 2) * w.re ^ 2) z = -A / 2 := by
  have h := complexLaplacian_quadratic (-(A / 2)) 0 0 z
  simp only [zero_mul, add_zero, mul_zero] at h
  rw [h, neg_div]

/-- With the barrier, `-φ + (A / 2) (R ^ 2 - |z| ^ 2)` has complex Laplacian `-A / 2`. -/
example (A R : ℝ) (z : ℂ) : complexLaplacian ℂ (standardHermitianMetric ℂ)
    (fun w ↦ A / 2 * w.re ^ 2 + A / 2 * (R ^ 2 - (w.re ^ 2 + w.im ^ 2))) z = -A / 2 := by
  have h := complexLaplacian_quadratic (A / 2) (-(A / 2)) (A / 2 * R ^ 2) z
  convert h using 2
  · ring_nf
  · ring

end Plane

end TauCeti.SupNormalizedExamples
