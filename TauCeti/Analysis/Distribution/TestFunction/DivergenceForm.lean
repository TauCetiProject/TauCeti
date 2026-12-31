/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Divergence-form operators on test functions

Let `b i` be finitely many vectors of a real normed space `E` and let `a i j` and `V` be smooth real
functions. This file defines the second-order operator

`L φ = -∑ i, ∂_{b i} (∑ j, a i j • ∂_{b j} φ) + V • φ`

as a continuous linear map on the test functions on an open set, evaluates it pointwise, and
integrates it by parts. The vectors `b i` need not form a basis.

## Main definitions

* `TestFunction.divergenceFormCLM Ω b a V`: the operator `L` on the test functions on `Ω`.

## Main results

* `TestFunction.divergenceFormCLM_apply_apply`: the value of `L φ` at a point.
* `TestFunction.divergenceFormCLM_orthonormalBasis_apply`: for an orthonormal basis `b` and
  `a i j = δᵢⱼ`, the operator is `-Δ + V`.
* `OrthonormalBasis.sum_sum_ite_mul_inner_mul_inner_ne_zero`: these coefficients are elliptic.
* `TestFunction.integral_divergenceFormCLM_mul`: integration by parts for `L`.
-/

public section

open LineDeriv MeasureTheory TopologicalSpace
open scoped ContDiff Distributions InnerProductSpace Laplacian

namespace TestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
  {ι : Type*} [Fintype ι]

variable (Ω) in
/-- The divergence-form operator `L φ = -∑ i, ∂_{b i} (∑ j, a i j • ∂_{b j} φ) + V • φ` on the test
functions on `Ω`, for smooth coefficients `a i j` and `V`, as a continuous linear map. A coefficient
that is not smooth is replaced by zero, as in `TestFunction.smulLeftCLM`. -/
noncomputable def divergenceFormCLM (b : ι → E) (a : ι → ι → E → ℝ) (V : E → ℝ) :
    𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ) :=
  -∑ i, lineDerivOpCLM ℝ 𝓓(Ω, ℝ) (b i) ∘L
      ∑ j, smulLeftCLM Ω ℝ ⊤ (a i j) ∘L lineDerivOpCLM ℝ 𝓓(Ω, ℝ) (b j) +
    smulLeftCLM Ω ℝ ⊤ V

/-- The defining formula of `divergenceFormCLM`, as an equality of test functions. -/
theorem divergenceFormCLM_apply (b : ι → E) (a : ι → ι → E → ℝ) (V : E → ℝ) (φ : 𝓓(Ω, ℝ)) :
    divergenceFormCLM Ω b a V φ =
      -∑ i, ∂_{b i} (∑ j, smulLeftCLM Ω ℝ ⊤ (a i j) (∂_{b j} φ)) + smulLeftCLM Ω ℝ ⊤ V φ := by
  simp [divergenceFormCLM]

/-- The value at `x` of the flux `∑ j, a i j • ∂_{b j} φ` in the definition of
`divergenceFormCLM`. -/
private theorem sum_smulLeftCLM_lineDerivOp_apply (b : ι → E) {a : ι → E → ℝ}
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (φ : 𝓓(Ω, ℝ)) (x : E) :
    (∑ j, smulLeftCLM Ω ℝ ⊤ (a j) (∂_{b j} φ)) x = ∑ j, a j x * fderiv ℝ φ x (b j) := by
  simp [smulLeftCLM_apply_apply (n := ⊤) (ha _), lineDerivOp_apply_eq_fderiv, -lineDerivOp_apply]

/-- **The pointwise formula for a divergence-form operator** with smooth coefficients. -/
@[simp]
theorem divergenceFormCLM_apply_apply (b : ι → E) {a : ι → ι → E → ℝ}
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) {V : E → ℝ} (hV : ContDiff ℝ ∞ V) (φ : 𝓓(Ω, ℝ)) (x : E) :
    divergenceFormCLM Ω b a V φ x =
      -∑ i, fderiv ℝ (fun y ↦ ∑ j, a i j y * fderiv ℝ φ y (b j)) x (b i) + V x * φ x := by
  have hF (i : ι) : ⇑(∑ j, smulLeftCLM Ω ℝ ⊤ (a i j) (∂_{b j} φ)) =
      fun y ↦ ∑ j, a i j y * fderiv ℝ φ y (b j) :=
    funext (sum_smulLeftCLM_lineDerivOp_apply b (ha i) φ)
  have hdiv (i : ι) : ∂_{b i} (∑ j, smulLeftCLM Ω ℝ ⊤ (a i j) (∂_{b j} φ)) x =
      fderiv ℝ (fun y ↦ ∑ j, a i j y * fderiv ℝ φ y (b j)) x (b i) := by
    rw [lineDerivOp_apply_eq_fderiv, hF]
  simp only [divergenceFormCLM_apply, add_apply, FunLike.coe_neg, Pi.neg_apply, FunLike.coe_sum,
    Finset.sum_apply, hdiv, smulLeftCLM_apply_apply (n := ⊤) hV, smul_eq_mul]

/-- The zeroth-order term of `divergenceFormCLM Ω b a V` is multiplication by `V`. -/
theorem divergenceFormCLM_apply_eq_add (b : ι → E) (a : ι → ι → E → ℝ) {V : E → ℝ}
    (hV : ContDiff ℝ ∞ V) (φ : 𝓓(Ω, ℝ)) (x : E) :
    divergenceFormCLM Ω b a V φ x = divergenceFormCLM Ω b a 0 φ x + V x * φ x := by
  simp [divergenceFormCLM_apply, smulLeftCLM_apply_apply (n := ⊤) (g := V) hV,
    smulLeftCLM_apply_apply (n := ⊤) (g := (0 : E → ℝ)) contDiff_const]

/-- For an orthonormal basis `b` and the coefficients `a i j = δᵢⱼ`, the divergence-form operator is
`-Δ + V`. -/
theorem divergenceFormCLM_orthonormalBasis_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Ω : Opens E} [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) {V : E → ℝ} (hV : ContDiff ℝ ∞ V) (φ : 𝓓(Ω, ℝ)) (x : E) :
    divergenceFormCLM Ω b (fun i j _ ↦ if i = j then 1 else 0) V φ x = -Δ ⇑φ x + V x * φ x := by
  have hφ : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (φ.contDiff.fderiv_right (m := 1) (by simp)).differentiable (by simp) x
  rw [divergenceFormCLM_apply_apply _ (fun _ _ ↦ contDiff_const) hV,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp [iteratedFDeriv_two_apply, fderiv_clm_apply hφ (differentiableAt_const _)]

/-- For an orthonormal basis `b`, the coefficients `a i j = δᵢⱼ` are elliptic: the quadratic form
`∑ i, ∑ j, a i j ⟪b i, ξ⟫ ⟪b j, ξ⟫ = ‖ξ‖²` does not vanish for `ξ ≠ 0`. -/
theorem _root_.OrthonormalBasis.sum_sum_ite_mul_inner_mul_inner_ne_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)
    {ξ : E} (hξ : ξ ≠ 0) :
    ∑ i, ∑ j, (if i = j then 1 else 0) * (⟪b i, ξ⟫_ℝ * ⟪b j, ξ⟫_ℝ) ≠ 0 := by
  simpa [← sq, b.sum_sq_inner_right] using hξ

/-- **Integration by parts for a divergence-form operator**: with `L = divergenceFormCLM Ω b a V`,
`∫ (L φ) η = ∫ (∑ i, ∑ j, a i j ∂_{b j} φ ∂_{b i} η + V φ η)`. -/
theorem integral_divergenceFormCLM_mul [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (b : ι → E) {a : ι → ι → E → ℝ} (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) {V : E → ℝ}
    (hV : ContDiff ℝ ∞ V) (φ η : 𝓓(Ω, ℝ)) :
    ∫ x, divergenceFormCLM Ω b a V φ x * η x ∂μ =
      ∫ x, (∑ i, (∑ j, a i j x * fderiv ℝ φ x (b j)) * fderiv ℝ η x (b i) +
        V x * φ x * η x) ∂μ := by
  have hint (f g : 𝓓(Ω, ℝ)) : Integrable (fun x ↦ f x * g x) μ :=
    (f.continuous.mul g.continuous).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
  have hdiff (f : 𝓓(Ω, ℝ)) : Differentiable ℝ f := f.contDiff.differentiable (by simp)
  let F (i : ι) : 𝓓(Ω, ℝ) := ∑ j, smulLeftCLM Ω ℝ ⊤ (a i j) (∂_{b j} φ)
  have hF (i : ι) (x : E) : F i x = ∑ j, a i j x * fderiv ℝ φ x (b j) :=
    sum_smulLeftCLM_lineDerivOp_apply b (ha i) φ x
  have hint' (i : ι) : Integrable (fun x ↦ F i x * fderiv ℝ η x (b i)) μ := by
    simpa only [lineDerivOp_apply_eq_fderiv] using hint (F i) (∂_{b i} η)
  have hVint : Integrable (fun x ↦ V x * φ x * η x) μ := by
    simpa only [smulLeftCLM_apply_apply (n := ⊤) hV, smul_eq_mul] using
      hint (smulLeftCLM Ω ℝ ⊤ V φ) η
  have hparts (i : ι) : -∫ x, ∂_{b i} (F i) x * η x ∂μ = ∫ x, F i x * fderiv ℝ η x (b i) ∂μ := by
    simp only [lineDerivOp_apply_eq_fderiv]
    refine (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ (hint' i) (hint _ _)
      (fun x _ ↦ hdiff _ x) (fun x _ ↦ hdiff _ x)).symm
    simpa only [lineDerivOp_apply_eq_fderiv] using hint (∂_{b i} (F i)) η
  have hdiv (x : E) : divergenceFormCLM Ω b a V φ x * η x =
      -∑ i, ∂_{b i} (F i) x * η x + V x * φ x * η x := by
    simp [divergenceFormCLM_apply, F, Finset.sum_mul, add_mul, -lineDerivOp_apply,
      -divergenceFormCLM_apply_apply, smulLeftCLM_apply_apply (n := ⊤) hV]
  simp only [hdiv, ← hF]
  rw [integral_add (integrable_finsetSum _ fun i _ ↦ hint _ _).fun_neg hVint,
    integral_add (integrable_finsetSum _ fun i _ ↦ hint' i) hVint, integral_neg,
    integral_finsetSum _ fun i _ ↦ hint _ _, integral_finsetSum _ fun i _ ↦ hint' i,
    ← Finset.sum_neg_distrib]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ hparts i)

end TestFunction
