/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Scalar

/-!
# The differential of the inner product of two sections

For sections `τ`, `σ` of a vector bundle with a `C¹` bundle metric, the differential of the function
`⟪τ, σ⟫` is additive in `σ` (`MDifferentiableAt.mvfderiv_inner_bundle_add_right`) and satisfies the
Leibniz rule for multiplication of `σ` by a function
(`MDifferentiableAt.mvfderiv_inner_bundle_smul_right_apply`). If the fibres also carry a complex
inner product with the same norm, a Hermitian metric, then the complex-valued pairing of two
differentiable sections is differentiable (`MDifferentiableAt.inner_bundle_complex`).
-/

public section

open Bundle
open scoped Manifold InnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContMDiffRiemannianBundle I 1 F V] {τ σ σ' : Π x : M, V x} {x : M}

/-- The differential of the inner product of a section with a sum of two sections. -/
theorem MDifferentiableAt.mvfderiv_inner_bundle_add_right (hτ : MDiffAt (T% τ) x)
    (hσ : MDiffAt (T% σ) x) (hσ' : MDiffAt (T% σ') x) :
    mvfderiv I (fun y ↦ inner ℝ (τ y) ((σ + σ') y)) x =
      mvfderiv I (fun y ↦ inner ℝ (τ y) (σ y)) x +
        mvfderiv I (fun y ↦ inner ℝ (τ y) (σ' y)) x := by
  simp only [Pi.add_apply, inner_add_right]
  exact mvfderiv_fun_add (hτ.inner_bundle hσ) (hτ.inner_bundle hσ')

/-- The differential of the inner product of a section `τ` with the multiple `f • σ` of a section by
a function: `d⟪τ, f σ⟫ = f d⟪τ, σ⟫ + ⟪τ, σ⟫ df`. -/
theorem MDifferentiableAt.mvfderiv_inner_bundle_smul_right_apply {f : M → ℝ}
    (hτ : MDiffAt (T% τ) x) (hf : MDiffAt f x) (hσ : MDiffAt (T% σ) x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ inner ℝ (τ y) ((f • σ) y)) x v =
      f x * mvfderiv I (fun y ↦ inner ℝ (τ y) (σ y)) x v +
        mvfderiv I f x v * inner ℝ (τ x) (σ x) := by
  simp only [Pi.smul_apply', real_inner_smul_right]
  rw [mvfderiv_fun_mul hf (hτ.inner_bundle hσ)]
  simp [mul_comm]

/-- The Hermitian pairing of two sections differentiable at a point is differentiable there, for a
`C¹` bundle metric. -/
theorem MDifferentiableAt.inner_bundle_complex [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [∀ x, InnerProductSpace ℂ (V x)] [VectorBundle ℂ F V] (hσ : MDiffAt (T% σ) x)
    (hτ : MDiffAt (T% τ) x) :
    MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ ⟪σ y, τ y⟫_ℂ) x := by
  have hre := hσ.inner_bundle hτ
  have him := (hσ.const_smul_section Complex.I).inner_bundle hτ
  -- `⟪σ, τ⟫_ℂ = ⟪σ, τ⟫_ℝ + i ⟪i σ, τ⟫_ℝ`.
  have h := (Complex.ofRealCLM.differentiableAt.comp_mdifferentiableAt hre).add
    ((Complex.I • Complex.ofRealCLM).differentiableAt.comp_mdifferentiableAt him)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  apply Complex.ext <;>
    simp [TauCeti.inner_real_eq_re_inner ℂ, inner_smul_left]
