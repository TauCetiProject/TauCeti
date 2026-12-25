/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Scalar

/-!
# Metric connections and Hermitian metrics

Let `V` be a complex vector bundle over a real manifold whose fibres carry a complex inner product
`⟪·, ·⟫_ℂ` (a Hermitian metric, conjugate linear in the first variable) and a real one with the same
norm, which is therefore its real part (`TauCeti.inner_real_eq_re_inner`). Mathlib's notions of a
`C^n` bundle metric and of a metric connection refer to the real inner product. This file gives the
corresponding statements for the complex one: the Hermitian pairing of two differentiable sections
is differentiable (`MDifferentiableAt.inner_bundle_complex`), and a metric connection `∇` which
commutes with multiplication by `i` satisfies the product rule

`d⟪σ, τ⟫_ℂ = ⟪∇σ, τ⟫_ℂ + ⟪σ, ∇τ⟫_ℂ`

(`CovariantDerivative.IsMetricCompatible.mvfderiv_inner_complex_of_apply_I_smul`). On the trivial
complex line every metric connection commutes with `i`
(`CovariantDerivative.IsMetricCompatible.mvfderiv_inner_complex`).
-/

public section

open Bundle
open scoped Manifold InnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V] [IsContMDiffRiemannianBundle I 1 F V]
  {σ τ : Π x : M, V x} {x : M}

/-- The Hermitian pairing of two sections differentiable at a point is differentiable there, for a
`C¹` bundle metric. -/
theorem MDifferentiableAt.inner_bundle_complex (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ ⟪σ y, τ y⟫_ℂ) x := by
  have hre := hσ.inner_bundle hτ
  have him := (hσ.const_smul_section Complex.I).inner_bundle hτ
  -- `⟪σ, τ⟫_ℂ = ⟪σ, τ⟫_ℝ + i ⟪i σ, τ⟫_ℝ`.
  have h := (Complex.ofRealCLM.differentiableAt.comp_mdifferentiableAt hre).add
    ((Complex.I • Complex.ofRealCLM).differentiableAt.comp_mdifferentiableAt him)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  apply Complex.ext <;>
    simp [TauCeti.inner_real_eq_re_inner ℂ, inner_smul_left]

/-- **The Hermitian product rule.** A metric connection which commutes with multiplication by `i` on
the section `σ` satisfies `d⟪σ, τ⟫_ℂ = ⟪∇σ, τ⟫_ℂ + ⟪σ, ∇τ⟫_ℂ`. The real part of this identity is
metric compatibility for the pair `(σ, τ)`, and its imaginary part is metric compatibility for the
pair `(i σ, τ)`. -/
theorem CovariantDerivative.IsMetricCompatible.mvfderiv_inner_complex_of_apply_I_smul
    [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]
    {cov : CovariantDerivative I F V} (hcov : cov.IsMetricCompatible)
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x)
    (hI : cov (Complex.I • σ) x = Complex.I • cov σ x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ ⟪σ y, τ y⟫_ℂ) x v = ⟪cov σ x v, τ x⟫_ℂ + ⟪σ x, cov τ x v⟫_ℂ := by
  -- Metric compatibility along the vector field with constant value `v` in the model space.
  have hd {σ : Π y : M, V y} (hσ : MDiffAt (T% σ) x) :
      mvfderiv I (fun y ↦ inner ℝ (σ y) (τ y)) x v =
        inner ℝ (cov σ x v) (τ x) + inner ℝ (σ x) (cov τ x v) :=
    hcov.mvfderiv_inner_eq (fun _ ↦ v) hσ hτ
  have hf := hσ.inner_bundle_complex hτ
  have hre := Complex.reCLM.mvfderiv_comp_apply hf v
  have him := Complex.imCLM.mvfderiv_comp_apply hf v
  have hre' : (Complex.reCLM ∘ fun y ↦ ⟪σ y, τ y⟫_ℂ) = fun y ↦ inner ℝ (σ y) (τ y) :=
    funext fun y ↦ (TauCeti.inner_real_eq_re_inner ℂ _ _).symm
  have him' : (Complex.imCLM ∘ fun y ↦ ⟪σ y, τ y⟫_ℂ) =
      fun y ↦ inner ℝ ((Complex.I • σ) y) (τ y) :=
    funext fun y ↦ TauCeti.im_inner_eq_real_inner_I_smul _ _
  rw [hre', hd hσ, Complex.reCLM_apply] at hre
  rw [him', hd (hσ.const_smul_section Complex.I), hI, Complex.imCLM_apply] at him
  apply Complex.ext
  · rw [← hre, Complex.add_re, TauCeti.inner_real_eq_re_inner ℂ, TauCeti.inner_real_eq_re_inner ℂ]
    rfl
  · rw [← him, Complex.add_im, TauCeti.im_inner_eq_real_inner_I_smul,
      TauCeti.im_inner_eq_real_inner_I_smul]
    rfl
