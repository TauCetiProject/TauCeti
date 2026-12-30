/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Sums and function multiples in the covariant derivative of a bilinear form

Let `∇` be a covariant derivative on a real vector bundle of finite rank and let `b`, `b'` be fields
of bilinear forms on its fibres which pair differentiable sections to differentiable functions. Then
`∇(b + b') = ∇b + ∇b'` and `∇(b - b') = ∇b - ∇b'`, and for a differentiable function `f` the Leibniz
rule `(∇_v (f b))(σ, τ) = f (∇_v b)(σ, τ) + df(v) b(σ, τ)` holds. Constant multiples, for which no
differentiability is needed, are in
`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.SMul`.

## Main results

* `CovariantDerivative.derivBilinearTensor_add_apply`,
  `CovariantDerivative.derivBilinearTensor_sub_apply`: sums and differences.
* `CovariantDerivative.derivBilinearTensor_smul_apply`: the Leibniz rule.
-/

public section

open Bundle FiberBundle
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I] [FiniteDimensional ℝ F]
  (cov : CovariantDerivative I F V)
  {b b' : (x : M) → V x →L[ℝ] V x →L[ℝ] ℝ} {x : M}

/-- The covariant derivative of a sum of two differentiable fields of bilinear forms is the sum of
their covariant derivatives. -/
theorem derivBilinearTensor_add_apply
    (hb : ∀ ⦃σ τ : Π x : M, V x⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ b y (σ y) (τ y)) x)
    (hb' : ∀ ⦃σ τ : Π x : M, V x⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ b' y (σ y) (τ y)) x) (u w : V x) (v : TangentSpace I x) :
    cov.derivBilinearTensor (fun y ↦ b y + b' y) x u w v =
      cov.derivBilinearTensor b x u w v + cov.derivBilinearTensor b' x u w v := by
  have hu := mdifferentiableAt_extend I F u
  have hw := mdifferentiableAt_extend I F w
  rw [cov.derivBilinearTensor_apply_eq_extend (fun σ τ hσ hτ ↦ by
      simpa only [_root_.add_apply, Pi.add_def] using (hb hσ hτ).add (hb' hσ hτ)),
    cov.derivBilinearTensor_apply_eq_extend hb, cov.derivBilinearTensor_apply_eq_extend hb']
  simp only [_root_.add_apply]
  rw [mvfderiv_fun_add (hb hu hw) (hb' hu hw), _root_.add_apply]
  ring

/-- The covariant derivative of a difference of two differentiable fields of bilinear forms is the
difference of their covariant derivatives. -/
theorem derivBilinearTensor_sub_apply
    (hb : ∀ ⦃σ τ : Π x : M, V x⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ b y (σ y) (τ y)) x)
    (hb' : ∀ ⦃σ τ : Π x : M, V x⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ b' y (σ y) (τ y)) x) (u w : V x) (v : TangentSpace I x) :
    cov.derivBilinearTensor (fun y ↦ b y - b' y) x u w v =
      cov.derivBilinearTensor b x u w v - cov.derivBilinearTensor b' x u w v := by
  have hu := mdifferentiableAt_extend I F u
  have hw := mdifferentiableAt_extend I F w
  rw [cov.derivBilinearTensor_apply_eq_extend (fun σ τ hσ hτ ↦ by
      simpa only [_root_.sub_apply, Pi.sub_def] using (hb hσ hτ).sub (hb' hσ hτ)),
    cov.derivBilinearTensor_apply_eq_extend hb, cov.derivBilinearTensor_apply_eq_extend hb']
  simp only [_root_.sub_apply]
  rw [mvfderiv_fun_sub (hb hu hw) (hb' hu hw), _root_.sub_apply]
  ring

/-- **The Leibniz rule** for the covariant derivative of the multiple of a differentiable field `b`
of bilinear forms by a differentiable function `f`,
`(∇_v (f b))(u, w) = f (∇_v b)(u, w) + df(v) b(u, w)`. -/
theorem derivBilinearTensor_smul_apply {f : M → ℝ} (hf : MDiffAt f x)
    (hb : ∀ ⦃σ τ : Π x : M, V x⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ b y (σ y) (τ y)) x) (u w : V x) (v : TangentSpace I x) :
    cov.derivBilinearTensor (fun y ↦ f y • b y) x u w v =
      f x * cov.derivBilinearTensor b x u w v + mvfderiv I f x v * b x u w := by
  rw [cov.derivBilinearTensor_apply_eq_extend (fun σ τ hσ hτ ↦ by
      simpa only [_root_.smul_apply, smul_eq_mul, Pi.mul_def] using hf.mul (hb hσ hτ)),
    cov.derivBilinearTensor_apply_eq_extend hb]
  simp only [_root_.smul_apply, smul_eq_mul]
  rw [mvfderiv_fun_mul hf
    (hb (mdifferentiableAt_extend I F u) (mdifferentiableAt_extend I F w))]
  simp only [extend_apply_self, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

end CovariantDerivative
