/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# The covariant derivative of a field of bilinear forms

Let `∇` be a covariant derivative on a vector bundle `V` and let `b` be a field of continuous
bilinear forms on the fibres of `V`. The covariant derivative of `b` is the tensor

`(∇_X b)(σ, τ) = X (b(σ, τ)) - b(∇_X σ, τ) - b(σ, ∇_X τ)`.

This file constructs it as a continuous trilinear map on each fibre, by the tensoriality criterion
`TensorialAt.mkHom₂`, whenever `b` pairs sections differentiable at the base point to a function
differentiable there. No symmetry, nondegeneracy or positivity of `b` is assumed: besides metrics
of any signature, this applies to the parameter derivative `h = ∂ₜ gₜ` of a family of metrics,
whose covariant derivative appears in the first variation of the Levi-Civita connection.

For the inner product of a Riemannian bundle the tensor is Mathlib's
`CovariantDerivative.derivMetricTensor`, whose vanishing defines metric compatibility.

## Main definitions and results

* `CovariantDerivative.derivBilinearTensor`: the covariant derivative `∇b` of a field of
  bilinear forms `b`, as a map `V x →L[ℝ] V x →L[ℝ] (T_x M →L[ℝ] ℝ)`.
* `CovariantDerivative.derivBilinearTensor_apply`: its value on differentiable sections.
* `CovariantDerivative.derivBilinearTensor_congr`: `∇b` at a point depends only on the connection on
  sections differentiable there.
* `CovariantDerivative.derivBilinearTensor_congr_of_eventuallyEq`: `∇b` at a point depends only on
  `b` near that point.
* `CovariantDerivative.derivBilinearTensor_eq_zero_iff`: `∇b` vanishes exactly when `∇` satisfies
  the product rule `v (b(σ, τ)) = b(∇_v σ, τ) + b(σ, ∇_v τ)`.
* `CovariantDerivative.preservesPairing_iff_derivBilinearTensor_eq_zero`: `∇b` vanishes exactly when
  `∇` preserves the pairing `b` (`CovariantDerivative.PreservesPairing`).
* `CovariantDerivative.derivBilinearTensor_apply_eq_smul_swap`: if `b(v, w) = c b(w, v)` for a
  constant `c`, then `∇b` has the same property. In particular `∇b` is symmetric, respectively
  skew-symmetric, when `b` is (`CovariantDerivative.derivBilinearTensor_apply_comm`,
  `CovariantDerivative.derivBilinearTensor_apply_anticomm`).
* `CovariantDerivative.derivBilinearTensor_apply_sub_derivBilinearTensor_apply`: changing the
  connection changes `∇b` by `-b(Δ ·, ·) - b(·, Δ ·)`, for the difference tensor `Δ`.
* `CovariantDerivative.contMDiff_derivBilinearTensor_apply`: for a `C^n` connection, a `C^(n + 1)`
  field `b`, `C^(n + 1)` sections and a `C^n` vector field, `(∇_X b)(σ, τ)` is a `C^n` function.
* `CovariantDerivative.derivBilinearTensor_eq_derivMetricTensor`: for the inner product of a
  Riemannian bundle, `∇b` is `CovariantDerivative.derivMetricTensor`.
* `CovariantDerivative.IsMetricCompatible.derivBilinearTensor_eq_zero_of_eq_mul_inner`: for a
  metric-compatible connection, `∇b = 0` when `b` is a constant multiple of the inner product.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Ch. 4:
  covariant derivatives of tensor fields.
* `Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric`: the construction of
  `CovariantDerivative.derivMetricTensor`, generalized here from the inner product to an
  arbitrary differentiable field of bilinear forms.
-/

public section

open Bundle FiberBundle
open scoped Manifold ContDiff Topology

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

section General

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  (cov : CovariantDerivative I F V)
  {b : (x : M) → V x →L[ℝ] V x →L[ℝ] ℝ} {σ τ : Π x : M, V x} {x : M}

/-- The function `(σ, τ) ↦ X (b(σ, τ)) - b(∇_X σ, τ) - b(σ, ∇_X τ)` on sections, with values in
the cotangent space at `x`; `CovariantDerivative.derivBilinearTensor` is the tensor it induces. -/
private def derivBilinearTensorAux (b : (x : M) → V x →L[ℝ] V x →L[ℝ] ℝ)
    (σ τ : Π x : M, V x) (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  -- Transfer normability from the model fibre, so that `ContinuousLinearMap.flip` applies.
  letI := (VectorBundle.continuousLinearEquivAt ℝ F V x).isNormableSpace
  mvfderiv I (fun y ↦ b y (σ y) (τ y)) x - (b x).flip (τ x) ∘L cov σ x - b x (σ x) ∘L cov τ x

private theorem derivBilinearTensorAux_apply (σ τ : Π x : M, V x) (v : TangentSpace I x) :
    cov.derivBilinearTensorAux b σ τ x v =
      mvfderiv I (fun y ↦ b y (σ y) (τ y)) x v - b x (cov σ x v) (τ x) - b x (σ x) (cov τ x v) := by
  simp [derivBilinearTensorAux]

private theorem tensorialAt_derivBilinearTensorAux_left
    (hb : ∀ ⦃σ τ : Π x : M, V x⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ b y (σ y) (τ y)) x)
    (hτ : MDiffAt (T% τ) x) :
    TensorialAt I F (cov.derivBilinearTensorAux b · τ x) x where
  smul {f σ} hf hσ := by
    ext v
    have hfσ : (fun y ↦ b y ((f • σ) y) (τ y)) = fun y ↦ f y * b y (σ y) (τ y) := by
      funext y; simp
    simp only [derivBilinearTensorAux_apply, hfσ, mvfderiv_fun_mul hf (hb hσ hτ),
      cov.isCovariantDerivativeOnUniv.leibniz hσ hf]
    simp [derivBilinearTensorAux_apply]
    ring
  add {σ σ'} hσ hσ' := by
    ext v
    have hsum : (fun y ↦ b y ((σ + σ') y) (τ y)) =
        fun y ↦ b y (σ y) (τ y) + b y (σ' y) (τ y) := by
      funext y; simp
    simp only [derivBilinearTensorAux_apply, hsum, mvfderiv_fun_add (hb hσ hτ) (hb hσ' hτ),
      cov.isCovariantDerivativeOnUniv.add hσ hσ']
    simp [derivBilinearTensorAux_apply]
    ring

private theorem tensorialAt_derivBilinearTensorAux_right
    (hb : ∀ ⦃σ τ : Π x : M, V x⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ b y (σ y) (τ y)) x)
    (hσ : MDiffAt (T% σ) x) :
    TensorialAt I F (cov.derivBilinearTensorAux b σ · x) x where
  smul {f τ} hf hτ := by
    ext v
    have hfτ : (fun y ↦ b y (σ y) ((f • τ) y)) = fun y ↦ f y * b y (σ y) (τ y) := by
      funext y; simp
    simp only [derivBilinearTensorAux_apply, hfτ, mvfderiv_fun_mul hf (hb hσ hτ),
      cov.isCovariantDerivativeOnUniv.leibniz hτ hf]
    simp [derivBilinearTensorAux_apply]
    ring
  add {τ τ'} hτ hτ' := by
    ext v
    have hsum : (fun y ↦ b y (σ y) ((τ + τ') y)) =
        fun y ↦ b y (σ y) (τ y) + b y (σ y) (τ' y) := by
      funext y; simp
    simp only [derivBilinearTensorAux_apply, hsum, mvfderiv_fun_add (hb hσ hτ) (hb hσ hτ'),
      cov.isCovariantDerivativeOnUniv.add hτ hτ']
    simp [derivBilinearTensorAux_apply]
    ring

variable [ContMDiffVectorBundle 1 F V I] [FiniteDimensional ℝ F]

open scoped Classical in
/-- The **covariant derivative of a field of bilinear forms** `b` at `x`: the tensor
`(σ₀, τ₀, v) ↦ (∇_v b)(σ₀, τ₀)` determined by

`(∇_X b)(σ, τ) = X (b(σ, τ)) - b(∇_X σ, τ) - b(σ, ∇_X τ)`

on sections `σ`, `τ` differentiable at `x`, by `CovariantDerivative.derivBilinearTensor_apply`.
It is defined when `b` pairs sections differentiable at `x` to a function differentiable at `x`,
and is zero otherwise. -/
def derivBilinearTensor (b : (x : M) → V x →L[ℝ] V x →L[ℝ] ℝ) (x : M) :
    V x →L[ℝ] V x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) :=
  if hb : ∀ ⦃σ τ : Π x : M, V x⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ b y (σ y) (τ y)) x then
    TensorialAt.mkHom₂ (cov.derivBilinearTensorAux b · · x) x
      (fun _ ↦ cov.tensorialAt_derivBilinearTensorAux_left hb)
      (fun _ ↦ cov.tensorialAt_derivBilinearTensorAux_right hb)
  else 0

/-- The covariant derivative of a field of bilinear forms `b`, evaluated on sections
differentiable at `x`, is `(∇_v b)(σ, τ) = v (b(σ, τ)) - b(∇_v σ, τ) - b(σ, ∇_v τ)`. -/
theorem derivBilinearTensor_apply
    (hb : ∀ ⦃σ τ : Π x : M, V x⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ b y (σ y) (τ y)) x)
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) (v : TangentSpace I x) :
    cov.derivBilinearTensor b x (σ x) (τ x) v =
      mvfderiv I (fun y ↦ b y (σ y) (τ y)) x v - b x (cov σ x v) (τ x) -
        b x (σ x) (cov τ x v) := by
  rw [derivBilinearTensor, dite_eq_left hb, TensorialAt.mkHom₂_apply _ _ hσ hτ,
    derivBilinearTensorAux_apply]

/-- The covariant derivative of a field of bilinear forms `b` is zero at `x` when `b` does not pair
sections differentiable at `x` to a function differentiable at `x`. -/
theorem derivBilinearTensor_eq_zero_of_not
    (hb : ¬ ∀ ⦃σ τ : Π x : M, V x⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ b y (σ y) (τ y)) x) :
    cov.derivBilinearTensor b x = 0 := by
  simp [derivBilinearTensor, hb]

/-- The covariant derivative of a field of bilinear forms `b`, evaluated on arbitrary vectors in
the fibre, through their extensions to sections by `FiberBundle.extend`. -/
theorem derivBilinearTensor_apply_eq_extend
    (hb : ∀ ⦃σ τ : Π x : M, V x⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ b y (σ y) (τ y)) x)
    (σ₀ τ₀ : V x) (v : TangentSpace I x) :
    cov.derivBilinearTensor b x σ₀ τ₀ v =
      mvfderiv I (fun y ↦ b y (extend F σ₀ y) (extend F τ₀ y)) x v -
        b x (cov (extend F σ₀) x v) τ₀ - b x σ₀ (cov (extend F τ₀) x v) := by
  simpa using cov.derivBilinearTensor_apply hb (mdifferentiableAt_extend I F σ₀)
    (mdifferentiableAt_extend I F τ₀) v

/-- The covariant derivative of a field of bilinear forms at `x` depends only on the values at `x`
of the connection on sections differentiable there. -/
theorem derivBilinearTensor_congr {cov' : CovariantDerivative I F V}
    (h : ∀ ⦃σ : Π x : M, V x⦄, MDiffAt (T% σ) x → cov σ x = cov' σ x) :
    cov.derivBilinearTensor b x = cov'.derivBilinearTensor b x := by
  by_cases hb : ∀ ⦃σ τ : Π x : M, V x⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ b y (σ y) (τ y)) x
  · ext σ₀ τ₀ v
    rw [cov.derivBilinearTensor_apply_eq_extend hb, cov'.derivBilinearTensor_apply_eq_extend hb,
      h (mdifferentiableAt_extend I F σ₀), h (mdifferentiableAt_extend I F τ₀)]
  · rw [cov.derivBilinearTensor_eq_zero_of_not hb, cov'.derivBilinearTensor_eq_zero_of_not hb]

/-- The covariant derivative of a field of bilinear forms at `x` depends only on the field near
`x`. -/
theorem derivBilinearTensor_congr_of_eventuallyEq {b' : (x : M) → V x →L[ℝ] V x →L[ℝ] ℝ}
    (h : ∀ᶠ y in 𝓝 x, b y = b' y) :
    cov.derivBilinearTensor b x = cov.derivBilinearTensor b' x := by
  have hpair (σ τ : Π x : M, V x) :
      (fun y ↦ b y (σ y) (τ y)) =ᶠ[𝓝 x] fun y ↦ b' y (σ y) (τ y) :=
    h.mono fun y hy ↦ by simp only [hy]
  by_cases hb : ∀ ⦃σ τ : Π x : M, V x⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ b y (σ y) (τ y)) x
  · ext σ₀ τ₀ v
    rw [cov.derivBilinearTensor_apply_eq_extend hb,
      cov.derivBilinearTensor_apply_eq_extend fun σ τ hσ hτ ↦
        (hb hσ hτ).congr_of_eventuallyEq (hpair σ τ).symm,
      (hpair _ _).mvfderiv_eq, h.self_of_nhds]
  · rw [cov.derivBilinearTensor_eq_zero_of_not hb,
      cov.derivBilinearTensor_eq_zero_of_not fun hb' ↦ hb fun σ τ hσ hτ ↦
        (hb' hσ hτ).congr_of_eventuallyEq (hpair σ τ)]

/-- If a field of bilinear forms satisfies `b(v, w) = c b(w, v)` for a constant `c`, so does its
covariant derivative in its two fibre arguments. -/
theorem derivBilinearTensor_apply_eq_smul_swap (c : ℝ) (h : ∀ y (v w : V y), b y v w = c * b y w v)
    (σ₀ τ₀ : V x) :
    cov.derivBilinearTensor b x σ₀ τ₀ = c • cov.derivBilinearTensor b x τ₀ σ₀ := by
  by_cases hb : ∀ ⦃σ τ : Π x : M, V x⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ b y (σ y) (τ y)) x
  · ext v
    have hpair : (fun y ↦ b y (extend F σ₀ y) (extend F τ₀ y)) =
        fun y ↦ c * b y (extend F τ₀ y) (extend F σ₀ y) :=
      funext fun y ↦ h y _ _
    rw [smul_apply, cov.derivBilinearTensor_apply_eq_extend hb,
      cov.derivBilinearTensor_apply_eq_extend hb, hpair,
      mvfderiv_fun_mul mdifferentiableAt_const
        (hb (mdifferentiableAt_extend I F τ₀) (mdifferentiableAt_extend I F σ₀)),
      h x σ₀, h x (cov (extend F σ₀) x v)]
    simp [mvfderiv_const]
    ring
  · simp [cov.derivBilinearTensor_eq_zero_of_not hb]

/-- The covariant derivative of a symmetric field of bilinear forms is symmetric in its two
fibre arguments. -/
theorem derivBilinearTensor_apply_comm (hsymm : ∀ y (v w : V y), b y v w = b y w v)
    (σ₀ τ₀ : V x) :
    cov.derivBilinearTensor b x σ₀ τ₀ = cov.derivBilinearTensor b x τ₀ σ₀ := by
  simpa using cov.derivBilinearTensor_apply_eq_smul_swap 1 (by simpa using hsymm) σ₀ τ₀

/-- The covariant derivative of a skew-symmetric field of bilinear forms is skew-symmetric in its
two fibre arguments. -/
theorem derivBilinearTensor_apply_anticomm (hskew : ∀ y (v w : V y), b y v w = -b y w v)
    (σ₀ τ₀ : V x) :
    cov.derivBilinearTensor b x σ₀ τ₀ = -cov.derivBilinearTensor b x τ₀ σ₀ := by
  ext v
  simp [cov.derivBilinearTensor_apply_eq_smul_swap (-1) (by simpa using hskew) σ₀ τ₀]

/-- **Changing the connection changes `∇b` by the difference tensor.** For a field of bilinear
forms `b` differentiable at `x`, replacing `∇'` by `∇` changes `(∇_v b)(σ₀, τ₀)` by
`-b(Δ(σ₀, v), τ₀) - b(σ₀, Δ(τ₀, v))`, where `Δ` is the difference tensor
`CovariantDerivative.difference` of the two connections. -/
theorem derivBilinearTensor_apply_sub_derivBilinearTensor_apply
    (cov' : CovariantDerivative I F V)
    (hb : ∀ ⦃σ τ : Π x : M, V x⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ b y (σ y) (τ y)) x)
    (σ₀ τ₀ : V x) (v : TangentSpace I x) :
    cov.derivBilinearTensor b x σ₀ τ₀ v - cov'.derivBilinearTensor b x σ₀ τ₀ v =
      -b x (cov.difference cov' x σ₀ v) τ₀ - b x σ₀ (cov.difference cov' x τ₀ v) := by
  rw [cov.derivBilinearTensor_apply_eq_extend hb, cov'.derivBilinearTensor_apply_eq_extend hb,
    difference_apply_eq_extend, difference_apply_eq_extend]
  simp only [sub_apply, map_sub]
  ring

/-- The covariant derivative of a field of bilinear forms `b` vanishes everywhere exactly when `∇`
satisfies the product rule `v (b(σ, τ)) = b(∇_v σ, τ) + b(σ, ∇_v τ)` for all sections `σ`, `τ`
differentiable at the base point. -/
theorem derivBilinearTensor_eq_zero_iff
    (hb : ∀ x ⦃σ τ : Π x : M, V x⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ b y (σ y) (τ y)) x) :
    (∀ x, cov.derivBilinearTensor b x = 0) ↔
      ∀ ⦃x : M⦄ ⦃σ τ : Π x : M, V x⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
        ∀ v : TangentSpace I x,
          mvfderiv I (fun y ↦ b y (σ y) (τ y)) x v =
            b x (cov σ x v) (τ x) + b x (σ x) (cov τ x v) := by
  refine ⟨fun h x σ τ hσ hτ v ↦ ?_, fun h x ↦ ?_⟩
  · have := congr($(h x) (σ x) (τ x) v)
    rw [cov.derivBilinearTensor_apply (hb x) hσ hτ] at this
    simp only [zero_apply] at this
    linarith
  · ext σ₀ τ₀ v
    rw [cov.derivBilinearTensor_apply_eq_extend (hb x),
      h (mdifferentiableAt_extend I F σ₀) (mdifferentiableAt_extend I F τ₀) v]
    simp

/-- For a field `b` of continuous bilinear forms that pairs differentiable sections to
differentiable functions, `∇` preserves the pairing `b` exactly when `∇b = 0`. -/
theorem preservesPairing_iff_derivBilinearTensor_eq_zero
    (hb : ∀ x ⦃σ τ : Π x : M, V x⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ b y (σ y) (τ y)) x) :
    cov.PreservesPairing (fun x ↦ (b x).toBilinForm) ↔ ∀ x, cov.derivBilinearTensor b x = 0 := by
  rw [cov.derivBilinearTensor_eq_zero_iff hb]
  refine ⟨fun h x σ τ hσ hτ v ↦ ?_, fun h ↦ ⟨fun x σ τ hσ hτ ↦ ?_, fun x σ τ hσ hτ v ↦ ?_⟩⟩
  · simpa only [ContinuousLinearMap.toBilinForm_apply] using h.mvfderiv_eq hσ hτ v
  · simpa only [ContinuousLinearMap.toBilinForm_apply] using hb x hσ hτ
  · simpa only [ContinuousLinearMap.toBilinForm_apply] using h hσ hτ v

/-- The pairing `y ↦ (∇_{X y} b)(σ y, τ y)` of the covariant derivative of a `C^(n + 1)` field of
bilinear forms with `C^(n + 1)` sections and a `C^n` vector field, for a `C^n` connection, is `C^n`.
-/
theorem contMDiff_derivBilinearTensor_apply [IsManifold I 1 M] {n : ℕ∞ω}
    [ContMDiffCovariantDerivative cov n]
    (hbs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) (n + 1)
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] V y →L[ℝ] ℝ) x (b x)))
    {σ τ : Π x : M, V x} (hσ : CMDiff (n + 1) (T% σ)) (hτ : CMDiff (n + 1) (T% τ))
    {X : Π x : M, TangentSpace I x} (hX : CMDiff n (T% X)) :
    ContMDiff I 𝓘(ℝ) n fun y ↦ cov.derivBilinearTensor b y (σ y) (τ y) (X y) := by
  have hpair {m : ℕ∞ω} (hm : m ≤ n + 1) {α β : Π x : M, V x} (hα : CMDiff m (T% α))
      (hβ : CMDiff m (T% β)) : ContMDiff I 𝓘(ℝ) m fun y ↦ b y (α y) (β y) :=
    (Bundle.Trivial.contMDiff_mk_iff.1
      (((hbs.of_le hm).clm_bundle_apply hα).clm_bundle_apply hβ)).2
  have hn : n ≤ n + 1 := le_self_add
  have hd : ContMDiff I 𝓘(ℝ) n fun y ↦ mvfderiv I (fun z ↦ b z (σ z) (τ z)) y (X y) :=
    (Bundle.Trivial.contMDiff_mk_iff.1
      ((hpair le_rfl hσ hτ).contMDiff_totalSpaceMk_mvfderiv.clm_bundle_apply hX)).2
  refine ((hd.sub (hpair hn (cov.contMDiff_apply hX hσ) (hτ.of_le hn))).sub
    (hpair hn (hσ.of_le hn) (cov.contMDiff_apply hX hτ))).congr fun y ↦ ?_
  rw [cov.derivBilinearTensor_apply (fun α β hα hβ ↦ ?_) (hσ.mdifferentiableAt (by simp))
    (hτ.mdifferentiableAt (by simp))]
  exact (Bundle.Trivial.mdifferentiableAt_section_iff.1
    (((hbs.mdifferentiableAt (by simp)).clm_bundle_apply hα).clm_bundle_apply hβ))

end General

section Riemannian

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]
  [IsContMDiffRiemannianBundle I 1 F V] [FiniteDimensional ℝ F]
  (cov : CovariantDerivative I F V) {b : (x : M) → V x →L[ℝ] V x →L[ℝ] ℝ}

/-- For a field of bilinear forms given by the inner product of a `C¹` Riemannian bundle, the
covariant derivative is Mathlib's `CovariantDerivative.derivMetricTensor`. -/
theorem derivBilinearTensor_eq_derivMetricTensor (hb : ∀ x (v w : V x), b x v w = inner ℝ v w) :
    cov.derivBilinearTensor b = cov.derivMetricTensor := by
  have hpair (σ τ : Π x : M, V x) :
      (fun y ↦ b y (σ y) (τ y)) = fun y ↦ inner ℝ (σ y) (τ y) :=
    funext fun y ↦ hb y _ _
  funext x
  ext σ₀ τ₀ v
  rw [cov.derivBilinearTensor_apply_eq_extend (fun σ τ hσ hτ ↦ hpair σ τ ▸ hσ.inner_bundle hτ),
    derivMetricTensor_apply_eq_extend, hpair, hb, hb]

/-- A covariant derivative on a `C¹` Riemannian bundle is compatible with the metric exactly when
the covariant derivative of the inner product, viewed as a field of bilinear forms, vanishes. -/
theorem isMetricCompatible_iff_derivBilinearTensor_eq_zero
    (hb : ∀ x (v w : V x), b x v w = inner ℝ v w) :
    cov.IsMetricCompatible ↔ ∀ x, cov.derivBilinearTensor b x = 0 := by
  rw [isMetricCompatible_iff_derivMetricTensor_eq_zero]
  rw [cov.derivBilinearTensor_eq_derivMetricTensor hb]
  exact ⟨fun h x ↦ congrFun h x, fun h ↦ funext h⟩

variable {cov} in
/-- For a metric-compatible connection, the covariant derivative of a constant multiple
`c ⟪·, ·⟫` of the inner product vanishes. -/
theorem IsMetricCompatible.derivBilinearTensor_eq_zero_of_eq_mul_inner
    (hcov : cov.IsMetricCompatible) (c : ℝ) (hb : ∀ x (v w : V x), b x v w = c * inner ℝ v w)
    (x : M) : cov.derivBilinearTensor b x = 0 := by
  have hpair (σ τ : Π x : M, V x) :
      (fun y ↦ b y (σ y) (τ y)) = fun y ↦ c * inner ℝ (σ y) (τ y) :=
    funext fun y ↦ hb y _ _
  ext σ₀ τ₀ v
  have hg := congr($(isMetricCompatible_iff_derivMetricTensor_eq_zero.mp hcov) x σ₀ τ₀ v)
  rw [derivMetricTensor_apply_eq_extend] at hg
  rw [cov.derivBilinearTensor_apply_eq_extend (fun σ τ hσ hτ ↦ hpair σ τ ▸
      mdifferentiableAt_const.mul (hσ.inner_bundle hτ)), hpair,
    mvfderiv_fun_mul mdifferentiableAt_const
      ((mdifferentiableAt_extend I F σ₀).inner_bundle (mdifferentiableAt_extend I F τ₀)), hb, hb]
  simp only [mvfderiv_const, add_apply, smul_apply, smul_eq_mul, zero_apply,
    mul_zero, add_zero] at hg ⊢
  linear_combination c * hg

end Riemannian

end CovariantDerivative
