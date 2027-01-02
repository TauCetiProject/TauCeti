/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.PDE.Vortex.Deformation
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The gauge-fixed vortex operator at a general field

This file continues `TauCeti.Analysis.PDE.Vortex.Deformation`, in the same coordinates: a field
`x = (A₁, A₂, p, q)` represents `a = i (A₁ ds + A₂ dt)` and `α = 2 (p + i q)`, and the coefficient
metric `|b|² + |δα|² / 4` on variations is the Euclidean metric. The infinitesimal gauge action
`d₀ = gaugeDirection x` sends a real phase `f` to `(-∂₁ f, -∂₂ f, -q f, p f)`, and its formal
`L²` adjoint is

  `d₀* y = ∂₁ y₀ + ∂₂ y₁ + p y₃ - q y₂` (`gaugeAdjoint`).

The gauge-fixed operator `L_x = d₀* ⊕ d₁` (`gaugeFixedOperator`) puts this gauge-fixing row in
front of the three rows of `linearizedEquation`, and `gaugeFixedAdjoint` is its formal adjoint
`L_x*` for the Euclidean metrics on fields and on `ℝ ⊕ ℝ ⊕ ℂ`. At the vacuum they are the operators
`vacuumOperator` and `vacuumAdjoint` (`gaugeFixedOperator_vacuumField`,
`gaugeFixedAdjoint_vacuumField`).

Principal symbols, Leibniz rules, and the interpolation defect `equation_lineMap` are in
`TauCeti.Analysis.PDE.Vortex.Gauge.Symbol`; the pointwise Weitzenböck formulas for `L_x L_x*` and
`L_x* L_x` are in `TauCeti.Analysis.PDE.Vortex.Gauge.Weitzenbock`; integration by parts and the
equivalence of `C¹` weak and classical solutions are in
`TauCeti.Analysis.PDE.Vortex.Gauge.IntegrationByParts`.

## Main results

* `gaugeFixedOperator_eq_gaugeFixedFirstOrder_add`: `L_x y` splits as its constant-coefficient
  first-order part `gaugeFixedFirstOrder`, applied to the gradients of the coordinates of `y`, plus
  its zeroth-order part `gaugeFixedZerothOrder`, bilinear in the values of `x` and `y`.
* `gaugeFixedAdjoint_eq_gaugeFixedAdjointFirstOrder_add`: likewise `L_x* η` splits as
  `gaugeFixedAdjointFirstOrder` of the gradients plus `gaugeFixedAdjointZerothOrder`, the
  transpose of the zeroth-order part of `L_x` (`inner_gaugeFixedAdjointZerothOrder`).
* `gaugeAdjoint_gaugeDirection`: `d₀* d₀ f = -Δ f + (|α|² / 4) f` pointwise, at every field.
* `gaugeFixedOperator_eq_add_gaugeFixedZerothOrder`: `L_x` is `L_x'` plus multiplication by
  `gaugeFixedZerothOrder (x z - x' z)`; with `x' = vacuumField`, `L_x` is the vacuum operator
  plus this zeroth-order term.
* `inner_gaugeFixedAdjoint_eq_add_inner_gaugeFixedZerothOrder`: `L_x*` is `L_x'*` plus the
  transpose of `L_x - L_x'`.
* `inner_gaugeFixedOperator_eq_add_inner_toEuclideanLin_transpose`: tested against a value `v`,
  `L_x - L_x'` moves to `v` as the transposed matrix, which is `L_x* - L_x'*`.
* `gaugeFixedKernel x`: the kernel of `L_x` on `C²` square-integrable variations, a real
  subspace. Its elements are continuous, so taking `L²` classes embeds it in `L²(ℂ; ℝ⁴)`
  (`gaugeFixedKernelToLp`, `gaugeFixedKernelToLp_injective`, `norm_gaugeFixedKernelToLp`).

These are smooth differential expressions; no completed field space, Fredholm property or
cokernel statement is asserted.

## References

* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980.
* C. H. Taubes, *Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations*,
  Comm. Math. Phys. 72 (1980), 277--292.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Complex MeasureTheory
open scoped Laplacian InnerProductSpace RealInnerProductSpace Gradient

/-- The formal `L²` adjoint `d₀*` of the infinitesimal gauge action `gaugeDirection x`, applied to
a variation `y`: `d₀* y = ∂₁ y₀ + ∂₂ y₁ + p y₃ - q y₂`. See `integral_mul_gaugeAdjoint`. -/
def gaugeAdjoint (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) : ℝ :=
  fderiv ℝ (fun w ↦ y w 0) z 1 + fderiv ℝ (fun w ↦ y w 1) z I + x z 2 * y z 3 - x z 3 * y z 2

/-- The gauge-fixed linearization `L_x = d₀* ⊕ d₁` of the vortex equation at the field `x`: the
gauge-fixing row `gaugeAdjoint x y` followed by the three rows of `linearizedEquation x y`. -/
def gaugeFixedOperator (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    EuclideanSpace ℝ (Fin 4) :=
  !₂[gaugeAdjoint x y z, linearizedEquation x y z 0, linearizedEquation x y z 1,
    linearizedEquation x y z 2]

/-- The formal `L²` adjoint `L_x*` of `gaugeFixedOperator x`, for the Euclidean metrics on the
coordinates of variations and of `ℝ ⊕ ℝ ⊕ ℂ`. See `integral_inner_gaugeFixedOperator`. -/
def gaugeFixedAdjoint (x η : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    EuclideanSpace ℝ (Fin 4) :=
  !₂[-fderiv ℝ (fun w ↦ η w 0) z 1 - fderiv ℝ (fun w ↦ η w 1) z I +
      x z 2 * η z 3 - x z 3 * η z 2,
    -fderiv ℝ (fun w ↦ η w 0) z I + fderiv ℝ (fun w ↦ η w 1) z 1 -
      x z 2 * η z 2 - x z 3 * η z 3,
    -fderiv ℝ (fun w ↦ η w 2) z 1 - fderiv ℝ (fun w ↦ η w 3) z I -
      x z 1 * η z 2 + x z 0 * η z 3 - x z 3 * η z 0 + x z 2 * η z 1,
    -fderiv ℝ (fun w ↦ η w 3) z 1 + fderiv ℝ (fun w ↦ η w 2) z I -
      x z 0 * η z 2 - x z 1 * η z 3 + x z 2 * η z 0 + x z 3 * η z 1]

/-- The defining formula of `d₀*`. -/
@[simp]
theorem gaugeAdjoint_def (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    gaugeAdjoint x y z = fderiv ℝ (fun w ↦ y w 0) z 1 + fderiv ℝ (fun w ↦ y w 1) z I +
      x z 2 * y z 3 - x z 3 * y z 2 := by
  rfl

/-- The gauge-fixing row of `L_x`. -/
@[simp]
theorem gaugeFixedOperator_apply_zero (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    gaugeFixedOperator x y z 0 = gaugeAdjoint x y z := by
  rfl

/-- The curvature row of `L_x`. -/
@[simp]
theorem gaugeFixedOperator_apply_one (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    gaugeFixedOperator x y z 1 = linearizedEquation x y z 0 := by
  rfl

/-- The real `∂bar` row of `L_x`. -/
@[simp]
theorem gaugeFixedOperator_apply_two (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    gaugeFixedOperator x y z 2 = linearizedEquation x y z 1 := by
  rfl

/-- The imaginary `∂bar` row of `L_x`. -/
@[simp]
theorem gaugeFixedOperator_apply_three (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    gaugeFixedOperator x y z 3 = linearizedEquation x y z 2 := by
  rfl

/-- The rows of `L_x` after the gauge-fixing row are those of the linearized equation. -/
@[simp]
theorem gaugeFixedOperator_apply_succ (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) (i : Fin 3) :
    gaugeFixedOperator x y z i.succ = linearizedEquation x y z i := by
  fin_cases i <;> rfl

/-- The first connection component of `L_x*`. -/
@[simp]
theorem gaugeFixedAdjoint_apply_zero (x η : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    gaugeFixedAdjoint x η z 0 = -fderiv ℝ (fun w ↦ η w 0) z 1 - fderiv ℝ (fun w ↦ η w 1) z I +
      x z 2 * η z 3 - x z 3 * η z 2 := by
  rfl

/-- The second connection component of `L_x*`. -/
@[simp]
theorem gaugeFixedAdjoint_apply_one (x η : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    gaugeFixedAdjoint x η z 1 = -fderiv ℝ (fun w ↦ η w 0) z I + fderiv ℝ (fun w ↦ η w 1) z 1 -
      x z 2 * η z 2 - x z 3 * η z 3 := by
  rfl

/-- The real section component of `L_x*`. -/
@[simp]
theorem gaugeFixedAdjoint_apply_two (x η : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    gaugeFixedAdjoint x η z 2 = -fderiv ℝ (fun w ↦ η w 2) z 1 - fderiv ℝ (fun w ↦ η w 3) z I -
      x z 1 * η z 2 + x z 0 * η z 3 - x z 3 * η z 0 + x z 2 * η z 1 := by
  rfl

/-- The imaginary section component of `L_x*`. -/
@[simp]
theorem gaugeFixedAdjoint_apply_three (x η : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    gaugeFixedAdjoint x η z 3 = -fderiv ℝ (fun w ↦ η w 3) z 1 + fderiv ℝ (fun w ↦ η w 2) z I -
      x z 0 * η z 2 - x z 1 * η z 3 + x z 2 * η z 0 + x z 3 * η z 1 := by
  rfl

/-- `d₀*` preserves addition of variations differentiable at the point. -/
theorem gaugeAdjoint_add (x : ℂ → EuclideanSpace ℝ (Fin 4)) {y v : ℂ → EuclideanSpace ℝ (Fin 4)}
    {z : ℂ} (hy : DifferentiableAt ℝ y z) (hv : DifferentiableAt ℝ v z) :
    gaugeAdjoint x (y + v) z = gaugeAdjoint x y z + gaugeAdjoint x v z := by
  have hyi (i : Fin 4) : DifferentiableAt ℝ (fun w ↦ y w i) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z hy :)
  have hvi (i : Fin 4) : DifferentiableAt ℝ (fun w ↦ v w i) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z hv :)
  simp [fderiv_fun_add, hyi, hvi]
  ring

/-- `d₀*` preserves differences of variations whose connection coordinates are differentiable at
the point; these are the only coordinates it differentiates. -/
theorem gaugeAdjoint_sub (x : ℂ → EuclideanSpace ℝ (Fin 4)) {y v : ℂ → EuclideanSpace ℝ (Fin 4)}
    {z : ℂ} (hy₀ : DifferentiableAt ℝ (fun w ↦ y w 0) z)
    (hy₁ : DifferentiableAt ℝ (fun w ↦ y w 1) z) (hv₀ : DifferentiableAt ℝ (fun w ↦ v w 0) z)
    (hv₁ : DifferentiableAt ℝ (fun w ↦ v w 1) z) :
    gaugeAdjoint x (y - v) z = gaugeAdjoint x y z - gaugeAdjoint x v z := by
  simp [fderiv_fun_sub hy₀ hv₀, fderiv_fun_sub hy₁ hv₁]
  ring

/-- `d₀*` commutes with real scalar multiplication of variations. -/
theorem gaugeAdjoint_smul (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (t : ℝ) (z : ℂ) :
    gaugeAdjoint x (t • y) z = t * gaugeAdjoint x y z := by
  have hd (i : Fin 4) : fderiv ℝ (fun w ↦ t * y w i) z = t • fderiv ℝ (fun w ↦ y w i) z :=
    congrFun (fderiv_const_smul_field t) z
  simp [hd]
  ring

/-- `L_x` preserves addition of variations differentiable at the point. -/
theorem gaugeFixedOperator_add (x : ℂ → EuclideanSpace ℝ (Fin 4))
    {y v : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ} (hy : DifferentiableAt ℝ y z)
    (hv : DifferentiableAt ℝ v z) :
    gaugeFixedOperator x (y + v) z = gaugeFixedOperator x y z + gaugeFixedOperator x v z := by
  have hyi (i : Fin 4) : DifferentiableAt ℝ (fun w ↦ y w i) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z hy :)
  have hvi (i : Fin 4) : DifferentiableAt ℝ (fun w ↦ v w i) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z hv :)
  have hL := linearizedEquation_add x hyi hvi
  ext i
  fin_cases i
  · simp [-gaugeAdjoint_def, gaugeAdjoint_add x hy hv]
  all_goals simp [hL]

/-- `L_x y` at a point depends only on the germ of the variation `y` there. -/
theorem gaugeFixedOperator_congr_nhds (x : ℂ → EuclideanSpace ℝ (Fin 4))
    {y v : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ} (h : y =ᶠ[nhds z] v) :
    gaugeFixedOperator x y z = gaugeFixedOperator x v z := by
  have hi (i : Fin 4) : (fun w ↦ y w i) =ᶠ[nhds z] fun w ↦ v w i :=
    h.mono fun w hw ↦ by simp only [hw]
  ext i
  fin_cases i <;>
    simp [-gaugeAdjoint_def, gaugeAdjoint, linearizedEquation_apply_zero,
      linearizedEquation_apply_one, linearizedEquation_apply_two, h.eq_of_nhds, (hi _).fderiv_eq]

/-- `L_x` commutes with real scalar multiplication of variations. -/
theorem gaugeFixedOperator_smul (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (t : ℝ) (z : ℂ) :
    gaugeFixedOperator x (t • y) z = t • gaugeFixedOperator x y z := by
  have hL := linearizedEquation_smul x y t z
  ext i
  fin_cases i
  · simp [-gaugeAdjoint_def, gaugeAdjoint_smul x y t z]
  all_goals simp [hL]

/-- `L_x` preserves differences of variations differentiable at the point. -/
theorem gaugeFixedOperator_sub (x : ℂ → EuclideanSpace ℝ (Fin 4))
    {y v : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ} (hy : DifferentiableAt ℝ y z)
    (hv : DifferentiableAt ℝ v z) :
    gaugeFixedOperator x (y - v) z = gaugeFixedOperator x y z - gaugeFixedOperator x v z := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v, gaugeFixedOperator_add x hy (hv.const_smul _),
    gaugeFixedOperator_smul, neg_one_smul, sub_eq_add_neg]

/-- `L_x` sends the zero variation to zero. -/
@[simp]
theorem gaugeFixedOperator_zero (x : ℂ → EuclideanSpace ℝ (Fin 4)) :
    gaugeFixedOperator x 0 = 0 := by
  funext z
  simpa using gaugeFixedOperator_smul x 0 0 z

/-- `L_x*` preserves addition of arguments differentiable at the point. -/
theorem gaugeFixedAdjoint_add (x : ℂ → EuclideanSpace ℝ (Fin 4))
    {η ν : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ} (hη : DifferentiableAt ℝ η z)
    (hν : DifferentiableAt ℝ ν z) :
    gaugeFixedAdjoint x (η + ν) z = gaugeFixedAdjoint x η z + gaugeFixedAdjoint x ν z := by
  have hηi (i : Fin 4) : DifferentiableAt ℝ (fun w ↦ η w i) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z hη :)
  have hνi (i : Fin 4) : DifferentiableAt ℝ (fun w ↦ ν w i) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z hν :)
  ext i
  fin_cases i <;> simp [fderiv_fun_add, hηi, hνi] <;> ring

/-- `L_x*` commutes with real scalar multiplication. -/
theorem gaugeFixedAdjoint_smul (x η : ℂ → EuclideanSpace ℝ (Fin 4)) (t : ℝ) (z : ℂ) :
    gaugeFixedAdjoint x (t • η) z = t • gaugeFixedAdjoint x η z := by
  have hd (i : Fin 4) : fderiv ℝ (fun w ↦ t * η w i) z = t • fderiv ℝ (fun w ↦ η w i) z :=
    congrFun (fderiv_const_smul_field t) z
  ext i
  fin_cases i <;> simp [hd] <;> ring

/-- `L_x*` sends zero to zero. -/
@[simp]
theorem gaugeFixedAdjoint_zero (x : ℂ → EuclideanSpace ℝ (Fin 4)) :
    gaugeFixedAdjoint x 0 = 0 := by
  funext z
  simpa using gaugeFixedAdjoint_smul x 0 0 z

/-- `L_x* η` at a point depends only on the germ of `η` there. -/
theorem gaugeFixedAdjoint_congr_nhds (x : ℂ → EuclideanSpace ℝ (Fin 4))
    {η ν : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ} (h : η =ᶠ[nhds z] ν) :
    gaugeFixedAdjoint x η z = gaugeFixedAdjoint x ν z := by
  have hi (i : Fin 4) : (fun w ↦ η w i) =ᶠ[nhds z] fun w ↦ ν w i :=
    h.mono fun w hw ↦ by simp only [hw]
  ext i
  fin_cases i <;> simp [h.eq_of_nhds, (hi _).fderiv_eq]

/-- The coefficient matrix of the zeroth-order part of the gauge-fixed operator at a field with
value `w`. It is linear in `w`, and `L_x - L₀` is multiplication by the matrix at
`x z - vacuumField z` (`gaugeFixedOperator_eq_add_gaugeFixedZerothOrder`). -/
@[expose] def gaugeFixedZerothOrderMatrix (w : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, -w 3, w 2; 0, 0, w 2, w 3; -w 3, -w 2, -w 1, -w 0; w 2, -w 3, w 0, -w 1]

/-- The zeroth-order part of the gauge-fixed operator `L_x`, as a bilinear map of the value `w` of
the field and the value `v` of the variation: the matrix `gaugeFixedZerothOrderMatrix w` applied
to `v`. These are the terms of `L_x y` without derivatives of `y`
(`gaugeFixedOperator_eq_gaugeFixedFirstOrder_add`), and `L_x - L₀` is multiplication by
`gaugeFixedZerothOrder (x z - vacuumField z)`. -/
def gaugeFixedZerothOrder :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap <|
    (LinearMap.toContinuousLinearMap :
        (EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ≃ₗ[ℝ]
          (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))).toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ (fun w v : EuclideanSpace ℝ (Fin 4) ↦
        WithLp.toLp 2 fun i ↦ ∑ j, gaugeFixedZerothOrderMatrix w i j * v j)
        (fun _ _ _ ↦ by
          ext i; fin_cases i <;> simp [gaugeFixedZerothOrderMatrix, Fin.sum_univ_four] <;> ring)
        (fun _ _ _ ↦ by
          ext i; fin_cases i <;> simp [gaugeFixedZerothOrderMatrix, Fin.sum_univ_four] <;> ring)
        (fun _ _ _ ↦ by
          ext i; fin_cases i <;> simp [gaugeFixedZerothOrderMatrix, Fin.sum_univ_four] <;> ring)
        (fun _ _ _ ↦ by
          ext i; fin_cases i <;> simp [gaugeFixedZerothOrderMatrix, Fin.sum_univ_four] <;> ring)

/-- The defining formula of `gaugeFixedZerothOrder`. -/
@[simp] theorem gaugeFixedZerothOrder_apply (w v : EuclideanSpace ℝ (Fin 4)) :
    gaugeFixedZerothOrder w v =
      WithLp.toLp 2 fun i ↦ ∑ j, gaugeFixedZerothOrderMatrix w i j * v j :=
  (rfl)

/-- The adjoint of the zeroth-order part `Z(w, ·)` at a value `w` is multiplication by the
transpose of the matrix `gaugeFixedZerothOrderMatrix w`. -/
@[simp] theorem adjoint_gaugeFixedZerothOrder_apply (w y : EuclideanSpace ℝ (Fin 4)) :
    ContinuousLinearMap.adjoint (gaugeFixedZerothOrder w) y =
      WithLp.toLp 2 fun i ↦ ∑ j, gaugeFixedZerothOrderMatrix w j i * y j := by
  ext i
  have h := EuclideanSpace.inner_single_right i (1 : ℝ)
    (ContinuousLinearMap.adjoint (gaugeFixedZerothOrder w) y)
  simp only [one_mul, conj_trivial] at h
  rw [← h, ContinuousLinearMap.adjoint_inner_left]
  simp only [gaugeFixedZerothOrder_apply, PiLp.single_apply, mul_comm, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]

/-- The first-order part of the gauge-fixed operator `L_x`, as a linear map of the gradients
`g j = ∇y_j` of the four coordinates of the variation. Along the frame `(∂₁, ∂₂) = (1, i)`,
`∂_k y_j = ⟪g j, e_k⟫`, and the rows are `∂₁y₀ + ∂₂y₁`, `∂₂y₀ - ∂₁y₁`, `∂₁y₂ - ∂₂y₃` and
`∂₁y₃ + ∂₂y₂`. -/
def gaugeFixedFirstOrder : (Fin 4 → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g ↦ !₂[⟪g 0, 1⟫_ℝ + ⟪g 1, I⟫_ℝ, ⟪g 0, I⟫_ℝ - ⟪g 1, 1⟫_ℝ,
        ⟪g 2, 1⟫_ℝ - ⟪g 3, I⟫_ℝ, ⟪g 3, 1⟫_ℝ + ⟪g 2, I⟫_ℝ]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [inner_add_left] <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- The defining formula of `gaugeFixedFirstOrder`. -/
@[simp] theorem gaugeFixedFirstOrder_apply (g : Fin 4 → ℂ) :
    gaugeFixedFirstOrder g = !₂[⟪g 0, 1⟫_ℝ + ⟪g 1, I⟫_ℝ, ⟪g 0, I⟫_ℝ - ⟪g 1, 1⟫_ℝ,
        ⟪g 2, 1⟫_ℝ - ⟪g 3, I⟫_ℝ, ⟪g 3, 1⟫_ℝ + ⟪g 2, I⟫_ℝ] :=
  (rfl)

/-- The gauge-fixed operator is the sum of its first-order part, applied to the gradients of
the coordinates of the variation, and its zeroth-order part. -/
theorem gaugeFixedOperator_eq_gaugeFixedFirstOrder_add (x y : ℂ → EuclideanSpace ℝ (Fin 4))
    (z : ℂ) :
    gaugeFixedOperator x y z =
      gaugeFixedFirstOrder (fun j ↦ ∇ (fun w ↦ y w j) z) + gaugeFixedZerothOrder (x z) (y z) := by
  ext i
  fin_cases i <;>
    simp [gaugeFixedFirstOrder_apply, gaugeFixedZerothOrder_apply, gaugeFixedZerothOrderMatrix,
      Fin.sum_univ_four, inner_gradient_left] <;> ring

/-- The first-order part of the formal adjoint `L_x*`, as a linear map of the gradients
`g j = ∇η_j` of the four coordinates of the test field. Along the frame `(∂₁, ∂₂) = (1, i)`,
`∂_k η_j = ⟪g j, e_k⟫`, and the rows are `-∂₁η₀ - ∂₂η₁`, `∂₁η₁ - ∂₂η₀`, `-∂₁η₂ - ∂₂η₃` and
`∂₂η₂ - ∂₁η₃`. -/
def gaugeFixedAdjointFirstOrder : (Fin 4 → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g ↦ !₂[-⟪g 0, 1⟫_ℝ - ⟪g 1, I⟫_ℝ, ⟪g 1, 1⟫_ℝ - ⟪g 0, I⟫_ℝ,
        -⟪g 2, 1⟫_ℝ - ⟪g 3, I⟫_ℝ, ⟪g 2, I⟫_ℝ - ⟪g 3, 1⟫_ℝ]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [inner_add_left] <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- The defining formula of `gaugeFixedAdjointFirstOrder`. -/
@[simp] theorem gaugeFixedAdjointFirstOrder_apply (g : Fin 4 → ℂ) :
    gaugeFixedAdjointFirstOrder g = !₂[-⟪g 0, 1⟫_ℝ - ⟪g 1, I⟫_ℝ, ⟪g 1, 1⟫_ℝ - ⟪g 0, I⟫_ℝ,
        -⟪g 2, 1⟫_ℝ - ⟪g 3, I⟫_ℝ, ⟪g 2, I⟫_ℝ - ⟪g 3, 1⟫_ℝ] :=
  (rfl)

/-- The zeroth-order part of the formal adjoint `L_x*`, as a bilinear map of the value `w` of the
field and the value `v` of the test field: the adjoint of the zeroth-order part
`gaugeFixedZerothOrder w` of `L_x` (`inner_gaugeFixedAdjointZerothOrder`), whose matrix is the
transpose of `gaugeFixedZerothOrderMatrix w` (`gaugeFixedAdjointZerothOrder_apply`). -/
def gaugeFixedAdjointZerothOrder :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ ContinuousLinearMap.adjoint (gaugeFixedZerothOrder w)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }

/-- The zeroth-order part of `L_x*` is the transpose of the zeroth-order part of `L_x`. -/
theorem inner_gaugeFixedAdjointZerothOrder (w u v : EuclideanSpace ℝ (Fin 4)) :
    ⟪gaugeFixedAdjointZerothOrder w u, v⟫ = ⟪u, gaugeFixedZerothOrder w v⟫ :=
  ContinuousLinearMap.adjoint_inner_left (gaugeFixedZerothOrder w) v u

/-- The zeroth-order part of `L_x*` is multiplication by the transpose of
`gaugeFixedZerothOrderMatrix w`. -/
@[simp] theorem gaugeFixedAdjointZerothOrder_apply (w v : EuclideanSpace ℝ (Fin 4)) :
    gaugeFixedAdjointZerothOrder w v =
      WithLp.toLp 2 fun i ↦ ∑ j, gaugeFixedZerothOrderMatrix w j i * v j := by
  ext i
  have h := inner_gaugeFixedAdjointZerothOrder w v (EuclideanSpace.single i 1)
  simp only [EuclideanSpace.inner_single_right, one_mul, conj_trivial] at h
  simp [h, PiLp.inner_apply, mul_comm]

open ContinuousLinearMap in
/-- Taking the adjoint in the second argument of the zeroth-order term of `L_x` gives the
zeroth-order term of `L_x*` as a bilinear map. -/
@[simp] theorem adjointRealCLM_comp_gaugeFixedZerothOrder :
    adjointRealCLM ∘L gaugeFixedZerothOrder = gaugeFixedAdjointZerothOrder := by
  ext w v : 2
  simp

/-- The formal adjoint is the sum of its first-order part, applied to the gradients of the
coordinates of the test field, and its zeroth-order part. -/
theorem gaugeFixedAdjoint_eq_gaugeFixedAdjointFirstOrder_add (x η : ℂ → EuclideanSpace ℝ (Fin 4))
    (z : ℂ) :
    gaugeFixedAdjoint x η z =
      gaugeFixedAdjointFirstOrder (fun j ↦ ∇ (fun w ↦ η w j) z) +
        gaugeFixedAdjointZerothOrder (x z) (η z) := by
  ext i
  fin_cases i <;>
    simp [gaugeFixedAdjointFirstOrder_apply, gaugeFixedAdjointZerothOrder_apply,
      gaugeFixedZerothOrderMatrix, Fin.sum_univ_four, inner_gradient_left] <;> ring

/-- The infinitesimal gauge action `d₀ f` is differentiable at a point where the phase `f` is
`C²` and the section coordinates of the field are differentiable. -/
theorem differentiableAt_gaugeDirection {x : ℂ → EuclideanSpace ℝ (Fin 4)} {f : ℂ → ℝ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) (hx₂ : DifferentiableAt ℝ (fun w ↦ x w 2) z)
    (hx₃ : DifferentiableAt ℝ (fun w ↦ x w 3) z) :
    DifferentiableAt ℝ (gaugeDirection x f) z := by
  have hdf (v : ℂ) : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w v) z :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const v)
  have hf' : DifferentiableAt ℝ f z := hf.differentiableAt two_ne_zero
  refine differentiableAt_euclidean.2 fun i ↦ ?_
  fin_cases i
  · simpa using (hdf 1).neg
  · simpa using (hdf I).neg
  · simpa using (hf'.fun_mul hx₃).neg
  · simpa using hf'.fun_mul hx₂

/-- **The gauge Laplacian**: at every field, `d₀* d₀ f = -Δ f + (|α|² / 4) f`, where
`|α|² / 4 = p² + q²`. No regularity of the field is needed. -/
theorem gaugeAdjoint_gaugeDirection (x : ℂ → EuclideanSpace ℝ (Fin 4)) {f : ℂ → ℝ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) :
    gaugeAdjoint x (gaugeDirection x f) z = -Δ f z + (x z 2 ^ 2 + x z 3 ^ 2) * f z := by
  have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  simp [laplacian_eq_sum_fderiv_fderiv_apply orthonormalBasisOneI hdf,
    Fin.sum_univ_two, fderiv_fun_neg]
  ring

section Vacuum

open scoped SchwartzMap LineDeriv

/-- At the vacuum, the gauge-fixed operator is `vacuumOperator`. -/
theorem gaugeFixedOperator_vacuumField (y : 𝓢(ℂ, EuclideanSpace ℝ (Fin 4))) (z : ℂ) :
    gaugeFixedOperator vacuumField y z = vacuumOperator y z := by
  ext i
  fin_cases i <;> simp [SchwartzMap.fderiv_apply_eq_lineDerivOp_apply] <;> ring

/-- At the vacuum, the formal adjoint of the gauge-fixed operator is `vacuumAdjoint`. -/
theorem gaugeFixedAdjoint_vacuumField (η : 𝓢(ℂ, EuclideanSpace ℝ (Fin 4))) (z : ℂ) :
    gaugeFixedAdjoint vacuumField η z = vacuumAdjoint η z := by
  ext i
  fin_cases i <;> simp [SchwartzMap.fderiv_apply_eq_lineDerivOp_apply] <;> ring

end Vacuum

section ZerothOrder

/-- `gaugeFixedZerothOrder w` is the Euclidean linear map of the matrix
`gaugeFixedZerothOrderMatrix w`. -/
theorem gaugeFixedZerothOrder_eq_toEuclideanLin (w v : EuclideanSpace ℝ (Fin 4)) :
    gaugeFixedZerothOrder w v = (gaugeFixedZerothOrderMatrix w).toEuclideanLin v := by
  ext i
  simp [gaugeFixedZerothOrder_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- The gauge-fixed operators at two fields `x` and `x'` differ by multiplication by the
zeroth-order part `gaugeFixedZerothOrder (x z - x' z)`, pointwise and without any regularity of the
variation. With `x' = vacuumField`, `L_x` is the vacuum operator plus this zeroth-order term. -/
theorem gaugeFixedOperator_eq_add_gaugeFixedZerothOrder
    (x x' y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    gaugeFixedOperator x y z =
      gaugeFixedOperator x' y z + gaugeFixedZerothOrder (x z - x' z) (y z) := by
  ext i
  fin_cases i <;>
    simp [gaugeFixedOperator_apply_zero, gaugeFixedOperator_apply_one,
      gaugeFixedOperator_apply_two, gaugeFixedOperator_apply_three, gaugeAdjoint_def,
      linearizedEquation_apply_zero, linearizedEquation_apply_one, linearizedEquation_apply_two,
      gaugeFixedZerothOrder_apply, gaugeFixedZerothOrderMatrix, Fin.sum_univ_four] <;>
    ring

/-- Changing the field by at most `ε` at every point changes the gauge-fixed operator by at most
`‖Z‖ ε` times the variation in `Lᵖ`, where `Z` is its zeroth-order part
(`gaugeFixedOperator_eq_add_gaugeFixedZerothOrder`). -/
theorem eLpNorm_gaugeFixedOperator_le_add {p : ENNReal} (hp : 1 ≤ p)
    {x x' y : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : Continuous x) (hx' : Continuous x')
    (hy : Continuous y) {ε : ℝ} (hε : ∀ z, ‖x z - x' z‖ ≤ ε) :
    eLpNorm (gaugeFixedOperator x y) p ≤
      eLpNorm (gaugeFixedOperator x' y) p +
        ENNReal.ofReal (‖gaugeFixedZerothOrder‖ * ε) * eLpNorm y p := by
  calc eLpNorm (gaugeFixedOperator x y) p
      = eLpNorm (gaugeFixedOperator x' y + fun z ↦
          (gaugeFixedZerothOrder (x z - x' z) (y z) : EuclideanSpace ℝ (Fin 4))) p :=
        by congr 1; funext z; exact gaugeFixedOperator_eq_add_gaugeFixedZerothOrder x x' y z
    _ ≤ eLpNorm (gaugeFixedOperator x' y) p +
          eLpNorm (fun z ↦ gaugeFixedZerothOrder (x z - x' z) (y z)) p := eLpNorm_add_le hp
    _ ≤ eLpNorm (gaugeFixedOperator x' y) p +
          ENNReal.ofReal (‖gaugeFixedZerothOrder‖ * ε) * eLpNorm y p := by
        refine add_le_add le_rfl (eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ (.of_forall fun z ↦ ?_) p)
        · exact (gaugeFixedZerothOrder.continuous₂.comp₂ (hx.sub hx') hy).aestronglyMeasurable
        · calc _ ≤ ‖gaugeFixedZerothOrder‖ * ‖x z - x' z‖ * ‖y z‖ :=
                gaugeFixedZerothOrder.le_opNorm₂ _ _
            _ ≤ _ := by gcongr; exact hε z

/-- The formal adjoints `L_x*` and `L_x'*` at two fields differ by the transpose of the
zeroth-order part of `L_x - L_x'`, pointwise and without any regularity of the test field. -/
theorem inner_gaugeFixedAdjoint_eq_add_inner_gaugeFixedZerothOrder
    (x x' η : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) (v : EuclideanSpace ℝ (Fin 4)) :
    ⟪v, gaugeFixedAdjoint x η z⟫ = ⟪v, gaugeFixedAdjoint x' η z⟫ +
      ⟪gaugeFixedZerothOrder (x z - x' z) v, η z⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_four, gaugeFixedAdjoint_apply_zero,
    gaugeFixedAdjoint_apply_one, gaugeFixedAdjoint_apply_two, gaugeFixedAdjoint_apply_three,
    gaugeFixedZerothOrder_apply, gaugeFixedZerothOrderMatrix, PiLp.sub_apply, RCLike.inner_apply,
    conj_trivial]
  simp
  ring

/-- The gauge-fixed operators `L_x` and `L_x'` at two fields, tested against a value `v`, differ by
the transposed matrix of the zeroth-order part of `L_x - L_x'`, applied to `v`, pointwise and
without any regularity of the variation. This transposed matrix is the zeroth-order part of
`L_x* - L_x'*`. -/
theorem inner_gaugeFixedOperator_eq_add_inner_toEuclideanLin_transpose
    (x x' y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) (v : EuclideanSpace ℝ (Fin 4)) :
    ⟪v, gaugeFixedOperator x y z⟫ = ⟪v, gaugeFixedOperator x' y z⟫ +
      ⟪(gaugeFixedZerothOrderMatrix (x z - x' z)).transpose.toEuclideanLin v, y z⟫ := by
  rw [gaugeFixedOperator_eq_add_gaugeFixedZerothOrder x x', inner_add_right,
    gaugeFixedZerothOrder_eq_toEuclideanLin, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

end ZerothOrder

section Continuity

variable {x y : ℂ → EuclideanSpace ℝ (Fin 4)}

/-- `d₀* y` is continuous for a continuous field and a `C¹` variation. -/
theorem continuous_gaugeAdjoint (hx : Continuous x) (hy : ContDiff ℝ 1 y) :
    Continuous (gaugeAdjoint x y) := by
  have (i : Fin 4) (v : ℂ) : Continuous fun z ↦ fderiv ℝ (fun w ↦ y w i) z v :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hy :).continuous_fderiv
      one_ne_zero).clm_apply continuous_const
  rw [funext (gaugeAdjoint_def x y)]
  fun_prop

/-- The formal adjoint is `Cⁿ` when the background is `Cⁿ` and the argument is `Cⁿ⁺¹`. -/
theorem contDiff_gaugeFixedAdjoint {n : WithTop ℕ∞}
    (hx : ContDiff ℝ n x) (hy : ContDiff ℝ (n + 1) y) :
    ContDiff ℝ n (gaugeFixedAdjoint x y) := by
  have hxi (i : Fin 4) : ContDiff ℝ n (fun z ↦ x z i) := contDiff_euclidean.mp hx i
  have hyi (i : Fin 4) : ContDiff ℝ (n + 1) (fun z ↦ y z i) := contDiff_euclidean.mp hy i
  have hd (i : Fin 4) (v : ℂ) : ContDiff ℝ n
      (fun z ↦ fderiv ℝ (fun w ↦ y w i) z v) :=
    ((hyi i).fderiv_right le_rfl).clm_apply contDiff_const
  have hv (i : Fin 4) : ContDiff ℝ n (fun z ↦ y z i) := (hyi i).of_le le_self_add
  have h₀ : ContDiff ℝ n (fun z ↦ gaugeFixedAdjoint x y z 0) := by
    simp only [gaugeFixedAdjoint_apply_zero]; fun_prop
  have h₁ : ContDiff ℝ n (fun z ↦ gaugeFixedAdjoint x y z 1) := by
    simp only [gaugeFixedAdjoint_apply_one]; fun_prop
  have h₂ : ContDiff ℝ n (fun z ↦ gaugeFixedAdjoint x y z 2) := by
    simp only [gaugeFixedAdjoint_apply_two]; fun_prop
  have h₃ : ContDiff ℝ n (fun z ↦ gaugeFixedAdjoint x y z 3) := by
    simp only [gaugeFixedAdjoint_apply_three]; fun_prop
  refine contDiff_euclidean.mpr fun i ↦ ?_
  fin_cases i
  exacts [h₀, h₁, h₂, h₃]

/-- `L_x* y` is continuous for a continuous field and a `C¹` argument. -/
theorem continuous_gaugeFixedAdjoint (hx : Continuous x) (hy : ContDiff ℝ 1 y) :
    Continuous (gaugeFixedAdjoint x y) :=
  (contDiff_gaugeFixedAdjoint (n := 0) (contDiff_zero.mpr hx) (by simpa using hy)).continuous

/-- Outside `tsupport y`, `L_x* y` vanishes, with no regularity assumption on the field. -/
theorem gaugeFixedAdjoint_eq_zero_of_notMem_tsupport {z : ℂ} (hz : z ∉ tsupport y) :
    gaugeFixedAdjoint x y z = 0 := by
  have hd (i : Fin 4) : fderiv ℝ (fun w ↦ y w i) z = 0 :=
    fderiv_of_notMem_tsupport ℝ fun h ↦
      hz (tsupport_comp_subset (g := fun v : EuclideanSpace ℝ (Fin 4) ↦ v i) (by simp) y h)
  ext i
  fin_cases i <;> simp [hd, image_eq_zero_of_notMem_tsupport hz]

/-- The formal adjoint preserves compact support, with no regularity assumption on the field. -/
theorem hasCompactSupport_gaugeFixedAdjoint (hy : HasCompactSupport y) :
    HasCompactSupport (gaugeFixedAdjoint x y) :=
  hy.mono' fun _ hz ↦ not_not.1 fun hn ↦ hz (gaugeFixedAdjoint_eq_zero_of_notMem_tsupport hn)

/-- `L_x* y` lies in every `Lᵖ` space, for a continuous field and a compactly supported `C¹`
argument. -/
theorem memLp_gaugeFixedAdjoint (hx : Continuous x) (hy : ContDiff ℝ 1 y)
    (hyc : HasCompactSupport y) {p : ENNReal} {μ : Measure ℂ} [IsFiniteMeasureOnCompacts μ] :
    MemLp (gaugeFixedAdjoint x y) p μ :=
  (continuous_gaugeFixedAdjoint hx hy).memLp_of_hasCompactSupport
    (hasCompactSupport_gaugeFixedAdjoint hyc)

/-- The gauge-fixed operator is `Cⁿ` when the background is `Cⁿ` and the argument is `Cⁿ⁺¹`. -/
theorem contDiff_gaugeFixedOperator {n : WithTop ℕ∞}
    (hx : ContDiff ℝ n x) (hy : ContDiff ℝ (n + 1) y) :
    ContDiff ℝ n (gaugeFixedOperator x y) := by
  have hxi (i : Fin 4) : ContDiff ℝ n (fun z ↦ x z i) := contDiff_euclidean.mp hx i
  have hyi (i : Fin 4) : ContDiff ℝ (n + 1) (fun z ↦ y z i) := contDiff_euclidean.mp hy i
  have hd (i : Fin 4) (v : ℂ) : ContDiff ℝ n
      (fun z ↦ fderiv ℝ (fun w ↦ y w i) z v) :=
    ((hyi i).fderiv_right le_rfl).clm_apply contDiff_const
  have hv (i : Fin 4) : ContDiff ℝ n (fun z ↦ y z i) := (hyi i).of_le le_self_add
  have h₀ : ContDiff ℝ n (fun z ↦ gaugeFixedOperator x y z 0) := by
    simp only [gaugeFixedOperator_apply_zero, gaugeAdjoint_def]; fun_prop
  have h₁ : ContDiff ℝ n (fun z ↦ gaugeFixedOperator x y z 1) := by
    simp only [gaugeFixedOperator_apply_one, linearizedEquation_apply_zero]; fun_prop
  have h₂ : ContDiff ℝ n (fun z ↦ gaugeFixedOperator x y z 2) := by
    simp only [gaugeFixedOperator_apply_two, linearizedEquation_apply_one]; fun_prop
  have h₃ : ContDiff ℝ n (fun z ↦ gaugeFixedOperator x y z 3) := by
    simp only [gaugeFixedOperator_apply_three, linearizedEquation_apply_two]; fun_prop
  refine contDiff_euclidean.mpr fun i ↦ ?_
  fin_cases i
  exacts [h₀, h₁, h₂, h₃]

/-- The gauge-fixed operator preserves compact support, with no regularity assumption on the
field. -/
theorem hasCompactSupport_gaugeFixedOperator (hy : HasCompactSupport y) :
    HasCompactSupport (gaugeFixedOperator x y) := by
  apply hy.mono'
  intro z hz
  by_contra hn
  have hd (i : Fin 4) : fderiv ℝ (fun w ↦ y w i) z = 0 :=
    fderiv_of_notMem_tsupport ℝ fun h ↦
      hn (tsupport_comp_subset (g := fun v : EuclideanSpace ℝ (Fin 4) ↦ v i) (by simp) y h)
  apply hz
  ext i
  fin_cases i <;>
    simp [gaugeFixedOperator_apply_zero, gaugeFixedOperator_apply_one,
      gaugeFixedOperator_apply_two, gaugeFixedOperator_apply_three, gaugeAdjoint_def,
      linearizedEquation_apply_zero, linearizedEquation_apply_one, linearizedEquation_apply_two,
      hd, image_eq_zero_of_notMem_tsupport hn]

/-- `L_x y` is continuous for a continuous field and a `C¹` argument. -/
theorem continuous_gaugeFixedOperator (hx : Continuous x) (hy : ContDiff ℝ 1 y) :
    Continuous (gaugeFixedOperator x y) :=
  (contDiff_gaugeFixedOperator (n := 0) (contDiff_zero.mpr hx) (by simpa using hy)).continuous

end Continuity

/-! ### The kernel -/

section Kernel

variable {x y : ℂ → EuclideanSpace ℝ (Fin 4)}

/-- The kernel of the gauge-fixed operator `L_x = d₀* ⊕ d₁` on `C²` square-integrable
variations. -/
def gaugeFixedKernel (x : ℂ → EuclideanSpace ℝ (Fin 4)) :
    Submodule ℝ (ℂ → EuclideanSpace ℝ (Fin 4)) where
  carrier := {y | ContDiff ℝ 2 y ∧ MemLp y 2 volume ∧ ∀ z, gaugeFixedOperator x y z = 0}
  add_mem' := by
    rintro y v ⟨hy, hy₂, hyk⟩ ⟨hv, hv₂, hvk⟩
    refine ⟨hy.add hv, hy₂.add hv₂, fun z ↦ ?_⟩
    rw [gaugeFixedOperator_add x (hy.differentiable (by simp) z) (hv.differentiable (by simp) z),
      hyk, hvk, add_zero]
  zero_mem' := ⟨contDiff_zero_fun, MemLp.zero, fun z ↦ by simp⟩
  smul_mem' := by
    rintro t y ⟨hy, hy₂, hyk⟩
    exact ⟨hy.const_smul t, hy₂.const_smul t, fun z ↦ by
      rw [gaugeFixedOperator_smul, hyk, smul_zero]⟩

@[simp]
theorem mem_gaugeFixedKernel :
    y ∈ gaugeFixedKernel x ↔
      ContDiff ℝ 2 y ∧ MemLp y 2 volume ∧ ∀ z, gaugeFixedOperator x y z = 0 :=
  Iff.rfl

/-- Elements of `gaugeFixedKernel x` are square integrable. -/
theorem memLp_of_mem_gaugeFixedKernel (hy : y ∈ gaugeFixedKernel x) : MemLp y 2 :=
  (mem_gaugeFixedKernel.1 hy).2.1

/-- Elements of `gaugeFixedKernel x` are continuous. -/
theorem continuous_of_mem_gaugeFixedKernel (hy : y ∈ gaugeFixedKernel x) : Continuous y :=
  (mem_gaugeFixedKernel.1 hy).1.continuous

/-- Elements of `gaugeFixedKernel x` satisfy the gauge-fixing condition `d₀* y = 0`. -/
theorem gaugeAdjoint_eq_zero_of_mem_gaugeFixedKernel (hy : y ∈ gaugeFixedKernel x) (z : ℂ) :
    gaugeAdjoint x y z = 0 := by
  rw [← gaugeFixedOperator_apply_zero, (mem_gaugeFixedKernel.1 hy).2.2 z, PiLp.zero_apply]

/-- The `L²` class of an element of `gaugeFixedKernel x`, as a real-linear map into
`L²(ℂ; ℝ⁴)`. -/
def gaugeFixedKernelToLp (x : ℂ → EuclideanSpace ℝ (Fin 4)) :
    gaugeFixedKernel x →ₗ[ℝ] Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ) where
  toFun y := (memLp_of_mem_gaugeFixedKernel y.property).toLp y
  map_add' y v :=
    MemLp.toLp_add (memLp_of_mem_gaugeFixedKernel y.property) (memLp_of_mem_gaugeFixedKernel
        v.property)
  map_smul' t y := MemLp.toLp_const_smul t (memLp_of_mem_gaugeFixedKernel y.property)

theorem gaugeFixedKernelToLp_apply (y : gaugeFixedKernel x) :
    gaugeFixedKernelToLp x y = (memLp_of_mem_gaugeFixedKernel y.property).toLp y := (rfl)

/-- The `L²` class of a kernel element agrees almost everywhere with the element. -/
theorem coeFn_gaugeFixedKernelToLp (y : gaugeFixedKernel x) :
    gaugeFixedKernelToLp x y =ᵐ[volume] y :=
  (memLp_of_mem_gaugeFixedKernel y.property).coeFn_toLp

/-- Postcomposition by an operator `T` of `ℝ⁴` sends the `L²` class of a kernel element `y` to that
of a kernel element `y'` with `T ∘ y = y'`. -/
theorem compLpL_gaugeFixedKernelToLp {x' : ℂ → EuclideanSpace ℝ (Fin 4)}
    (T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (y : gaugeFixedKernel x)
    (y' : gaugeFixedKernel x')
    (h : ∀ z, T ((y : ℂ → EuclideanSpace ℝ (Fin 4)) z) = (y' : ℂ → EuclideanSpace ℝ (Fin 4)) z) :
    T.compLpL 2 (volume : Measure ℂ) (gaugeFixedKernelToLp x y) = gaugeFixedKernelToLp x' y' := by
  refine Lp.ext ?_
  filter_upwards [T.coeFn_compLpL (gaugeFixedKernelToLp x y), coeFn_gaugeFixedKernelToLp y,
    coeFn_gaugeFixedKernelToLp y'] with z h₁ h₂ h₃
  rw [h₁, h₃, h₂, h]

/-- The `L²` norm of the class of a kernel element is the square root of the integral of its
squared pointwise norm. -/
theorem norm_gaugeFixedKernelToLp (y : gaugeFixedKernel x) :
    ‖gaugeFixedKernelToLp x y‖ = √(∫ z, ‖(y : ℂ → EuclideanSpace ℝ (Fin 4)) z‖ ^ 2) := by
  rw [gaugeFixedKernelToLp_apply, Lp.norm_toLp,
    (memLp_of_mem_gaugeFixedKernel y.property).eLpNorm_two_eq_ofReal_sqrt_integral,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- Elements of `gaugeFixedKernel x` are continuous, so they are determined by their `L²`
classes. -/
theorem gaugeFixedKernelToLp_injective (x : ℂ → EuclideanSpace ℝ (Fin 4)) :
    Function.Injective (gaugeFixedKernelToLp x) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦ Subtype.ext ?_
  have h := (coeFn_gaugeFixedKernelToLp y).symm.trans ((Lp.eq_zero_iff_ae_eq_zero).1 hy)
  exact ((continuous_of_mem_gaugeFixedKernel y.property).ae_eq_iff_eq volume continuous_const).1 h

end Kernel

end TauCeti.Vortex
