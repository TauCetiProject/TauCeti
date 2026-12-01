/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Analysis.PDE.Vortex.Deformation
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Distribution.TestFunction.Inner
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.IntegrationByParts
import TauCeti.LinearAlgebra.Trace.Complex
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual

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

## Main results

* `gaugeFixedOperator_eq_gaugeFixedFirstOrder_add`: `L_x y` splits as its constant-coefficient
  first-order part `gaugeFixedFirstOrder`, applied to the gradients of the coordinates of `y`, plus
  its zeroth-order part `gaugeFixedZerothOrder`, bilinear in the values of `x` and `y`.
* `gaugeFixedAdjoint_eq_gaugeFixedAdjointFirstOrder_add`: likewise `L_x* η` splits as
  `gaugeFixedAdjointFirstOrder` of the gradients plus `gaugeFixedAdjointZerothOrder`, the
  transpose of the zeroth-order part of `L_x` (`inner_gaugeFixedAdjointZerothOrder`).
* `gaugeAdjoint_gaugeDirection`: `d₀* d₀ f = -Δ f + (|α|² / 4) f` pointwise, at every field.
* `gaugeFixedOperator_fun_smul` and `gaugeFixedAdjoint_fun_smul`: the Leibniz rules of `L_x` and
  `L_x*` for a real weight, whose commutators are the principal symbols
  `gaugeFixedOperatorSymbol` and `gaugeFixedAdjointSymbol`; both symbols scale norms by the norm
  of the covector (`norm_sq_gaugeFixedOperatorSymbol`, `norm_sq_gaugeFixedAdjointSymbol`), and the
  adjoint symbol is minus the transpose of the operator symbol (`inner_gaugeFixedOperatorSymbol`).
* `norm_sq_gaugeFixedOperator_fun_smul_le`: the resulting Leibniz bound
  `|L_x (w y)|² ≤ 2 w² |L_x y|² + 2 |dw|² |y|²`.
* `linearizedEquation_fun_smul`: the Leibniz rule `d₁ (w y) = w d₁ y + σ(dw) y` of the linearized
  equation, whose symbol `linearizedEquationSymbol` is the last three rows of
  `gaugeFixedOperatorSymbol` (`gaugeFixedOperatorSymbol_apply_succ`). With the degree-two
  homogeneity `quadraticTerm_fun_smul`, it gives the exact defect of an interpolation
  `x + χ (y - x)` of two fields (`equation_lineMap`):
  `(1 - χ) equation x + χ equation y + σ(dχ) (y - x) + (χ² - χ) quadraticTerm (y - x)`.
* `gaugeFixedOperator_gaugeFixedAdjoint`: the pointwise Weitzenböck formula for `L_x L_x*` at
  every field, with the vortex defects `equation x` appearing explicitly. In complex notation,
  with `φ = α / 2`, `η = (ξ, ζ)`, `∇ = d + a` and the complex defect `E = ∂bar_a α`, it reads
  `L_x L_x* (ξ, ζ) = (-Δ ξ + |φ|² ξ + i (conj ζ) E, -Δ_a ζ + (*iF_a + |φ|²) ζ + i E (conj ξ))`.
* `gaugeFixedOperator_gaugeFixedAdjoint_of_equation_eq_zero`: at a point where the vortex
  equation holds, `L_x L_x* = (-Δ + |φ|²) ⊕ (-Δ_a + 1 / 8 + |φ|² / 2)`. Both summands are
  nonnegative Schrödinger operators, which is how the cokernel of `L_x` is shown to vanish at a
  vortex.
* `gaugeFixedAdjoint_gaugeFixedOperator`: the pointwise Weitzenböck formula for `L_x* L_x` at
  every field. In complex notation, with `κ = curvature x z` and the holomorphic derivative
  `∂_a φ`, it reads
  `L_x* L_x (ξ, ζ) = ((-Δ + |φ|²) ξ + K ζ, (-Δ_a + κ + |φ|²) ζ + Kᵀ ξ)`, where the real matrix
  `K` is built from the components of `2 ∂_a φ`; the defects `∂bar_a α` do not enter.
* `gaugeFixedAdjoint_gaugeFixedOperator_of_equation_eq_zero`: at a point where the vortex
  equation holds, `κ = |φ|² / 2 - 1 / 8` and `2 ∂_a φ = ∇₁ α`, so the section potential is
  `3 |φ|² / 2 - 1 / 8` and `K` is multiplication by `i conj (∇₁ α)`. Unlike `L_x L_x*`, this
  operator is not a sum of nonnegative Schrödinger operators, since the coupling `K` has no
  sign; small `|∇₁ α|` and `|α|` close to one suffice for it to be coercive.
* `gaugeFixedKernel x`: the kernel of `L_x` on `C²` square-integrable variations, a real
  subspace. Its elements are continuous, so taking `L²` classes embeds it in `L²(ℂ; ℝ⁴)`
  (`gaugeFixedKernelToLp`, `gaugeFixedKernelToLp_injective`, `norm_gaugeFixedKernelToLp`).
* `integral_mul_gaugeAdjoint` and `integral_inner_gaugeFixedOperator`: the integration-by-parts
  identities `∫ f d₀* y = ∫ ⟪d₀ f, y⟫` and `∫ ⟪L_x y, η⟫ = ∫ ⟪y, L_x* η⟫`, for `C¹` data with one
  factor compactly supported and any additive Haar measure. The first also holds without compact
  support when the currents `f y₀`, `f y₁` and their derivatives are integrable
  (`integral_mul_gaugeAdjoint_of_integrable`), in particular for differentiable data square
  integrable together with their first derivatives (`integral_mul_gaugeAdjoint_of_memLp`).
* `integral_inner_gaugeDirection_eq_zero`: `∫ ⟪d₀ u, y⟫ = 0` when `d₀* y = 0` and `u`, `d₀ u`,
  `y` are square integrable, with no support condition on `u`.
* `integrable_inner_gaugeFixedAdjoint` and `integral_inner_gaugeFixedAdjoint_eq_zero`: the
  pairing `⟪y, L_x* η⟫` with a compactly supported `C¹` field `η` is integrable, and it integrates
  to zero when `L_x y = 0`.
* `gaugeFixedOperator_ae_eq_of_integral_inner_gaugeFixedAdjoint_eq`: a `C¹` weak solution of
  `L_x y = g`, tested against smooth compactly supported fields, solves it almost everywhere, by
  integration by parts and the fundamental lemma of the calculus of variations
  (`TauCeti.ae_eq_of_forall_integral_inner_eq`).
* `forall_integral_inner_gaugeFixedAdjoint_eq_iff`: a `C¹` field is a weak solution of
  `L_x y = f`, for continuous `f`, exactly when it is a classical solution.
* `gaugeFixedOperator_eq_add_gaugeFixedZerothOrder`: `L_x` is `L_x'` plus multiplication by
  `gaugeFixedZerothOrder (x z - x' z)`; with `x' = vacuumField`, `L_x` is the vacuum operator
  plus this zeroth-order term.
* `inner_gaugeFixedAdjoint_eq_add_inner_gaugeFixedZerothOrder`: `L_x*` is `L_x'*` plus the
  transpose of `L_x - L_x'`.
* `inner_gaugeFixedOperator_eq_add_inner_toEuclideanLin_transpose`: tested against a value `v`,
  `L_x - L_x'` moves to `v` as the transposed matrix, which is `L_x* - L_x'*`.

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

/-- The principal symbol of the gauge-fixed vortex adjoint, acting on a real covector
and a target field value. It is independent of the vortex coefficients. -/
def gaugeFixedAdjointSymbol (d : ℂ →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  !₂[-d 1 * v 0 - d I * v 1, -d I * v 0 + d 1 * v 1,
    -d 1 * v 2 - d I * v 3, -d 1 * v 3 + d I * v 2]

/-- Coordinate formula for the principal symbol of the adjoint. -/
theorem gaugeFixedAdjointSymbol_def (d : ℂ →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    gaugeFixedAdjointSymbol d v =
      !₂[-d 1 * v 0 - d I * v 1, -d I * v 0 + d 1 * v 1,
        -d 1 * v 2 - d I * v 3, -d 1 * v 3 + d I * v 2] := (rfl)

/-- The first connection component of the adjoint symbol. -/
@[simp]
theorem gaugeFixedAdjointSymbol_apply_zero (d : ℂ →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) :
    gaugeFixedAdjointSymbol d v 0 = -d 1 * v 0 - d I * v 1 := (rfl)

/-- The second connection component of the adjoint symbol. -/
@[simp]
theorem gaugeFixedAdjointSymbol_apply_one (d : ℂ →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) :
    gaugeFixedAdjointSymbol d v 1 = -d I * v 0 + d 1 * v 1 := (rfl)

/-- The real section component of the adjoint symbol. -/
@[simp]
theorem gaugeFixedAdjointSymbol_apply_two (d : ℂ →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) :
    gaugeFixedAdjointSymbol d v 2 = -d 1 * v 2 - d I * v 3 := (rfl)

/-- The imaginary section component of the adjoint symbol. -/
@[simp]
theorem gaugeFixedAdjointSymbol_apply_three (d : ℂ →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) :
    gaugeFixedAdjointSymbol d v 3 = -d 1 * v 3 + d I * v 2 := (rfl)

/-- The adjoint symbol preserves squared norms up to the squared covector norm. -/
theorem norm_sq_gaugeFixedAdjointSymbol (d : ℂ →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) :
    ‖gaugeFixedAdjointSymbol d v‖ ^ 2 = ‖d‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [orthonormalBasisOneI.norm_dual]
  simp [gaugeFixedAdjointSymbol_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four,
    Fin.sum_univ_two, coe_orthonormalBasisOneI]
  ring

/-- The adjoint symbol is jointly continuous in the covector and the field value. -/
theorem continuous_gaugeFixedAdjointSymbol :
    Continuous fun p : (ℂ →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin 4) ↦
      gaugeFixedAdjointSymbol p.1 p.2 := by
  simp_rw [gaugeFixedAdjointSymbol_def]
  exact (PiLp.continuous_toLp 2 _).comp (by fun_prop)

/-- The adjoint symbol commutes with real scaling of the covector. -/
@[simp]
theorem gaugeFixedAdjointSymbol_smul_left (r : ℝ) (d : ℂ →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) :
    gaugeFixedAdjointSymbol (r • d) v = r • gaugeFixedAdjointSymbol d v := by
  ext i
  fin_cases i <;> simp <;> ring

/-- The adjoint symbol commutes with real scaling of the field value. -/
@[simp]
theorem gaugeFixedAdjointSymbol_smul_right (d : ℂ →L[ℝ] ℝ) (r : ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) :
    gaugeFixedAdjointSymbol d (r • v) = r • gaugeFixedAdjointSymbol d v := by
  ext i
  fin_cases i <;> simp <;> ring

/-- The adjoint's Leibniz rule for a real weight, with its exact symbol commutator. -/
theorem gaugeFixedAdjoint_fun_smul (x : ℂ → EuclideanSpace ℝ (Fin 4))
    {η : ℂ → EuclideanSpace ℝ (Fin 4)} {w : ℂ → ℝ} {z : ℂ}
    (hw : DifferentiableAt ℝ w z) (hη : DifferentiableAt ℝ η z) :
    gaugeFixedAdjoint x (fun t ↦ w t • η t) z =
      w z • gaugeFixedAdjoint x η z + gaugeFixedAdjointSymbol (fderiv ℝ w z) (η z) := by
  have hηi (i : Fin 4) : DifferentiableAt ℝ (fun t ↦ η t i) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z hη
  have hd (i : Fin 4) (v : ℂ) :
      fderiv ℝ (fun t ↦ w t * η t i) z v =
        fderiv ℝ w z v * η z i + w z * fderiv ℝ (fun t ↦ η t i) z v := by
    rw [fderiv_fun_mul hw (hηi i)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  ext i
  fin_cases i <;>
    simp [gaugeFixedAdjoint_apply_zero, gaugeFixedAdjoint_apply_one,
      gaugeFixedAdjoint_apply_two, gaugeFixedAdjoint_apply_three, hd] <;> ring

/-- The principal symbol of the gauge-fixed vortex operator, acting on a real covector and a field
value. It is independent of the vortex coefficients. -/
def gaugeFixedOperatorSymbol (d : ℂ →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  !₂[d 1 * v 0 + d I * v 1, d I * v 0 - d 1 * v 1, d 1 * v 2 - d I * v 3, d 1 * v 3 + d I * v 2]

/-- Coordinate formula for the principal symbol of the gauge-fixed operator. -/
theorem gaugeFixedOperatorSymbol_def (d : ℂ →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    gaugeFixedOperatorSymbol d v =
      !₂[d 1 * v 0 + d I * v 1, d I * v 0 - d 1 * v 1, d 1 * v 2 - d I * v 3,
        d 1 * v 3 + d I * v 2] := (rfl)

/-- The first connection component of the operator symbol. -/
@[simp]
theorem gaugeFixedOperatorSymbol_apply_zero (d : ℂ →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) :
    gaugeFixedOperatorSymbol d v 0 = d 1 * v 0 + d I * v 1 := (rfl)

/-- The second connection component of the operator symbol. -/
@[simp]
theorem gaugeFixedOperatorSymbol_apply_one (d : ℂ →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) :
    gaugeFixedOperatorSymbol d v 1 = d I * v 0 - d 1 * v 1 := (rfl)

/-- The real section component of the operator symbol. -/
@[simp]
theorem gaugeFixedOperatorSymbol_apply_two (d : ℂ →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) :
    gaugeFixedOperatorSymbol d v 2 = d 1 * v 2 - d I * v 3 := (rfl)

/-- The imaginary section component of the operator symbol. -/
@[simp]
theorem gaugeFixedOperatorSymbol_apply_three (d : ℂ →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) :
    gaugeFixedOperatorSymbol d v 3 = d 1 * v 3 + d I * v 2 := (rfl)

/-- The symbol of the gauge-fixed operator preserves squared norms up to the squared covector
norm. -/
theorem norm_sq_gaugeFixedOperatorSymbol (d : ℂ →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    ‖gaugeFixedOperatorSymbol d v‖ ^ 2 = ‖d‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [orthonormalBasisOneI.norm_dual]
  simp [gaugeFixedOperatorSymbol_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four,
    Fin.sum_univ_two, coe_orthonormalBasisOneI]
  ring

/-- The operator symbol commutes with real scaling of the covector. -/
@[simp]
theorem gaugeFixedOperatorSymbol_smul_left (r : ℝ) (d : ℂ →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) :
    gaugeFixedOperatorSymbol (r • d) v = r • gaugeFixedOperatorSymbol d v := by
  ext i
  fin_cases i <;> simp <;> ring

/-- The operator symbol commutes with real scaling of the field value. -/
@[simp]
theorem gaugeFixedOperatorSymbol_smul_right (d : ℂ →L[ℝ] ℝ) (r : ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) :
    gaugeFixedOperatorSymbol d (r • v) = r • gaugeFixedOperatorSymbol d v := by
  ext i
  fin_cases i <;> simp <;> ring

/-- The adjoint symbol is minus the transpose of the operator symbol, as the principal symbols of
a first-order operator and of its formal adjoint are. -/
theorem inner_gaugeFixedOperatorSymbol (d : ℂ →L[ℝ] ℝ) (v u : EuclideanSpace ℝ (Fin 4)) :
    ⟪gaugeFixedOperatorSymbol d v, u⟫ = -⟪v, gaugeFixedAdjointSymbol d u⟫ := by
  simp [gaugeFixedOperatorSymbol_def, gaugeFixedAdjointSymbol_def, PiLp.inner_apply,
    Fin.sum_univ_four]
  ring

/-- The Leibniz rule of the gauge-fixed operator for a real weight, with its exact symbol
commutator. -/
theorem gaugeFixedOperator_fun_smul (x : ℂ → EuclideanSpace ℝ (Fin 4))
    {y : ℂ → EuclideanSpace ℝ (Fin 4)} {w : ℂ → ℝ} {z : ℂ}
    (hw : DifferentiableAt ℝ w z) (hy : DifferentiableAt ℝ y z) :
    gaugeFixedOperator x (fun t ↦ w t • y t) z =
      w z • gaugeFixedOperator x y z + gaugeFixedOperatorSymbol (fderiv ℝ w z) (y z) := by
  have hyi (i : Fin 4) : DifferentiableAt ℝ (fun t ↦ y t i) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z hy
  have hd (i : Fin 4) (v : ℂ) :
      fderiv ℝ (fun t ↦ w t * y t i) z v =
        fderiv ℝ w z v * y z i + w z * fderiv ℝ (fun t ↦ y t i) z v := by
    rw [fderiv_fun_mul hw (hyi i)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  ext i
  fin_cases i <;>
    simp [gaugeFixedOperatorSymbol_def, gaugeFixedOperator_apply_zero,
      gaugeFixedOperator_apply_one, gaugeFixedOperator_apply_two, gaugeFixedOperator_apply_three,
      hd] <;> ring

/-- The Leibniz rule bounds the gauge-fixed operator on a weighted variation:
`|L_x (w y)|² ≤ 2 w² |L_x y|² + 2 |dw|² |y|²`. No equation for `x` is needed. -/
theorem norm_sq_gaugeFixedOperator_fun_smul_le (x : ℂ → EuclideanSpace ℝ (Fin 4))
    {y : ℂ → EuclideanSpace ℝ (Fin 4)} {w : ℂ → ℝ} {z : ℂ} (hw : DifferentiableAt ℝ w z)
    (hy : DifferentiableAt ℝ y z) :
    ‖gaugeFixedOperator x (fun t ↦ w t • y t) z‖ ^ 2 ≤
      2 * (w z ^ 2 * ‖gaugeFixedOperator x y z‖ ^ 2) + 2 * (‖fderiv ℝ w z‖ ^ 2 * ‖y z‖ ^ 2) := by
  rw [gaugeFixedOperator_fun_smul x hw hy]
  have ha : ‖w z • gaugeFixedOperator x y z‖ ^ 2 = w z ^ 2 * ‖gaugeFixedOperator x y z‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [← ha, ← norm_sq_gaugeFixedOperatorSymbol]
  nlinarith [norm_add_le (w z • gaugeFixedOperator x y z)
      (gaugeFixedOperatorSymbol (fderiv ℝ w z) (y z)),
    sq_nonneg (‖w z • gaugeFixedOperator x y z‖ - ‖gaugeFixedOperatorSymbol (fderiv ℝ w z) (y z)‖),
    norm_nonneg (w z • gaugeFixedOperator x y z + gaugeFixedOperatorSymbol (fderiv ℝ w z) (y z))]

/-- The principal symbol of the linearized vortex equation `d₁ = TauCeti.Vortex.linearizedEquation`,
as a bilinear map of a real covector `d` and a field value `v`: the terms of `d₁ (w v)` in the
derivative `d = dw` of a real function `w` (`TauCeti.Vortex.linearizedEquation_fun_smul`). These
are the last three rows of the symbol of the gauge-fixed operator
(`TauCeti.Vortex.gaugeFixedOperatorSymbol_apply_succ`). -/
def linearizedEquationSymbol :
    (ℂ →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap <|
    (LinearMap.toContinuousLinearMap :
        (EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ]
          (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3))).toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ (fun (d : ℂ →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin 4)) ↦
        !₂[d I * v 0 - d 1 * v 1, d 1 * v 2 - d I * v 3, d 1 * v 3 + d I * v 2])
        (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
        (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
        (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
        (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)

/-- The defining formula of `linearizedEquationSymbol`. -/
@[simp]
theorem linearizedEquationSymbol_apply (d : ℂ →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    linearizedEquationSymbol d v =
      !₂[d I * v 0 - d 1 * v 1, d 1 * v 2 - d I * v 3, d 1 * v 3 + d I * v 2] :=
  (rfl)

/-- The last three rows of the symbol of the gauge-fixed operator `L_x = d₀* ⊕ d₁` are the symbol of
the linearized equation `d₁`, as the last three rows of `L_x` are
`TauCeti.Vortex.linearizedEquation`. -/
@[simp]
theorem gaugeFixedOperatorSymbol_apply_succ (d : ℂ →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin 4))
    (i : Fin 3) : gaugeFixedOperatorSymbol d v i.succ = linearizedEquationSymbol d v i := by
  fin_cases i <;> simp

/-- **The Leibniz rule of the linearized equation** for a real weight `w`, with its exact symbol
commutator: `d₁ (w y) = w d₁ y + σ(dw) y`. These are the last three rows of
`TauCeti.Vortex.gaugeFixedOperator_fun_smul`. -/
theorem linearizedEquation_fun_smul (x : ℂ → EuclideanSpace ℝ (Fin 4))
    {y : ℂ → EuclideanSpace ℝ (Fin 4)} {w : ℂ → ℝ} {z : ℂ}
    (hw : DifferentiableAt ℝ w z) (hy : DifferentiableAt ℝ y z) :
    linearizedEquation x (fun t ↦ w t • y t) z =
      w z • linearizedEquation x y z + linearizedEquationSymbol (fderiv ℝ w z) (y z) := by
  ext i
  simpa only [gaugeFixedOperator_apply_succ, gaugeFixedOperatorSymbol_apply_succ, PiLp.add_apply,
    PiLp.smul_apply] using congr($(gaugeFixedOperator_fun_smul x hw hy) i.succ)

/-- **The vortex defect of an interpolation.** For a real function `χ` and fields `x`, `y`,
differentiable at `z`, the interpolation `x + χ (y - x)` has defect
`(1 - χ) equation x + χ equation y + σ(dχ) (y - x) + (χ² - χ) quadraticTerm (y - x)` at `z`, with
`σ = TauCeti.Vortex.linearizedEquationSymbol`. -/
theorem equation_lineMap {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {χ : ℂ → ℝ} {z : ℂ}
    (hx : DifferentiableAt ℝ x z) (hy : DifferentiableAt ℝ y z) (hχ : DifferentiableAt ℝ χ z) :
    equation (fun t ↦ AffineMap.lineMap (x t) (y t) (χ t)) z =
      (1 - χ z) • equation x z + χ z • equation y z +
        linearizedEquationSymbol (fderiv ℝ χ z) (y z - x z) +
        (χ z ^ 2 - χ z) • quadraticTerm (y - x) z := by
  have hi {u : ℂ → EuclideanSpace ℝ (Fin 4)} (hu : DifferentiableAt ℝ u z) (i : Fin 4) :
      DifferentiableAt ℝ (fun t ↦ u t i) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z hu
  have hv : DifferentiableAt ℝ (y - x) z := hy.sub hx
  have hχv : DifferentiableAt ℝ (fun t ↦ χ t • (y - x) t) z := hχ.smul hv
  have hG : (fun t ↦ AffineMap.lineMap (x t) (y t) (χ t)) =
      x + (1 : ℝ) • fun t ↦ χ t • (y - x) t := by
    ext1 t
    simp [AffineMap.lineMap_apply, add_comm]
  have hy' : y = x + (1 : ℝ) • (y - x) := by simp
  have hey : equation y z = equation x z + linearizedEquation x (y - x) z + quadraticTerm (y - x) z
      := by
    conv_lhs => rw [hy']
    simpa using equation_add_smul (hi hx) (hi hv) 1
  rw [hG, equation_add_smul (hi hx) (hi hχv), linearizedEquation_fun_smul x hχ hv,
    quadraticTerm_fun_smul, hey]
  simp only [Pi.sub_apply, one_smul, one_pow]
  module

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

/-- **The Weitzenböck formula for `L_x L_x*`** at an arbitrary field, with the vortex defects
`E = equation x z` displayed. With `P = p² + q² = |α|² / 4`, the connection part is
`(-Δ + P) η` plus defect couplings, while the section part is `-Δ_a ζ + (E₀ + 1 / 8 + P / 2) ζ`
plus defect couplings, where `-Δ_a` is the covariant Laplacian of `ζ = η₂ + i η₃` for
`∇ = d + a` and `E₀ + 1 / 8 - P / 2 = *iF_a`. In real coordinates
`-Δ_a ζ = -Δ ζ - i (∂₁ A₁ + ∂₂ A₂) ζ - 2 i (A₁ ∂₁ ζ + A₂ ∂₂ ζ) + |A|² ζ`. -/
theorem gaugeFixedOperator_gaugeFixedAdjoint {x η : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hx : DifferentiableAt ℝ x z) (hη : ContDiffAt ℝ 2 η z) :
    gaugeFixedOperator x (gaugeFixedAdjoint x η) z =
      !₂[-Δ (fun w ↦ η w 0) z + (x z 2 ^ 2 + x z 3 ^ 2) * η z 0 -
          η z 2 * equation x z 2 + η z 3 * equation x z 1,
        -Δ (fun w ↦ η w 1) z + (x z 2 ^ 2 + x z 3 ^ 2) * η z 1 +
          η z 2 * equation x z 1 + η z 3 * equation x z 2,
        -Δ (fun w ↦ η w 2) z +
          (equation x z 0 + 1 / 8 + (x z 2 ^ 2 + x z 3 ^ 2) / 2 + x z 0 ^ 2 + x z 1 ^ 2) *
            η z 2 +
          (fderiv ℝ (fun w ↦ x w 0) z 1 + fderiv ℝ (fun w ↦ x w 1) z I) * η z 3 +
          2 * (x z 0 * fderiv ℝ (fun w ↦ η w 3) z 1 + x z 1 * fderiv ℝ (fun w ↦ η w 3) z I) -
          equation x z 2 * η z 0 + equation x z 1 * η z 1,
        -Δ (fun w ↦ η w 3) z +
          (equation x z 0 + 1 / 8 + (x z 2 ^ 2 + x z 3 ^ 2) / 2 + x z 0 ^ 2 + x z 1 ^ 2) *
            η z 3 -
          (fderiv ℝ (fun w ↦ x w 0) z 1 + fderiv ℝ (fun w ↦ x w 1) z I) * η z 2 -
          2 * (x z 0 * fderiv ℝ (fun w ↦ η w 2) z 1 + x z 1 * fderiv ℝ (fun w ↦ η w 2) z I) +
          equation x z 1 * η z 0 + equation x z 2 * η z 1] := by
  have hxi (i : Fin 4) : DifferentiableAt ℝ (fun w ↦ x w i) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z hx :)
  have hηi (i : Fin 4) : ContDiffAt ℝ 2 (fun w ↦ η w i) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp z hη :)
  have hdη (i : Fin 4) : DifferentiableAt ℝ (fun w ↦ η w i) z :=
    (hηi i).differentiableAt (by norm_num)
  have hdd (i : Fin 4) : DifferentiableAt ℝ (fderiv ℝ (fun w ↦ η w i)) z :=
    ((hηi i).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomm (i : Fin 4) := ((hηi i).isSymmSndFDerivAt (by norm_num)).eq (1 : ℂ) I
  ext i
  fin_cases i <;>
    simp (disch := fun_prop) [
      laplacian_eq_sum_fderiv_fderiv_apply orthonormalBasisOneI (hdd _), Fin.sum_univ_two,
      fderiv_fun_sub,
      fderiv_fun_add, fderiv_fun_mul, fderiv_fun_neg,
      fderiv_clm_apply (hdd _) (differentiableAt_const _), hcomm] <;>
    ring

/-- **The Weitzenböck formula at a vortex**: where the vortex equation holds,
`L_x L_x* = (-Δ + P) ⊕ (-Δ_a + 1 / 8 + P / 2)` with `P = p² + q² = |α|² / 4`. The section part is
displayed in real coordinates as in `gaugeFixedOperator_gaugeFixedAdjoint`. -/
theorem gaugeFixedOperator_gaugeFixedAdjoint_of_equation_eq_zero
    {x η : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hx : DifferentiableAt ℝ x z) (hη : ContDiffAt ℝ 2 η z) (hsol : equation x z = 0) :
    gaugeFixedOperator x (gaugeFixedAdjoint x η) z =
      !₂[-Δ (fun w ↦ η w 0) z + (x z 2 ^ 2 + x z 3 ^ 2) * η z 0,
        -Δ (fun w ↦ η w 1) z + (x z 2 ^ 2 + x z 3 ^ 2) * η z 1,
        -Δ (fun w ↦ η w 2) z +
          (1 / 8 + (x z 2 ^ 2 + x z 3 ^ 2) / 2 + x z 0 ^ 2 + x z 1 ^ 2) * η z 2 +
          (fderiv ℝ (fun w ↦ x w 0) z 1 + fderiv ℝ (fun w ↦ x w 1) z I) * η z 3 +
          2 * (x z 0 * fderiv ℝ (fun w ↦ η w 3) z 1 + x z 1 * fderiv ℝ (fun w ↦ η w 3) z I),
        -Δ (fun w ↦ η w 3) z +
          (1 / 8 + (x z 2 ^ 2 + x z 3 ^ 2) / 2 + x z 0 ^ 2 + x z 1 ^ 2) * η z 3 -
          (fderiv ℝ (fun w ↦ x w 0) z 1 + fderiv ℝ (fun w ↦ x w 1) z I) * η z 2 -
          2 * (x z 0 * fderiv ℝ (fun w ↦ η w 2) z 1 + x z 1 * fderiv ℝ (fun w ↦ η w 2) z I)] := by
  rw [gaugeFixedOperator_gaugeFixedAdjoint hx hη]
  ext i
  fin_cases i <;> simp [hsol]

/-- **The Weitzenböck formula for `L_x* L_x`** at an arbitrary field. With `P = p² + q² = |α|² / 4`
and `κ = curvature x z`, so that `F_a = i κ ds ∧ dt`, the connection part is `(-Δ + P) ξ` and the
section part is `-Δ_a ζ + (κ + P) ζ`, with the covariant Laplacian `-Δ_a` of `ζ = y₂ + i y₃`
displayed in real coordinates as in `gaugeFixedOperator_gaugeFixedAdjoint`. The two parts are
coupled at order zero through the real coefficients `d + i c = ∇₁ φ - i ∇₂ φ` of the
holomorphic derivative `2 ∂_a φ` of `φ = α / 2`, and the defects `∂bar_a α` do not appear. -/
theorem gaugeFixedAdjoint_gaugeFixedOperator {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hx : DifferentiableAt ℝ x z) (hy : ContDiffAt ℝ 2 y z) :
    gaugeFixedAdjoint x (gaugeFixedOperator x y) z =
      !₂[-Δ (fun w ↦ y w 0) z + (x z 2 ^ 2 + x z 3 ^ 2) * y z 0 +
          (x z 0 * x z 2 + x z 1 * x z 3 - fderiv ℝ (fun w ↦ x w 2) z I +
            fderiv ℝ (fun w ↦ x w 3) z 1) * y z 2 -
          (x z 1 * x z 2 - x z 0 * x z 3 + fderiv ℝ (fun w ↦ x w 2) z 1 +
            fderiv ℝ (fun w ↦ x w 3) z I) * y z 3,
        -Δ (fun w ↦ y w 1) z + (x z 2 ^ 2 + x z 3 ^ 2) * y z 1 +
          (x z 1 * x z 2 - x z 0 * x z 3 + fderiv ℝ (fun w ↦ x w 2) z 1 +
            fderiv ℝ (fun w ↦ x w 3) z I) * y z 2 +
          (x z 0 * x z 2 + x z 1 * x z 3 - fderiv ℝ (fun w ↦ x w 2) z I +
            fderiv ℝ (fun w ↦ x w 3) z 1) * y z 3,
        -Δ (fun w ↦ y w 2) z +
          (curvature x z + x z 2 ^ 2 + x z 3 ^ 2 + x z 0 ^ 2 + x z 1 ^ 2) * y z 2 +
          (fderiv ℝ (fun w ↦ x w 0) z 1 + fderiv ℝ (fun w ↦ x w 1) z I) * y z 3 +
          2 * (x z 0 * fderiv ℝ (fun w ↦ y w 3) z 1 + x z 1 * fderiv ℝ (fun w ↦ y w 3) z I) +
          (x z 0 * x z 2 + x z 1 * x z 3 - fderiv ℝ (fun w ↦ x w 2) z I +
            fderiv ℝ (fun w ↦ x w 3) z 1) * y z 0 +
          (x z 1 * x z 2 - x z 0 * x z 3 + fderiv ℝ (fun w ↦ x w 2) z 1 +
            fderiv ℝ (fun w ↦ x w 3) z I) * y z 1,
        -Δ (fun w ↦ y w 3) z +
          (curvature x z + x z 2 ^ 2 + x z 3 ^ 2 + x z 0 ^ 2 + x z 1 ^ 2) * y z 3 -
          (fderiv ℝ (fun w ↦ x w 0) z 1 + fderiv ℝ (fun w ↦ x w 1) z I) * y z 2 -
          2 * (x z 0 * fderiv ℝ (fun w ↦ y w 2) z 1 + x z 1 * fderiv ℝ (fun w ↦ y w 2) z I) -
          (x z 1 * x z 2 - x z 0 * x z 3 + fderiv ℝ (fun w ↦ x w 2) z 1 +
            fderiv ℝ (fun w ↦ x w 3) z I) * y z 0 +
          (x z 0 * x z 2 + x z 1 * x z 3 - fderiv ℝ (fun w ↦ x w 2) z I +
            fderiv ℝ (fun w ↦ x w 3) z 1) * y z 1] := by
  have hxi (i : Fin 4) : DifferentiableAt ℝ (fun w ↦ x w i) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z hx :)
  have hyi (i : Fin 4) : ContDiffAt ℝ 2 (fun w ↦ y w i) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp z hy :)
  have hdy (i : Fin 4) : DifferentiableAt ℝ (fun w ↦ y w i) z :=
    (hyi i).differentiableAt (by norm_num)
  have hdd (i : Fin 4) : DifferentiableAt ℝ (fderiv ℝ (fun w ↦ y w i)) z :=
    ((hyi i).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomm (i : Fin 4) := ((hyi i).isSymmSndFDerivAt (by norm_num)).eq (1 : ℂ) I
  ext i
  fin_cases i <;>
    simp (disch := fun_prop) [curvature_apply,
      laplacian_eq_sum_fderiv_fderiv_apply orthonormalBasisOneI (hdd _), Fin.sum_univ_two,
      fderiv_fun_sub, fderiv_fun_add, fderiv_fun_mul,
      fderiv_clm_apply (hdd _) (differentiableAt_const _), hcomm] <;>
    ring

/-- **The Weitzenböck formula for `L_x* L_x` at a vortex.** Where the vortex equation holds, the
curvature is `κ = P / 2 - 1 / 8` and `∂bar_a α = 0`, so the section potential is
`3 P / 2 - 1 / 8` and the coupling coefficients are the components of `∇₁ α`
(`covariantDerivative x z 1`). With `P = p² + q² = |α|² / 4`, in complex notation
`L_x* L_x (ξ, ζ) = ((-Δ + P) ξ + K ζ, (-Δ_a + 3 P / 2 - 1 / 8) ζ + Kᵀ ξ)`, where `K` is the real
`2 × 2` matrix of multiplication by `i conj (∇₁ α)`. At the vacuum, `P = 1 / 4` and `∇α = 0`,
this is `L₀* L₀ = -Δ + 1 / 4`. -/
theorem gaugeFixedAdjoint_gaugeFixedOperator_of_equation_eq_zero
    {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hx : DifferentiableAt ℝ x z) (hy : ContDiffAt ℝ 2 y z) (hsol : equation x z = 0) :
    gaugeFixedAdjoint x (gaugeFixedOperator x y) z =
      !₂[-Δ (fun w ↦ y w 0) z + (x z 2 ^ 2 + x z 3 ^ 2) * y z 0 +
          (covariantDerivative x z 1).im * y z 2 - (covariantDerivative x z 1).re * y z 3,
        -Δ (fun w ↦ y w 1) z + (x z 2 ^ 2 + x z 3 ^ 2) * y z 1 +
          (covariantDerivative x z 1).re * y z 2 + (covariantDerivative x z 1).im * y z 3,
        -Δ (fun w ↦ y w 2) z +
          (3 * (x z 2 ^ 2 + x z 3 ^ 2) / 2 - 1 / 8 + x z 0 ^ 2 + x z 1 ^ 2) * y z 2 +
          (fderiv ℝ (fun w ↦ x w 0) z 1 + fderiv ℝ (fun w ↦ x w 1) z I) * y z 3 +
          2 * (x z 0 * fderiv ℝ (fun w ↦ y w 3) z 1 + x z 1 * fderiv ℝ (fun w ↦ y w 3) z I) +
          (covariantDerivative x z 1).im * y z 0 + (covariantDerivative x z 1).re * y z 1,
        -Δ (fun w ↦ y w 3) z +
          (3 * (x z 2 ^ 2 + x z 3 ^ 2) / 2 - 1 / 8 + x z 0 ^ 2 + x z 1 ^ 2) * y z 3 -
          (fderiv ℝ (fun w ↦ x w 0) z 1 + fderiv ℝ (fun w ↦ x w 1) z I) * y z 2 -
          2 * (x z 0 * fderiv ℝ (fun w ↦ y w 2) z 1 + x z 1 * fderiv ℝ (fun w ↦ y w 2) z I) -
          (covariantDerivative x z 1).re * y z 0 + (covariantDerivative x z 1).im * y z 1] := by
  have h₁ := congrArg (· 1) hsol
  have h₂ := congrArg (· 2) hsol
  simp only [equation_apply_one, equation_apply_two, PiLp.zero_apply] at h₁ h₂
  have hκ := curvature_eq_of_equation_eq_zero hsol
  rw [gaugeFixedAdjoint_gaugeFixedOperator hx hy, covariantDerivative_one_eq hx]
  ext i
  fin_cases i <;> simp [curvature_apply]
  · linear_combination (-y z 2) * h₂ + y z 3 * h₁
  · linear_combination (-y z 3) * h₂ - y z 2 * h₁
  · linear_combination y z 2 * hκ - y z 0 * h₂ - y z 1 * h₁
  · linear_combination y z 3 * hκ + y z 0 * h₁ - y z 1 * h₂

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

section Adjoint

variable {μ : Measure ℂ} [μ.IsAddHaarMeasure]

/-- The pointwise Green identity for `d₀*`: `f d₀* y - ⟪d₀ f, y⟫ = ∂₁ (f y₀) + ∂₂ (f y₁)`. -/
theorem mul_gaugeAdjoint_eq {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {f : ℂ → ℝ} {z : ℂ}
    (hy : DifferentiableAt ℝ y z) (hf : DifferentiableAt ℝ f z) :
    f z * gaugeAdjoint x y z = ⟪gaugeDirection x f z, y z⟫ +
      fderiv ℝ (fun w ↦ f w * y w 0) z 1 + fderiv ℝ (fun w ↦ f w * y w 1) z I := by
  have hyi (i : Fin 4) : DifferentiableAt ℝ (fun w ↦ y w i) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z hy :)
  simp (disch := fun_prop) [PiLp.inner_apply, Fin.sum_univ_four, fderiv_fun_mul]
  ring

/-- The pointwise Green identity for `L_x`: `⟪L_x y, η⟫ - ⟪y, L_x* η⟫` is the divergence
`∂₁ V₁ + ∂₂ V₂` of an explicit bilinear current. -/
private theorem inner_gaugeFixedOperator_eq {x y η : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hy : DifferentiableAt ℝ y z) (hη : DifferentiableAt ℝ η z) :
    ⟪gaugeFixedOperator x y z, η z⟫ = ⟪y z, gaugeFixedAdjoint x η z⟫ +
      fderiv ℝ (fun w ↦ y w 0 * η w 0 - y w 1 * η w 1 + y w 2 * η w 2 + y w 3 * η w 3) z 1 +
      fderiv ℝ (fun w ↦ y w 1 * η w 0 + y w 0 * η w 1 - y w 3 * η w 2 + y w 2 * η w 3) z I := by
  have hyi (i : Fin 4) : DifferentiableAt ℝ (fun w ↦ y w i) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z hy :)
  have hηi (i : Fin 4) : DifferentiableAt ℝ (fun w ↦ η w i) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z hη :)
  simp (disch := fun_prop) [PiLp.inner_apply, Fin.sum_univ_four, fderiv_fun_mul,
    fderiv_fun_add, fderiv_fun_sub]
  ring

/-- **Integrating a Green identity of the gauge action, for integrable data.** If
`F = G + ∂₁ (f y₀) + ∂₂ (f y₁)` pointwise for a differentiable variation `y` and a differentiable
phase `f` such that the currents `f y₀`, `f y₁` and their derivatives `∂₁ (f y₀)`, `∂₂ (f y₁)` are
integrable, then `∫ F = ∫ G`. When `F` is not integrable, both integrals are zero. -/
theorem integral_eq_of_eq_add_fderiv_mul_of_integrable {y : ℂ → EuclideanSpace ℝ (Fin 4)}
    {f F G : ℂ → ℝ} (hy : Differentiable ℝ y) (hf : Differentiable ℝ f)
    (h₀ : Integrable (fun z ↦ f z * y z 0) μ) (h₁ : Integrable (fun z ↦ f z * y z 1) μ)
    (h₀' : Integrable (fun z ↦ fderiv ℝ (fun w ↦ f w * y w 0) z 1) μ)
    (h₁' : Integrable (fun z ↦ fderiv ℝ (fun w ↦ f w * y w 1) z I) μ)
    (hFG : ∀ z, F z = G z + fderiv ℝ (fun w ↦ f w * y w 0) z 1 +
      fderiv ℝ (fun w ↦ f w * y w 1) z I) :
    ∫ z, F z ∂μ = ∫ z, G z ∂μ := by
  have hg (i : Fin 4) : Differentiable ℝ fun w ↦ f w * y w i :=
    hf.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.comp hy :)
  have h (z : ℂ) : G z = F z -
      fderiv ℝ (fun w ↦ f w * y w 0) z 1 - fderiv ℝ (fun w ↦ f w * y w 1) z I := by
    rw [hFG z]
    ring
  simp_rw [h]
  by_cases hmain : Integrable F μ
  · rw [integral_sub _ h₁', integral_sub hmain h₀',
      integral_fderiv_apply_eq_zero_of_integrable (hg 0) h₀ h₀',
      integral_fderiv_apply_eq_zero_of_integrable (hg 1) h₁ h₁', sub_zero, sub_zero]
    exact hmain.sub h₀'
  · rw [integral_undef hmain, integral_undef]
    intro hn
    exact hmain (((hn.add h₁').add h₀').congr
      (ae_of_all _ fun z ↦ by simp only [Pi.add_apply]; ring))

/-- **Integrating a Green identity of the gauge action**: if `F = G + ∂₁ (f y₀) + ∂₂ (f y₁)`
pointwise for a `C¹` variation `y` and a compactly supported `C¹` phase `f`, then
`∫ F = ∫ G`. -/
theorem integral_eq_of_eq_add_fderiv_mul_of_hasCompactSupport
    {y : ℂ → EuclideanSpace ℝ (Fin 4)} {f F G : ℂ → ℝ}
    (hy : ContDiff ℝ 1 y) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hFG : ∀ z, F z = G z + fderiv ℝ (fun w ↦ f w * y w 0) z 1 +
      fderiv ℝ (fun w ↦ f w * y w 1) z I) :
    ∫ z, F z ∂μ = ∫ z, G z ∂μ := by
  have hg (i : Fin 4) : ContDiff ℝ 1 fun w ↦ f w * y w i :=
    hf.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hy :)
  have hgc (i : Fin 4) : HasCompactSupport fun w ↦ f w * y w i := hfc.mul_right
  exact integral_eq_of_eq_add_fderiv_mul_of_integrable (hy.differentiable one_ne_zero)
    (hf.differentiable one_ne_zero) ((hg 0).continuous.integrable_of_hasCompactSupport (hgc 0))
    ((hg 1).continuous.integrable_of_hasCompactSupport (hgc 1))
    (integrable_fderiv_apply_of_hasCompactSupport (hg 0) (hgc 0) 1)
    (integrable_fderiv_apply_of_hasCompactSupport (hg 1) (hgc 1) I) hFG

/-- **`d₀*` is the formal adjoint of the infinitesimal gauge action, for integrable data**:
`∫ f d₀* y = ∫ ⟪d₀ f, y⟫` for a field `x`, a differentiable variation `y` and a differentiable
phase `f` such that the currents `f y₀`, `f y₁` and their derivatives `∂₁ (f y₀)`, `∂₂ (f y₁)` are
integrable. When `f d₀* y` is not integrable, both integrals are zero. -/
theorem integral_mul_gaugeAdjoint_of_integrable {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {f : ℂ → ℝ}
    (hy : Differentiable ℝ y) (hf : Differentiable ℝ f)
    (h₀ : Integrable (fun z ↦ f z * y z 0) μ) (h₁ : Integrable (fun z ↦ f z * y z 1) μ)
    (h₀' : Integrable (fun z ↦ fderiv ℝ (fun w ↦ f w * y w 0) z 1) μ)
    (h₁' : Integrable (fun z ↦ fderiv ℝ (fun w ↦ f w * y w 1) z I) μ) :
    ∫ z, f z * gaugeAdjoint x y z ∂μ = ∫ z, ⟪gaugeDirection x f z, y z⟫ ∂μ :=
  integral_eq_of_eq_add_fderiv_mul_of_integrable hy hf h₀ h₁ h₀' h₁' fun z ↦
    mul_gaugeAdjoint_eq (hy z) (hf z)

/-- **`d₀*` is the formal adjoint of the infinitesimal gauge action**: `∫ f d₀* y = ∫ ⟪d₀ f, y⟫`
for a field `x`, a `C¹` variation `y` and a compactly supported `C¹` phase `f`. When `x` is
not continuous, both integrals may be zero because `f d₀* y` is not integrable. -/
theorem integral_mul_gaugeAdjoint {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {f : ℂ → ℝ}
    (hy : ContDiff ℝ 1 y) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    ∫ z, f z * gaugeAdjoint x y z ∂μ = ∫ z, ⟪gaugeDirection x f z, y z⟫ ∂μ :=
  integral_eq_of_eq_add_fderiv_mul_of_hasCompactSupport hy hf hfc fun z ↦
    mul_gaugeAdjoint_eq (hy.differentiable one_ne_zero z) (hf.differentiable one_ne_zero z)

/-- **`d₀*` is the formal adjoint of the infinitesimal gauge action on square-integrable data**:
`∫ f d₀* y = ∫ ⟪d₀ f, y⟫` for a field `x`, a differentiable phase `f` and a differentiable
variation `y` which are square integrable together with their first directional derivatives, as
are the `C¹` elements of `H¹`. Unlike `integral_mul_gaugeAdjoint`, neither factor need have
compact support. When `x` is unbounded (or not continuous), `f d₀* y` need not be integrable and
both integrals may be zero; for bounded continuous `x` both sides are genuine integrals. -/
theorem integral_mul_gaugeAdjoint_of_memLp {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {f : ℂ → ℝ}
    (hy : Differentiable ℝ y) (hf : Differentiable ℝ f) (hy₂ : MemLp y 2 μ)
    (hdy : ∀ i v, MemLp (fun z ↦ fderiv ℝ (fun w ↦ y w i) z v) 2 μ) (hf₂ : MemLp f 2 μ)
    (hdf : ∀ v, MemLp (fun z ↦ fderiv ℝ f z v) 2 μ) :
    ∫ z, f z * gaugeAdjoint x y z ∂μ = ∫ z, ⟪gaugeDirection x f z, y z⟫ ∂μ := by
  have hyi (i : Fin 4) : Differentiable ℝ fun w ↦ y w i :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.comp hy :)
  have hy₂i (i : Fin 4) : MemLp (fun z ↦ y z i) 2 μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hy₂
  -- Each divergence term `∂_v (f yᵢ) = ∂_v f yᵢ + f ∂_v yᵢ` is integrable.
  have hdiv (i : Fin 4) (v : ℂ) : Integrable (fun z ↦ fderiv ℝ (fun w ↦ f w * y w i) z v) μ := by
    have hd (z : ℂ) : fderiv ℝ (fun w ↦ f w * y w i) z v =
        fderiv ℝ f z v * y z i + f z * fderiv ℝ (fun w ↦ y w i) z v := by
      rw [fderiv_fun_mul (hf z) (hyi i z)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    simp_rw [hd]
    exact ((hdf v).integrable_mul (hy₂i i)).add (hf₂.integrable_mul (hdy i v))
  exact integral_mul_gaugeAdjoint_of_integrable hy hf (hf₂.integrable_mul (hy₂i 0))
    (hf₂.integrable_mul (hy₂i 1)) (hdiv 0 1) (hdiv 1 I)

/-- **Infinitesimal gauge transformations are `L²`-orthogonal to the Coulomb slice.** Let `y` be a
square-integrable `C¹` variation with `d₀* y = 0` at a field `x`, and let `u` be a square-integrable
`C¹` phase whose infinitesimal gauge transformation `d₀ u` is square integrable. Then
`∫ ⟪d₀ u, y⟫ = 0`. For compactly supported `u` this is the formal adjointness
`TauCeti.Vortex.integral_mul_gaugeAdjoint`; no decay of `u` beyond square integrability is
assumed. -/
theorem integral_inner_gaugeDirection_eq_zero {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {u : ℂ → ℝ}
    (hy : ContDiff ℝ 1 y) (hy₂ : MemLp y 2) (hyd : ∀ z, gaugeAdjoint x y z = 0)
    (hu : ContDiff ℝ 1 u) (hu₂ : MemLp u 2) (hdu : MemLp (gaugeDirection x u) 2) :
    ∫ z, ⟪gaugeDirection x u z, y z⟫ = 0 := by
  -- Whole-space integration by parts (`HasWeakDivergenceOn.integral_apply_eq_neg_integral_mul`)
  -- of `u` against the planar field `Y = y₀ + y₁ i`: since `d₀* y = 0`, `Y` has divergence
  -- `x₃ y₂ - x₂ y₃`, and `du (Y)` is minus the connection part of `⟪d₀ u, y⟫`.
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
    ofRealCLM ∘L EuclideanSpace.proj (𝕜 := ℝ) 0 + I • (ofRealCLM ∘L EuclideanSpace.proj (𝕜 := ℝ) 1)
  have hL (v : EuclideanSpace ℝ (Fin 4)) : L v = v 0 + v 1 * I := by simp [L, mul_comm]
  have hY : ContDiff ℝ 1 (L ∘ y) := L.contDiff.comp hy
  have hi {f g : ℂ → EuclideanSpace ℝ (Fin 4)} (hf : MemLp f 2) (hg : MemLp g 2) (i j : Fin 4) :
      Integrable fun z ↦ f z i * g z j := by
    have hf' : MemLp (fun z ↦ f z i) 2 := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hf
    exact hf'.integrable_mul ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hg :)
  have hdiv (z : ℂ) : LinearMap.trace ℝ ℂ (fderiv ℝ (L ∘ y) z) =
      x z 3 * y z 2 - x z 2 * y z 3 := by
    have hyz := (hy.differentiable one_ne_zero z).hasFDerivAt
    have hyi (i : Fin 4) := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z hyz).fderiv
    have hproj (i : Fin 4) : (fun w ↦ y w i) = EuclideanSpace.proj (𝕜 := ℝ) i ∘ y :=
      funext fun w ↦ (PiLp.proj_apply ..).symm
    have h := hyd z
    rw [gaugeAdjoint, hproj 0, hproj 1, hyi, hyi] at h
    rw [(L.hasFDerivAt.comp z hyz).fderiv, LinearMap.trace_complex_apply]
    simp [hL] at h ⊢
    linarith
  have hDu (z : ℂ) : fderiv ℝ u z (L (y z)) =
      -(gaugeDirection x u z 0 * y z 0 + gaugeDirection x u z 1 * y z 1) := by
    rw [hL, show ((y z 0 : ℂ) + y z 1 * I) = y z 0 • (1 : ℂ) + y z 1 • I by
      simp [Complex.real_smul], map_add, map_smul, map_smul]
    simp only [smul_eq_mul, gaugeDirection_apply_zero, gaugeDirection_apply_one]
    ring
  have hDuY : Integrable fun z ↦ fderiv ℝ u z ((L ∘ y) z) :=
    ((hi hdu hy₂ 0 0).add (hi hdu hy₂ 1 1)).neg.congr (.of_forall fun z ↦ (hDu z).symm)
  have hug : Integrable fun z ↦ u z * LinearMap.trace ℝ ℂ (fderiv ℝ (L ∘ y) z) :=
    ((hi hdu hy₂ 2 2).add (hi hdu hy₂ 3 3)).neg.congr (.of_forall fun z ↦ by
      simp only [hdiv]; simp; ring)
  have key := (hY.contDiffOn (s := Set.univ)).hasWeakDivergenceOn (μ := volume) (Ω := ⊤)
    |>.integral_apply_eq_neg_integral_mul (s := 2) (s' := 2) (t := 2) (t' := 2)
      hu.contDiffOn.hasWeakFDerivOn_fderiv le_rfl (fun K _ ↦ hu₂.restrict K)
      (fun K hK ↦ (hu.continuous_fderiv one_ne_zero).memLp_restrict_of_isBounded hK.isBounded 2)
      (fun K hK ↦ hY.continuous.memLp_restrict_of_isBounded hK.isBounded 2)
      (fun K hK ↦ by
        simpa only [Function.comp_def, traceCLM_apply] using ((traceCLM ℝ ℂ).continuous.comp
          (hY.continuous_fderiv one_ne_zero)).memLp_restrict_of_isBounded (μ := volume)
            hK.isBounded 2)
      hDuY hug (memLp_one_iff_integrable.1 (hu₂.smul (L.comp_memLp' hy₂)))
  have hpt (z : ℂ) : ⟪gaugeDirection x u z, y z⟫ =
      -fderiv ℝ u z ((L ∘ y) z) - u z * LinearMap.trace ℝ ℂ (fderiv ℝ (L ∘ y) z) := by
    rw [Function.comp_apply, hDu, hdiv]
    simp [PiLp.inner_apply, Fin.sum_univ_four]
    ring
  rw [integral_congr_ae (.of_forall hpt),
    integral_sub (f := fun z ↦ -fderiv ℝ u z ((L ∘ y) z)) hDuY.neg hug, integral_neg, key,
    neg_neg, sub_self]

/-- **`L_x*` is the formal adjoint of the gauge-fixed operator**: `∫ ⟪L_x y, η⟫ = ∫ ⟪y, L_x* η⟫`
for a field `x` and `C¹` fields `y`, `η`, one of which is compactly supported. When `x` is not
continuous, both integrals may be zero because `⟪y, L_x* η⟫` is not integrable. -/
theorem integral_inner_gaugeFixedOperator {x y η : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hy : ContDiff ℝ 1 y) (hη : ContDiff ℝ 1 η)
    (hc : HasCompactSupport y ∨ HasCompactSupport η) :
    ∫ z, ⟪gaugeFixedOperator x y z, η z⟫ ∂μ = ∫ z, ⟪y z, gaugeFixedAdjoint x η z⟫ ∂μ := by
  have hyi (i : Fin 4) : ContDiff ℝ 1 fun w ↦ y w i :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hy :)
  have hηi (i : Fin 4) : ContDiff ℝ 1 fun w ↦ η w i :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη :)
  set V₁ : ℂ → ℝ := fun w ↦ y w 0 * η w 0 - y w 1 * η w 1 + y w 2 * η w 2 + y w 3 * η w 3
  set V₂ : ℂ → ℝ := fun w ↦ y w 1 * η w 0 + y w 0 * η w 1 - y w 3 * η w 2 + y w 2 * η w 3
  have hV₁ : ContDiff ℝ 1 V₁ := by
    have := hyi; have := hηi
    fun_prop
  have hV₂ : ContDiff ℝ 1 V₂ := by
    have := hyi; have := hηi
    fun_prop
  -- The currents `V₁`, `V₂` and the integrand are supported in the support of `y` or of `η`.
  obtain ⟨hV₁c, hV₂c⟩ : HasCompactSupport V₁ ∧ HasCompactSupport V₂ := by
    rcases hc with hyc | hηc
    · have hyic (i : Fin 4) : HasCompactSupport fun w ↦ y w i :=
        hyc.comp_left (g := EuclideanSpace.proj (𝕜 := ℝ) i) (map_zero _)
      exact ⟨(((hyic 0).mul_right.sub (hyic 1).mul_right).add (hyic 2).mul_right).add
          (hyic 3).mul_right,
        (((hyic 1).mul_right.add (hyic 0).mul_right).sub (hyic 3).mul_right).add
          (hyic 2).mul_right⟩
    · have hηic (i : Fin 4) : HasCompactSupport fun w ↦ η w i :=
        hηc.comp_left (g := EuclideanSpace.proj (𝕜 := ℝ) i) (map_zero _)
      exact ⟨(((hηic 0).mul_left.sub (hηic 1).mul_left).add (hηic 2).mul_left).add
          (hηic 3).mul_left,
        (((hηic 0).mul_left.add (hηic 1).mul_left).sub (hηic 2).mul_left).add
          (hηic 3).mul_left⟩
  have hint (V : ℂ → ℝ) (hV : ContDiff ℝ 1 V) (hVc : HasCompactSupport V) (v : ℂ) :
      Integrable (fun z ↦ fderiv ℝ V z v) μ :=
    ((hV.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hVc.fderiv_apply (𝕜 := ℝ) v)
  have h (z : ℂ) : ⟪gaugeFixedOperator x y z, η z⟫ = ⟪y z, gaugeFixedAdjoint x η z⟫ +
      fderiv ℝ V₁ z 1 + fderiv ℝ V₂ z I :=
    inner_gaugeFixedOperator_eq (hy.differentiable one_ne_zero z) (hη.differentiable one_ne_zero z)
  simp_rw [h]
  by_cases hmain : Integrable (fun z ↦ ⟪y z, gaugeFixedAdjoint x η z⟫) μ
  · rw [integral_add _ (hint V₂ hV₂ hV₂c I), integral_add hmain (hint V₁ hV₁ hV₁c 1),
      integral_fderiv_apply_eq_zero_of_hasCompactSupport hV₁ hV₁c,
      integral_fderiv_apply_eq_zero_of_hasCompactSupport hV₂ hV₂c, add_zero, add_zero]
    exact hmain.add (hint V₁ hV₁ hV₁c 1)
  · rw [integral_undef hmain, integral_undef]
    intro hn
    exact hmain (((hn.sub (hint V₂ hV₂ hV₂c I)).sub (hint V₁ hV₁ hV₁c 1)).congr
      (ae_of_all _ fun z ↦ by simp only [Pi.sub_apply]; ring))

/-- For a continuous field `x`, the pairing `⟪y, L_x* η⟫` of a continuous field `y` with `L_x*` of
a compactly supported `C¹` field `η` is integrable. -/
theorem integrable_inner_gaugeFixedAdjoint {x y η : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hx : Continuous x) (hy : Continuous y) (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) :
    Integrable (fun z ↦ ⟪y z, gaugeFixedAdjoint x η z⟫) μ :=
  (hy.inner (continuous_gaugeFixedAdjoint hx hη)).integrable_of_hasCompactSupport
    ((hasCompactSupport_gaugeFixedAdjoint (x := x) hηc).mono fun z hz h0 ↦
      hz (by simp only [h0, inner_zero_right]))

/-- If `L_x y = 0`, then `∫ ⟪y, L_x* η⟫ = 0` for `C¹` fields `y`, `η`, one of which is compactly
supported: by `integral_inner_gaugeFixedOperator`, the integral equals `∫ ⟪L_x y, η⟫`. -/
theorem integral_inner_gaugeFixedAdjoint_eq_zero {x y η : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hy : ContDiff ℝ 1 y) (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport y ∨ HasCompactSupport η)
    (hLy : ∀ z, gaugeFixedOperator x y z = 0) :
    ∫ z, ⟪y z, gaugeFixedAdjoint x η z⟫ ∂μ = 0 := by
  rw [← integral_inner_gaugeFixedOperator hy hη hc]
  simp [hLy]

open scoped ContDiff in
/-- **`C¹` weak solutions are classical.** Let `x` be continuous, `y` a `C¹` field and `g` locally
integrable for an additive Haar measure `μ`. If `∫ ⟪y, L_x* η⟫ = ∫ ⟪g, η⟫` for every smooth
compactly supported test field `η`, then `L_x y = g` almost everywhere. -/
theorem gaugeFixedOperator_ae_eq_of_integral_inner_gaugeFixedAdjoint_eq
    {x y g : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : Continuous x) (hy : ContDiff ℝ 1 y)
    (hg : LocallyIntegrable g μ)
    (hweak : ∀ η : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ z, ⟪y z, gaugeFixedAdjoint x η z⟫ ∂μ = ∫ z, ⟪g z, η z⟫ ∂μ) :
    gaugeFixedOperator x y =ᵐ[μ] g := by
  have hLy : Continuous (gaugeFixedOperator x y) := continuous_gaugeFixedOperator hx hy
  have h := ae_eq_of_forall_integral_inner_eq (Ω := ⊤)
    (hLy.locallyIntegrable.locallyIntegrableOn _) (hg.locallyIntegrableOn _) fun φ ↦ ?_
  · simpa using h
  -- Test the weak equation against `φ`, moving `L_x` onto it by integration by parts.
  simp only [real_inner_comm _ (φ _)]
  rw [integral_inner_gaugeFixedOperator hy (φ.contDiff.of_le (by simp))
    (.inr φ.hasCompactSupport)]
  exact hweak φ φ.contDiff φ.hasCompactSupport

open scoped ContDiff in
/-- **Weak solutions in `C¹` are classical.** Let `x` be a continuous field, `y` a `C¹` field
and `f` a continuous field. Then `y` is a weak solution of `L_x y = f`,
`∫ ⟪y, L_x* η⟫ = ∫ ⟪f, η⟫` for every smooth compactly supported `η`, exactly when
`L_x y = f` everywhere. -/
theorem forall_integral_inner_gaugeFixedAdjoint_eq_iff {x y f : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hx : Continuous x) (hy : ContDiff ℝ 1 y) (hf : Continuous f) :
    (∀ η : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ z, ⟪y z, gaugeFixedAdjoint x η z⟫ ∂μ = ∫ z, ⟪f z, η z⟫ ∂μ) ↔
      ∀ z, gaugeFixedOperator x y z = f z := by
  refine ⟨fun hweak ↦ congrFun (((continuous_gaugeFixedOperator hx hy).ae_eq_iff_eq μ hf).1
    (gaugeFixedOperator_ae_eq_of_integral_inner_gaugeFixedAdjoint_eq hx hy hf.locallyIntegrable
      hweak)), fun heq η hη hηc ↦ ?_⟩
  -- Integration by parts moves `L_x*` from the compactly supported test field onto `y`.
  rw [← integral_inner_gaugeFixedOperator hy (hη.of_le (by exact_mod_cast le_top)) (.inr hηc)]
  simp_rw [heq]

end Adjoint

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
