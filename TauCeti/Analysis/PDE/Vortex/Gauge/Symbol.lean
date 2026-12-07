/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Gauge.Fixed
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Principal symbols and Leibniz rules of the gauge-fixed vortex operator

This file computes the principal symbols and Leibniz rules for the gauge-fixed vortex operator
`L_x = d₀* ⊕ d₁` (`gaugeFixedOperator`), its formal `L²` adjoint `L_x*` (`gaugeFixedAdjoint`), and
the linearized vortex equation `d₁` (`linearizedEquation`), in the coordinates of
`TauCeti.Analysis.PDE.Vortex.Gauge.Fixed`.

## Main results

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

## References

* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980.
* C. H. Taubes, *Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations*,
  Comm. Math. Phys. 72 (1980), 277--292.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Complex
open scoped RealInnerProductSpace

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

end TauCeti.Vortex
