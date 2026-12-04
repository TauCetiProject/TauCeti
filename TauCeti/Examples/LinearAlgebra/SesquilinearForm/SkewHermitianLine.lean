/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.RingTheory.Complex
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Dual
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.LinearFirstGram
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.SkewHermitian

/-!
# The skew-hermitian line `conj x * i * y` over `ℂ/ℝ`

Let `w(x, y) = conj x * i * y` on `ℂ`, the skew-hermitian line `⟨i⟩`
(`TauCeti.SignedHermitianSpace.line`).

* Its diagonal values `w(x, x) = i |x|²` lie in `i ℝ`, not in `ℝ`.
* Rescaling by `δ⁻¹` for the trace-zero unit `δ = i` gives the hermitian form `conj x * y`, which
  is positive definite; rescaling by `δ = -i` gives `-(conj x * y)`, which is negative definite.
  So the signature of a skew-hermitian space depends on the choice of `δ`.
* Its trace form `Tr_{ℂ/ℝ}(w(x, y))` on `ℂ = ℝ²` is `-2 (x₁ y₂ - x₂ y₁)`, alternating and
  nondegenerate.
* Its linear-first form `w(y, x)` is skew-hermitian, not hermitian: in the basis `1` its Gram
  matrix is the transpose `[i]` of the Gram matrix `[i]` of `w`, which is `-σ([i])`, not the
  conjugate `σ([i]) = [-i]`.
-/

public section

open Complex TauCeti SignedHermitianSpace
open scoped ComplexConjugate

namespace TauCeti.SkewHermitianLineExamples

/-- The skew-hermitian line `w(x, y) = conj x * i * y` on `ℂ`. -/
noncomputable abbrev w : SignedHermitianSpace ℂ ℂ (starRingEnd ℂ) (-1) :=
  line I (by simp) (mem_nonZeroDivisors_of_ne_zero I_ne_zero)

/-- `w(x, y) = conj x * i * y`. -/
theorem w_apply (x y : ℂ) : w.form x y = conj x * I * y := by
  rw [line_form_apply, starRingEnd_apply]

/-- The diagonal values of `w` are `w(x, x) = i |x|²`, purely imaginary. -/
theorem w_apply_self (x : ℂ) : w.form x x = I * (normSq x : ℂ) := by
  rw [w_apply, mul_comm (conj x), mul_assoc, ← normSq_eq_conj_mul_self]

/-- The unit `i`. -/
noncomputable abbrev unitI : ℂˣ := Units.mk0 I I_ne_zero

/-- The hermitian form `δ⁻¹ w` for `δ = i`. -/
noncomputable abbrev hermPlus : SignedHermitianSpace ℂ ℂ (starRingEnd ℂ) 1 :=
  w.unitsSMul unitI⁻¹ (by simp [Units.val_inv_eq_inv_val, inv_I])

/-- The hermitian form `δ⁻¹ w` for `δ = -i`. -/
noncomputable abbrev hermMinus : SignedHermitianSpace ℂ ℂ (starRingEnd ℂ) 1 :=
  w.unitsSMul (-unitI)⁻¹ (by simp [Units.val_inv_eq_inv_val, inv_I])

/-- For `δ = i`, `δ⁻¹ w` is `conj x * y`. -/
theorem hermPlus_apply (x y : ℂ) : hermPlus.form x y = conj x * y := by
  simp only [unitsSMul_form_apply, w_apply, Units.val_inv_eq_inv_val, Units.val_mk0]
  field_simp

/-- For `δ = -i`, `δ⁻¹ w` is `-(conj x * y)`. -/
theorem hermMinus_apply (x y : ℂ) : hermMinus.form x y = -(conj x * y) := by
  simp only [unitsSMul_form_apply, w_apply, Units.val_inv_eq_inv_val, Units.val_neg,
    Units.val_mk0]
  field_simp

/-- For `δ = i`, `δ⁻¹ w` is positive definite: `δ⁻¹ w(x, x) = |x|²`. -/
theorem hermPlus_apply_self (x : ℂ) : hermPlus.form x x = (normSq x : ℂ) := by
  rw [hermPlus_apply, ← normSq_eq_conj_mul_self]

/-- For `δ = -i`, `δ⁻¹ w` is negative definite: `δ⁻¹ w(x, x) = -|x|²`. -/
theorem hermMinus_apply_self (x : ℂ) : hermMinus.form x x = -(normSq x : ℂ) := by
  rw [hermMinus_apply, ← normSq_eq_conj_mul_self]

/-- The trace form `Tr_{ℂ/ℝ} ∘ w` on `ℂ = ℝ²`. -/
noncomputable abbrev traceW : LinearMap.BilinForm ℝ ℂ :=
  w.traceForm (Algebra.trace ℝ ℂ) fun a ↦ conj_ofReal a

/-- `Tr(w(x, y)) = -2 (x₁ y₂ - x₂ y₁)`. -/
theorem traceW_apply (x y : ℂ) : traceW x y = -2 * (x.re * y.im - x.im * y.re) := by
  rw [traceForm_apply, w_apply, Algebra.trace_complex_apply]
  simp only [mul_re, mul_im, conj_re, conj_im, I_re, I_im]
  ring

/-- The trace form of `w` is alternating. -/
theorem isAlt_traceW : traceW.IsAlt := fun x ↦ by
  rw [traceW_apply]
  ring

/-- The trace form of `w` is nondegenerate. -/
theorem nondegenerate_traceW : traceW.Nondegenerate :=
  -- The Galois lemma is stated for the twist `(τ : ℂ →+* ℂ)`, while `w` and `traceW` use
  -- `starRingEnd ℂ`. Unifying them relies on the definitional equality
  -- `((conjAe : ℂ ≃ₐ[ℝ] ℂ) : ℂ →+* ℂ) = starRingEnd ℂ`, since `conjAe` is built from
  -- `conj` (compare Mathlib's `Complex.conjAe_coe`, proved by `rfl`).
  w.nondegenerate_traceForm_trace (τ := conjAe)

/-- The basis `1` of `ℂ` over itself. -/
noncomputable abbrev basisOne : Module.Basis (Fin 1) ℂ ℂ := Module.Basis.singleton (Fin 1) ℂ

/-- The Gram matrix of `w` in the basis `1` of `ℂ` is `[i]`. -/
theorem toMatrix₂_w : LinearMap.toMatrix₂ basisOne basisOne w.form = !![I] := by
  ext i j
  simp

/-- The linear-first form `w(y, x)` has Gram matrix `[i]`, the transpose of that of `w`. -/
theorem toMatrix₂_flip_w : LinearMap.toMatrix₂ basisOne basisOne w.form.flip = !![I] := by
  rw [toMatrix₂_flip_form, toMatrix₂_w]
  ext i j
  simp

/-- The Gram matrix `[i]` of the linear-first form is `-σ([i])`, as for a skew-hermitian form. -/
theorem toMatrix₂_flip_w_eq_neg_map :
    LinearMap.toMatrix₂ basisOne basisOne w.form.flip = -(!![I]).map (starRingEnd ℂ) := by
  rw [toMatrix₂_flip_w]
  ext i j
  simp

/-- The Gram matrix `[i]` of the linear-first form is not the conjugate `σ([i]) = [-i]`. -/
theorem toMatrix₂_flip_w_ne_map :
    LinearMap.toMatrix₂ basisOne basisOne w.form.flip ≠ (!![I]).map (starRingEnd ℂ) := by
  rw [toMatrix₂_flip_w]
  intro h
  have := congrFun (congrFun h 0) 0
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.map_apply,
    conj_I] at this
  exact I_ne_zero (by linear_combination this / 2)

end TauCeti.SkewHermitianLineExamples
