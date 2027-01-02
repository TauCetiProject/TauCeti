/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Contragredient
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Fibonacci
import Mathlib.Tactic.LinearCombination

/-!
# The contragredient of the Fibonacci F-symbols

The Fibonacci matrix `F^{τττ}_τ = [[x, x], [1, -x]]`, for `x ^ 2 + x = 1`, is its own inverse, so
its contragredient is the transpose `[[x, 1], [x, -x]]`. The two differ over a nontrivial ring, but
the gauge that multiplies the fusion space of `τ ⊗ τ → 1` by `x⁻¹ = x + 1`, the golden ratio for
the Fibonacci root, carries the first to the second.

## Main definitions

* `TauCeti.FSymbols.fibonacciContragredientGauge`: this gauge.

## Main results

* `TauCeti.FSymbols.contragredient_fibonacci_ne`: the contragredient is a different system.
* `TauCeti.FSymbols.contragredient_fibonacci`: the gauge carries the Fibonacci F-symbols to their
  contragredient.
-/

public section

namespace TauCeti.FSymbols

universe v

section CommRing

variable {R : Type v} [CommRing R]

/-- Over a nontrivial ring the Fibonacci F-symbols differ from their contragredient. -/
theorem contragredient_fibonacci_ne [Nontrivial R] (x : R) (hx : x ^ 2 + x = 1) :
    (fibonacci x hx).contragredient ≠ fibonacci x hx := by
  intro h
  -- Compare the entries in the row of `1` and the column of `τ`.
  let p : FusionRules.fibonacci.Left .tau .tau .tau .tau := ⟨.one, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
  let q : FusionRules.fibonacci.Right .tau .tau .tau .tau := ⟨.tau, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
  have h₁ : (fibonacci x hx).contragredient.F .tau .tau .tau .tau p q =
      (fibonacci x hx).F .tau .tau .tau .tau p q := by rw [h]
  rw [toPreFSymbols_contragredient, PreFSymbols.contragredient_F, Matrix.transpose_apply,
    fibonacci_Finv_apply, fibonacci_F_apply] at h₁
  obtain rfl : 1 = x :=
    (fibonacciEntry_tau_tau_one x).symm.trans (h₁.trans (fibonacciEntry_tau_one x .tau))
  simp at hx

end CommRing

section Semiring

variable {R : Type v} [Semiring R]

/-- The scalar of the gauge on the fusion space of `a ⊗ b → c`: `x⁻¹ = x + 1` for `τ ⊗ τ → 1`, and
`1` otherwise. -/
private def fibonacciScalar (x : R) (hx : x ^ 2 + x = 1) : (a b c : FibonacciLabel) → Rˣ
  | .tau, .tau, .one =>
    ⟨x + 1, x, by rw [add_mul, one_mul, ← sq, hx], by rw [mul_add, mul_one, ← sq, hx]⟩
  | _, _, _ => 1

/-- The gauge that multiplies the fusion space of `τ ⊗ τ → 1` by `x⁻¹ = x + 1`, and is the identity
on the other fusion spaces. -/
def fibonacciContragredientGauge (x : R) (hx : x ^ 2 + x = 1) :
    FusionRules.fibonacci.gaugeGroup R :=
  ⟨fun a b c ↦ Matrix.GeneralLinearGroup.scalar _ (fibonacciScalar x hx a b c),
    (FusionRules.mem_gaugeGroup _).mpr fun a ↦ by cases a <;> simp [fibonacciScalar]⟩

/-- On the fusion space of `τ ⊗ τ → 1` the gauge is multiplication by `x + 1`. -/
@[simp]
theorem fibonacciContragredientGauge_tau_tau_one (x : R) (hx : x ^ 2 + x = 1) :
    ((fibonacciContragredientGauge x hx).val .tau .tau .one).val = Matrix.scalar _ (x + 1) := by
  simp [fibonacciContragredientGauge, fibonacciScalar]

/-- On the fusion space of `τ ⊗ τ → 1` the inverse gauge is multiplication by `x`. -/
@[simp]
theorem fibonacciContragredientGauge_tau_tau_one_inv_val (x : R) (hx : x ^ 2 + x = 1) :
    (((fibonacciContragredientGauge x hx).val .tau .tau .one)⁻¹).val = Matrix.scalar _ x := by
  simp [fibonacciContragredientGauge, fibonacciScalar, ← map_inv]

/-- On every other fusion space the gauge is the identity. -/
@[simp]
theorem fibonacciContragredientGauge_eq_one (x : R) (hx : x ^ 2 + x = 1) {a b c : FibonacciLabel}
    (h : ¬(a = .tau ∧ b = .tau ∧ c = .one)) :
    (fibonacciContragredientGauge x hx).val a b c = 1 := by
  cases a <;> cases b <;> cases c <;>
    first | exact absurd ⟨rfl, rfl, rfl⟩ h | simp [fibonacciContragredientGauge, fibonacciScalar]

end Semiring

variable {R : Type v} [CommRing R]

/-- **The Fibonacci F-symbols are gauge equivalent to their contragredient.** -/
theorem contragredient_fibonacci (x : R) (hx : x ^ 2 + x = 1) :
    (fibonacci x hx).contragredient = fibonacciContragredientGauge x hx • fibonacci x hx := by
  -- The elimination of the labels and the reduction to multiples of `hx` follow the proof of the
  -- pentagon in `TauCeti/CategoryTheory/Monoidal/FSymbols/Fibonacci.lean`.
  ext a b c d ⟨e, i, j⟩ ⟨f, k, l⟩
  have hs (a b c) := Fin.subsingleton_iff_le_one.2 (FusionRules.fibonacci_N_le_one a b c)
  have := hs a b e; have := hs e c d; have := hs b c f; have := hs a f d
  rw [toPreFSymbols_contragredient, PreFSymbols.contragredient_F, Matrix.transpose_apply,
    fibonacci_Finv_apply, FusionRules.gaugeGroup.smul_fSymbols_F,
    FusionRules.gaugeGroup.change_apply_of_subsingleton, fibonacci_F_apply]
  simp only [fibonacciContragredientGauge, Units.inv_eq_val_inv, ← map_inv,
    Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
  -- Only the labels with nonzero multiplicities remain.
  have hi := i.isLt; have hj := j.isLt; have hk := k.isLt; have hl := l.isLt
  cases a <;> cases b <;> cases e <;> first | (simp at hi; done) | cases c
  all_goals cases d <;> first | (simp at hj; done) | cases f
  all_goals try first | (simp at hk; done) | (simp at hl; done)
  all_goals simp only [fibonacciScalar, fibonacciEntry_tau_one, fibonacciEntry_tau_tau_one,
    fibonacciEntry_tau_tau_tau, fibonacciEntry_eq_one, reduceCtorEq, and_true, and_false,
    not_false_eq_true, inv_one, Units.val_one, Units.inv_mk]
  all_goals
    first
    | ring1
    | linear_combination hx
    | linear_combination -hx
    | linear_combination (-x) * hx

end TauCeti.FSymbols
