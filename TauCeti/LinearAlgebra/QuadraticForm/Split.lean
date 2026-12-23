/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Matrix

/-!
# The standard split quadratic form

For `l : ℕ` and a commutative ring `R`, the standard split quadratic form on `Rˡ` is

`q_l(x) = Σ_{2i < l} x_i x_{l-1-i}`,

that is `x₀ x_{2n-1} + ⋯ + x_{n-1} x_n` for `l = 2n` and `x₀ x_{2n} + ⋯ + x_{n-1} x_{n+1} + x_n²`
for `l = 2n + 1`. It is defined over every commutative ring, with no assumption on `2`, and its
coefficients are integers, so base change carries `q_l` over `R` to `q_l` over every `R`-algebra.

## Main declarations

* `TauCeti.QuadraticForm.splitForm`: the split form `q_l`, with `splitForm_apply`.
* `TauCeti.QuadraticForm.baseChangeForm_splitForm`: the form with the coefficients of `q_l` over an
  `R`-algebra `A` is `q_l` over `A`.
* `TauCeti.QuadraticForm.coefficientMatrix_splitForm_map`: the coefficients of `q_l` over `R` map to
  those of `q_l` over `A`, the hypothesis of the base-change results for orthogonal group schemes.
* `TauCeti.QuadraticForm.splitForm_two`: `q₂ = xy`.
-/

public section

open QuadraticForm (baseChangeForm)

namespace TauCeti.QuadraticForm

variable (R : Type*) [CommRing R] (l : ℕ)

/-- The **standard split quadratic form** `q_l(x) = Σ_{2i < l} x_i x_{l-1-i}` on `Rˡ`: the
hyperbolic pairs `x_i x_{l-1-i}` for `2i + 1 < l`, and for odd `l` the middle square. -/
noncomputable def splitForm : _root_.QuadraticForm R (Fin l → R) :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin l ↦ 2 * (i : ℕ) < l), QuadraticMap.proj i i.rev

variable {R l} in
/-- Evaluation of the split form. -/
theorem splitForm_apply (x : Fin l → R) :
    splitForm R l x = ∑ i : Fin l, if 2 * (i : ℕ) < l then x i * x i.rev else 0 := by
  simp only [splitForm, Finset.sum_filter, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- The form with the coefficients of `q_l` over an `R`-algebra `A` is `q_l` over `A`. -/
@[simp]
theorem baseChangeForm_splitForm (A : Type*) [CommRing A] [Algebra R A] :
    baseChangeForm (splitForm R l) A = splitForm A l := by
  simp only [splitForm, QuadraticForm.baseChangeForm_sum, QuadraticForm.baseChangeForm_proj]

/-- The coefficients of `q_l` over `R` map to those of `q_l` over an `R`-algebra `A`. -/
theorem coefficientMatrix_splitForm_map (A : Type*) [CommRing A] [Algebra R A] :
    (QuadraticForm.coefficientMatrix (splitForm R l) (Pi.basisFun R (Fin l))).map (algebraMap R A) =
      QuadraticForm.coefficientMatrix (splitForm A l) (Pi.basisFun A (Fin l)) := by
  rw [← QuadraticForm.coefficientMatrix_baseChangeForm, baseChangeForm_splitForm]

/-- **The split form of rank two** is `q₂ = xy`, the product of the two coordinates. -/
theorem splitForm_two : splitForm R 2 = QuadraticMap.proj 0 1 := by
  ext x
  rw [splitForm_apply, Fin.sum_univ_two]
  have h0 : (Fin.rev 0 : Fin 2) = 1 := by decide
  simp [h0]

end TauCeti.QuadraticForm
