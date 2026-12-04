/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Witt.Decomposition

/-!
# Hermitian planes over `ℚ(i)`: Witt index and norms

Over `E = ℚ(i)`, modelled as `QuadraticAlgebra ℚ (-1) 0` with its conjugation, and `F = ℚ`:

* the norm of `x = a + bi` is `N(x) = star x * x = a² + b²`, so `N(i) = 1` and `-1` is not a norm
  from `ℚ(i)`;
* the plane `⟨1, 1⟩` (form `star x₀ * y₀ + star x₁ * y₁`) is anisotropic, because
  `N(x₀) + N(x₁) = 0` forces `x₀ = x₁ = 0`, so its Witt index is `0`;
* the plane `⟨1, -1⟩` is the hyperbolic plane, of Witt index `1`.
-/

public section

open TauCeti SignedHermitianSpace

namespace TauCeti.GaussianWittExamples

/-- The Gaussian rationals `ℚ(i)`. -/
abbrev E : Type := QuadraticAlgebra ℚ (-1) 0

/-- `ℚ(i)` is a field: `-1` is not a rational square. -/
instance instFactNegOneNotSq : Fact (∀ r : ℚ, r ^ 2 ≠ -1 + 0 * r) :=
  ⟨fun r h ↦ by nlinarith [sq_nonneg r]⟩

/-- The norm `star x * x` of `x = a + bi` has real part `a² + b²`. -/
theorem re_star_mul_self (x : E) : (star x * x).re = x.re ^ 2 + x.im ^ 2 := by
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
  ring

/-- `N(i) = 1`. -/
theorem star_mul_self_i : star (⟨0, 1⟩ : E) * ⟨0, 1⟩ = 1 := by
  ext <;> simp

/-- `-1` is not a norm from `ℚ(i)`. -/
theorem star_mul_self_ne_neg_one (x : E) : star x * x ≠ -1 := by
  intro h
  have h' := congrArg QuadraticAlgebra.re h
  rw [re_star_mul_self] at h'
  simp only [QuadraticAlgebra.re_neg, QuadraticAlgebra.re_one] at h'
  nlinarith [sq_nonneg x.re, sq_nonneg x.im]

/-- If `N(x) + N(y) = 0` in `ℚ(i)` then `x = y = 0`. -/
theorem eq_zero_of_star_mul_self_add_eq_zero {x y : E} (h : star x * x + star y * y = 0) :
    x = 0 ∧ y = 0 := by
  have h' := congrArg QuadraticAlgebra.re h
  rw [QuadraticAlgebra.re_add, re_star_mul_self, re_star_mul_self, QuadraticAlgebra.re_zero] at h'
  have h0 : x.re = 0 ∧ x.im = 0 ∧ y.re = 0 ∧ y.im = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg x.re, sq_nonneg x.im, sq_nonneg y.re,
      sq_nonneg y.im]
  exact ⟨QuadraticAlgebra.ext h0.1 h0.2.1, QuadraticAlgebra.ext h0.2.2.1 h0.2.2.2⟩

/-- The conjugation of `ℚ(i)` is nontrivial. -/
theorem exists_starRingEnd_ne : ∃ z : E, starRingEnd E z ≠ z :=
  ⟨⟨0, 1⟩, fun h ↦ by
    have h' := congrArg QuadraticAlgebra.im h
    simp only [starRingEnd_apply, QuadraticAlgebra.im_star] at h'
    norm_num at h'⟩

/-- The hermitian plane `⟨1, 1⟩` over `ℚ(i)`. -/
noncomputable abbrev planeOneOne : SignedHermitianSpace E (Fin 2 → E) (starRingEnd E) 1 :=
  diagonal (starRingEnd E) 1 ![1, 1] (fun i ↦ by fin_cases i <;> simp)
    (fun i ↦ by fin_cases i <;> simp)

/-- **`⟨1, 1⟩` is anisotropic over `ℚ(i)`.** -/
theorem anisotropic_planeOneOne : planeOneOne.Anisotropic := by
  rw [anisotropic_iff]
  rintro x hiso
  obtain ⟨hxx, hx⟩ := isIsotropic_def.1 hiso
  simp only [diagonal_form_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, starRingEnd_apply] at hxx
  obtain ⟨h₀, h₁⟩ := eq_zero_of_star_mul_self_add_eq_zero hxx
  exact one_ne_zero (hx 1 (by funext i; fin_cases i <;> simp [h₀, h₁]))

/-- **`⟨1, 1⟩` has Witt index `0` over `ℚ(i)`.** -/
theorem wittIndex_planeOneOne : planeOneOne.wittIndex = 0 :=
  (wittIndex_eq_zero_iff exists_starRingEnd_ne).2 anisotropic_planeOneOne

/-- **`⟨1, -1⟩` is the hyperbolic plane over `ℚ(i)`**, of Witt index `1`. -/
theorem wittIndex_planeOneNegOne :
    (diagonal (starRingEnd E) 1 ![1, -1] (fun i ↦ by fin_cases i <;> simp)
      (fun i ↦ by fin_cases i <;> simp)).wittIndex = 1 := by
  rw [← (equivalent_hyperbolic_diagonal exists_starRingEnd_ne (a := 1) (ε := 1) (by simp)
    one_ne_zero).wittIndex_eq, wittIndex_hyperbolic, Fintype.card_fin]

end TauCeti.GaussianWittExamples
