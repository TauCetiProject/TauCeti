/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Walsh

/-!
# Convolution on the Boolean cube

The convolution of two real functions on `ι → ZMod 2` averages the product of one function and
a translate of the other. Walsh coefficients take this convolution to pointwise multiplication.
Consequently convolution is commutative and associative, and convolving with a Walsh character
extracts the part of the Walsh expansion supported on that character.

## References

* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014, Theorem 1.27.
* R. de Wolf, *A Brief Introduction to Fourier Analysis on the Boolean Cube*, Theory of
  Computing Library, Graduate Surveys 1 (2008), Section 2.3.
-/

public section

open Finset
open scoped BigOperators

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The normalized convolution of two real functions on the Boolean cube. The average is
taken with respect to the uniform probability measure. -/
noncomputable def cubeConvolution (f g : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) : ℝ :=
  𝔼 y, f y * g (x - y)

lemma cubeConvolution_apply (f g : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) :
    cubeConvolution f g x = 𝔼 y, f y * g (x - y) := (rfl)

/-- On the Boolean cube, the usual convolution formula can use addition inside the translate. -/
lemma cubeConvolution_apply_add (f g : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) :
    cubeConvolution f g x = 𝔼 y, f y * g (x + y) := by
  simp only [cubeConvolution_apply, ZModModule.sub_eq_add]

/-- The Walsh coefficients of a convolution are the products of the corresponding coefficients. -/
@[simp] theorem walshCoeff_convolution (f g : (ι → ZMod 2) → ℝ) (S : Finset ι) :
    walshCoeff (cubeConvolution f g) S = walshCoeff f S * walshCoeff g S := by
  calc
    walshCoeff (cubeConvolution f g) S = 𝔼 y, f y * walshCoeff (fun x ↦ g (x + y)) S := by
      simp_rw [walshCoeff_def, cubeConvolution_apply_add, expect_mul, mul_expect, mul_assoc]
      exact expect_comm _ _ _
    _ = walshCoeff f S * walshCoeff g S := by
      simp_rw [walshCoeff_add_right, ← mul_assoc, ← expect_mul, ← walshCoeff_def]

/-- Normalized convolution on the Boolean cube is commutative. -/
theorem cubeConvolution_comm (f g : (ι → ZMod 2) → ℝ) :
    cubeConvolution f g = cubeConvolution g f :=
  walshCoeff_injective <| funext fun S ↦ by simp [mul_comm]

/-- Normalized convolution on the Boolean cube is associative. -/
theorem cubeConvolution_assoc (f g h : (ι → ZMod 2) → ℝ) :
    cubeConvolution (cubeConvolution f g) h = cubeConvolution f (cubeConvolution g h) :=
  walshCoeff_injective <| funext fun S ↦ by simp [mul_assoc]

/-- Convolution with a Walsh character selects the corresponding term of the Walsh expansion. -/
theorem cubeConvolution_walsh (f : (ι → ZMod 2) → ℝ) (S : Finset ι) :
    cubeConvolution f (walsh S) = walshCoeff f S • walsh S := by
  refine walshCoeff_injective (funext fun T ↦ ?_)
  by_cases h : T = S
  · subst T
    simp
  · simp [h]

/-- A Walsh character convolved with itself is unchanged. The convolution of two distinct
Walsh characters is zero. -/
@[simp↓] theorem cubeConvolution_walsh_walsh (S T : Finset ι) :
    cubeConvolution (walsh S) (walsh T) = if S = T then walsh S else 0 := by
  rw [cubeConvolution_walsh, walshCoeff_walsh]
  split_ifs with hST hTS <;> simp_all

end TauCeti
