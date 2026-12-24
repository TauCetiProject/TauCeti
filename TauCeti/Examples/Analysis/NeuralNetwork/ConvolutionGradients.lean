/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.Conv2d.Gradient
import Mathlib.Algebra.BigOperators.Fin

/-!
# Worked checks of convolution gradients

These examples evaluate the kernel, bias and input terms in
`TauCeti.fderiv_conv2dLayer` on the smallest scalar layer, and evaluate the kernel gradient on the
two-tap stride-two layer from the convolution examples. They make the three pieces of the gradient
formula visible in concrete finite arrays.
-/

public section

open Finset

namespace TauCeti.ConvolutionGradientExamples

/-- The scalar kernel, input and cotangent, viewed as one-entry arrays. -/
def scalarKernel (w : ℝ) : Fin 1 → Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ _ ↦ w

/-- A scalar image, represented as a one-entry array. -/
def scalarImage (x : ℝ) : Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ ↦ x

/-- A scalar cotangent, represented as a one-entry output array. -/
def scalarCotangent (g : ℝ) : Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ ↦ g

@[simp]
theorem scalarKernel_apply (w : ℝ) (o c a b : Fin 1) : scalarKernel w o c a b = w := by
  rfl

@[simp]
theorem scalarImage_apply (x : ℝ) (c u v : Fin 1) : scalarImage x c u v = x := by
  rfl

@[simp]
theorem scalarCotangent_apply (g : ℝ) (o i j : Fin 1) : scalarCotangent g o i j = g := by
  rfl

/-- On the scalar layer, the kernel gradient is the product of the image and cotangent. -/
theorem kernelGrad_scalar (x g : ℝ) :
    kernelGrad 1 0 (scalarImage x) (scalarCotangent g) = scalarKernel (g * x) := by
  have hpad : padRead (scalarImage x) (0 : Fin 1) (0 : ℤ) (0 : ℤ) = x := by
    rw [show (0 : ℤ) = ((0 : Fin 1) : ℤ) by norm_num]
    exact padRead_coe _ _ _ _
  funext o c a b
  fin_cases o
  fin_cases c
  fin_cases a
  fin_cases b
  rw [kernelGrad_apply]
  simp only [Fin.sum_univ_one, scalarCotangent_apply, Fin.val_zero, Nat.cast_zero, add_zero]
  convert congrArg (fun z : ℝ => g * z) hpad using 1 <;> norm_num

/-- The input part of the scalar transposed convolution is multiplication by the kernel. -/
theorem convTranspose2d_scalar (w g : ℝ) :
    convTranspose2d 1 0 (scalarKernel w) (scalarCotangent g) = scalarImage (w * g) := by
  have hpad : padRead (scalarCotangent g) (0 : Fin 1) (0 : ℤ) (0 : ℤ) = g := by
    rw [show (0 : ℤ) = ((0 : Fin 1) : ℤ) by norm_num]
    exact padRead_coe _ _ _ _
  funext c u v
  fin_cases c
  fin_cases u
  fin_cases v
  rw [convTranspose2d_apply_eq_sum]
  simp only [Fin.sum_univ_one, scalarKernel_apply, upsampleRead_one]
  convert congrArg (fun z : ℝ => w * z) hpad using 1 <;> norm_num

/-- The derivative of the scalar loss is the sum of its three expected products. -/
theorem fderiv_conv2dLayer_scalar (w β x g w' β' x' : ℝ) :
    fderiv ℝ
        (fun θ : (Fin 1 → Fin 1 → Fin 1 → Fin 1 → ℝ) × (Fin 1 → ℝ) ×
            (Fin 1 → Fin 1 → Fin 1 → ℝ) ↦
          ∑ o, ∑ i, ∑ j, scalarCotangent g o i j *
            (conv2d 1 0 θ.1 θ.2.2 o i j + θ.2.1 o))
        (scalarKernel w, (fun _ ↦ β), scalarImage x)
        (scalarKernel w', (fun _ ↦ β'), scalarImage x') =
      w' * (g * x) + β' * g + x' * (w * g) := by
  have h := (fderiv_conv2dLayer 1 0 (scalarCotangent g) (scalarKernel w) (fun _ ↦ β)
    (scalarImage x)).2 (scalarKernel w') (fun _ ↦ β') (scalarImage x')
  have hpx : padRead (scalarImage x) (0 : Fin 1) (0 : ℤ) (0 : ℤ) = x := by
    rw [show (0 : ℤ) = ((0 : Fin 1) : ℤ) by norm_num]
    exact padRead_coe _ _ _ _
  have hpg : padRead (scalarCotangent g) (0 : Fin 1) (0 : ℤ) (0 : ℤ) = g := by
    rw [show (0 : ℤ) = ((0 : Fin 1) : ℤ) by norm_num]
    exact padRead_coe _ _ _ _
  have hpx' : padRead (scalarImage x) (0 : Fin 1)
      (((1 : ℕ) : ℤ) * ((0 : Fin 1) : ℤ) + ((0 : Fin 1) : ℤ) - ((0 : ℕ) : ℤ))
      (((1 : ℕ) : ℤ) * ((0 : Fin 1) : ℤ) + ((0 : Fin 1) : ℤ) - ((0 : ℕ) : ℤ)) = x := by
    convert hpx using 1
    norm_num
  have hpg' : padRead (scalarCotangent g) (0 : Fin 1)
      (((0 : Fin 1) : ℤ) - (((0 : Fin 1) : ℤ) - ((0 : ℕ) : ℤ)))
      (((0 : Fin 1) : ℤ) - (((0 : Fin 1) : ℤ) - ((0 : ℕ) : ℤ))) = g := by
    convert hpg using 1
    norm_num
  simpa only [Fin.sum_univ_one, scalarCotangent_apply, scalarKernel_apply, scalarImage_apply,
    kernelGrad_apply, conv2d_apply, convTranspose2d_apply_eq_sum, upsampleRead_one,
    flipTranspose_apply, Fin.rev_zero, sub_zero, add_zero, hpx', hpg', hpx, hpg] using h

/-! ### The kernel gradient of a stride-two layer -/

/-- A three-row, one-column image. -/
def threeRowImage (x₀ x₁ x₂ : ℝ) : Fin 1 → Fin 3 → Fin 1 → ℝ
  | _, 0, _ => x₀
  | _, 1, _ => x₁
  | _, 2, _ => x₂

/-- A one-entry cotangent for the stride-two output. -/
def oneEntryCotangent (g : ℝ) : Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ ↦ g

@[simp]
theorem threeRowImage_apply (x₀ x₁ x₂ : ℝ) (u : Fin 3) :
    threeRowImage x₀ x₁ x₂ 0 u 0 = ![x₀, x₁, x₂] u := by
  fin_cases u <;> rfl

/-- The two kernel taps see the first two rows of the stride-two layer. -/
theorem kernelGrad_twoTap_stride_two (x₀ x₁ x₂ g : ℝ) :
    kernelGrad 2 0 (threeRowImage x₀ x₁ x₂) (oneEntryCotangent g) (0 : Fin 1) (0 : Fin 1)
        (0 : Fin 2) (0 : Fin 1) = g * x₀ ∧
      kernelGrad 2 0 (threeRowImage x₀ x₁ x₂) (oneEntryCotangent g) (0 : Fin 1) (0 : Fin 1)
        (1 : Fin 2) (0 : Fin 1) = g * x₁ := by
  have h₀ : padRead (threeRowImage x₀ x₁ x₂) (0 : Fin 1) (0 : ℤ) (0 : ℤ) = x₀ := by
    convert padRead_coe (threeRowImage x₀ x₁ x₂) (0 : Fin 1) (0 : Fin 3) (0 : Fin 1) using 1
    all_goals norm_num [threeRowImage]
  have h₁ : padRead (threeRowImage x₀ x₁ x₂) (0 : Fin 1) (1 : ℤ) (0 : ℤ) = x₁ := by
    convert padRead_coe (threeRowImage x₀ x₁ x₂) (0 : Fin 1) (1 : Fin 3) (0 : Fin 1) using 1
    all_goals norm_num [threeRowImage]
  have h₀' : padRead (threeRowImage x₀ x₁ x₂) (0 : Fin 1)
      (((2 : ℕ) : ℤ) * (0 : ℤ) - (0 : ℤ))
      (((2 : ℕ) : ℤ) * (0 : ℤ) - (0 : ℤ)) = x₀ := by
    convert h₀ using 1
    norm_num
  have h₁' : padRead (threeRowImage x₀ x₁ x₂) (0 : Fin 1)
      (((2 : ℕ) : ℤ) * (0 : ℤ) + ((1 : Fin 2) : ℤ) - (0 : ℤ))
      (((2 : ℕ) : ℤ) * (0 : ℤ) - (0 : ℤ)) = x₁ := by
    convert h₁ using 1
    norm_num
  rw [kernelGrad_apply]
  simp only [Fin.sum_univ_one, oneEntryCotangent, Fin.val_zero, Nat.cast_zero, add_zero]
  constructor
  · rw [h₀']
  · rw [kernelGrad_apply]
    simp only [Fin.sum_univ_one, oneEntryCotangent, Fin.val_zero, Nat.cast_zero, add_zero]
    rw [h₁']

end TauCeti.ConvolutionGradientExamples
