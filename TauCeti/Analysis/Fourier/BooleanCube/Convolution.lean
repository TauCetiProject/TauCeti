/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Walsh
import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# Convolution on the Boolean cube

The convolution of two real functions on `ι → ZMod 2` is discrete additive convolution
divided by the size of the cube. Walsh coefficients take this convolution to pointwise
multiplication. Convolving with a Walsh character extracts the part of the Walsh expansion
supported on that character.

## References

* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014, Theorem 1.27.
* R. de Wolf, *A Brief Introduction to Fourier Analysis on the Boolean Cube*, Theory of
  Computing Library, Graduate Surveys 1 (2008), Section 2.3.
-/

public section

open DiscreteConvolution Finset
open scoped BigOperators

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Discrete additive convolution of two functions on the Boolean cube, normalized by the
size of the cube. -/
noncomputable def cubeConvolution (f g : (ι → ZMod 2) → ℝ) : (ι → ZMod 2) → ℝ :=
  (Fintype.card (ι → ZMod 2) : ℝ)⁻¹ • addRingConvolution f g

/-- Convolution at `x` is the uniform average of `f y * g (x - y)`.
The addition formula follows by rewriting the subtraction with `ZModModule.sub_eq_add`. -/
lemma cubeConvolution_apply (f g : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) :
    cubeConvolution f g x = 𝔼 y, f y * g (x - y) := by
  simp only [cubeConvolution, addRingConvolution_eq_tsum_neg_add, tsum_fintype, Pi.smul_apply,
    smul_eq_mul, Fintype.expect_eq_sum_div_card, div_eq_inv_mul, sub_eq_add_neg, add_comm x]

/-- Normalized convolution on the Boolean cube is commutative. -/
theorem cubeConvolution_comm (f g : (ι → ZMod 2) → ℝ) :
    cubeConvolution f g = cubeConvolution g f := by
  rw [cubeConvolution, cubeConvolution, addRingConvolution_comm]

/-- Convolution with zero in the first argument is zero. -/
@[simp] theorem zero_cubeConvolution (g : (ι → ZMod 2) → ℝ) : cubeConvolution 0 g = 0 := by
  simp [cubeConvolution]

/-- Convolution with zero in the second argument is zero. -/
@[simp] theorem cubeConvolution_zero (f : (ι → ZMod 2) → ℝ) : cubeConvolution f 0 = 0 := by
  simp [cubeConvolution]

/-- Convolution is additive in its first argument. -/
theorem add_cubeConvolution (f g h : (ι → ZMod 2) → ℝ) :
    cubeConvolution (f + g) h = cubeConvolution f h + cubeConvolution g h := by
  simp only [cubeConvolution, add_addRingConvolution f g h
    (fun _ ↦ Summable.of_finite) (fun _ ↦ Summable.of_finite), smul_add]

/-- Convolution is additive in its second argument. -/
theorem cubeConvolution_add (f g h : (ι → ZMod 2) → ℝ) :
    cubeConvolution f (g + h) = cubeConvolution f g + cubeConvolution f h := by
  simp only [cubeConvolution, addRingConvolution_add f g h
    (fun _ ↦ Summable.of_finite) (fun _ ↦ Summable.of_finite), smul_add]

/-- Scaling the first argument scales the convolution by the same factor. -/
theorem smul_cubeConvolution (c : ℝ) (f g : (ι → ZMod 2) → ℝ) :
    cubeConvolution (c • f) g = c • cubeConvolution f g := by
  simp only [cubeConvolution, smul_addRingConvolution c f g (fun _ ↦ Summable.of_finite)]
  exact smul_comm _ _ _

/-- Scaling the second argument scales the convolution by the same factor. -/
theorem cubeConvolution_smul (c : ℝ) (f g : (ι → ZMod 2) → ℝ) :
    cubeConvolution f (c • g) = c • cubeConvolution f g := by
  simp only [cubeConvolution, addRingConvolution_smul c f g (fun _ ↦ Summable.of_finite)]
  exact smul_comm _ _ _

/-- Normalized convolution on the Boolean cube is associative. -/
theorem cubeConvolution_assoc (f g h : (ι → ZMod 2) → ℝ) :
    cubeConvolution (cubeConvolution f g) h = cubeConvolution f (cubeConvolution g h) := by
  simp only [cubeConvolution,
    smul_addRingConvolution _ (addRingConvolution f g) h (fun _ ↦ Summable.of_finite),
    addRingConvolution_smul _ f (addRingConvolution g h) (fun _ ↦ Summable.of_finite),
    addRingConvolution_assoc_of_summable_norm
      (f := f) (g := g) (h := h) Summable.of_finite Summable.of_finite Summable.of_finite]

/-- Convolution with the constant function `1` returns the constant mean. -/
@[simp] theorem cubeConvolution_one (f : (ι → ZMod 2) → ℝ) :
    cubeConvolution f 1 = fun _ ↦ 𝔼 y, f y := by
  ext x
  simp [cubeConvolution_apply]

/-- Convolution with the constant function `1` in the first argument returns the constant mean. -/
@[simp] theorem one_cubeConvolution (f : (ι → ZMod 2) → ℝ) :
    cubeConvolution 1 f = fun _ ↦ 𝔼 y, f y :=
  (cubeConvolution_comm _ _).trans (cubeConvolution_one f)

/-- The Walsh coefficients of a convolution are the products of the corresponding coefficients. -/
@[simp↓] theorem walshCoeff_cubeConvolution (f g : (ι → ZMod 2) → ℝ) (S : Finset ι) :
    walshCoeff (cubeConvolution f g) S = walshCoeff f S * walshCoeff g S := by
  have hsum := (hasSum_addRingConvolution
    (f := fun y ↦ f y * walshAddChar S y) (g := fun y ↦ g y * walshAddChar S y)
    Summable.of_finite Summable.of_finite).tsum_eq
  simp only [tsum_fintype,
    addRingConvolution_mul_of_map_add (walshAddChar S).map_add_eq_mul] at hsum
  simp only [coe_walshAddChar] at hsum
  let n : ℝ := Fintype.card (ι → ZMod 2)
  calc
    _ = ((∑ x, addRingConvolution f g x * walsh S x) / n) / n := by
      simp only [n, walshCoeff_eq_expect_mul_walsh, Fintype.expect_eq_sum_div_card,
        cubeConvolution, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      ring
    _ = _ := by
      rw [hsum]
      simp only [n, walshCoeff_eq_expect_mul_walsh, Fintype.expect_eq_sum_div_card]
      ring

/-- Convolution with a Walsh character selects the corresponding term of the Walsh expansion. -/
@[simp] theorem cubeConvolution_walsh (f : (ι → ZMod 2) → ℝ) (S : Finset ι) :
    cubeConvolution f (walsh S) = walshCoeff f S • walsh S := by
  have h := eq_walsh_smul_walshCoeff (f := cubeConvolution f (walsh S)) (T := S)
    (fun T hT ↦ by simp [hT])
  ext x
  simpa [mul_comm] using congrFun h x

/-- A Walsh character in the first argument selects the corresponding term of the Walsh
expansion of the second argument. -/
@[simp] theorem walsh_cubeConvolution (f : (ι → ZMod 2) → ℝ) (S : Finset ι) :
    cubeConvolution (walsh S) f = walshCoeff f S • walsh S :=
  (cubeConvolution_comm _ _).trans (cubeConvolution_walsh f S)

/-- A Walsh character convolved with itself is unchanged. The convolution of two distinct
Walsh characters is zero. -/
@[simp↓] theorem cubeConvolution_walsh_walsh (S T : Finset ι) :
    cubeConvolution (walsh S) (walsh T) = if S = T then walsh S else 0 := by
  rw [cubeConvolution_walsh, walshCoeff_walsh]
  split_ifs with hST hTS <;> simp_all

end TauCeti
