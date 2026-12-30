/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A sharp degree-two kernel in Maynard's fibre form

On the triangle, the four symmetric monomials of weighted degree at most
two are independent. Yet the second quadratic form in Maynard (8.11)
already has a one-dimensional kernel on this space. We calculate the
kernel and exhibit its generator with squared norm 1/45. In degree at most
one the form is positive definite.

## References

* James Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015),
  p. 411, between Lemmas 8.2 and 8.3. The assertion of positive definiteness
  for the second form needs qualification.
-/

public noncomputable section

namespace TauCeti.SieveMaynard

open Set

/-- The full symmetric quadratic family on the triangle, in the basis
`1, 1-P₁, (1-P₁)², P₂`. -/
def maynardQuadratic (a b c d x y : ℝ) : ℝ :=
  a + b * (1 - (x + y)) + c * (1 - (x + y)) ^ 2 + d * (x ^ 2 + y ^ 2)

/-- Pointwise formula for the symmetric quadratic in Maynard's basis. -/
theorem maynardQuadratic_def (a b c d x y : ℝ) :
    maynardQuadratic a b c d x y =
      a + b * (1 - (x + y)) + c * (1 - (x + y)) ^ 2 + d * (x ^ 2 + y ^ 2) := (rfl)

/-- The two coordinate slices give the same function. -/
theorem maynardQuadratic_comm (a b c d x y : ℝ) :
    maynardQuadratic a b c d x y = maynardQuadratic a b c d y x := by
  rw [maynardQuadratic, maynardQuadratic, add_comm x y, add_comm (x ^ 2)]

/-- The four coefficients are determined by restriction to the triangle. -/
theorem maynardQuadratic_eq_zero_iff (a b c d : ℝ) :
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 1 → maynardQuadratic a b c d x y = 0) ↔
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  constructor
  · intro h
    have h₀ := h 0 0 le_rfl le_rfl (by norm_num)
    have h₁ := h 1 0 zero_le_one le_rfl (by norm_num)
    have h₂ := h (1 / 2) 0 (by norm_num) le_rfl (by norm_num)
    have h₃ := h (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    unfold maynardQuadratic at h₀ h₁ h₂ h₃
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    simp [maynardQuadratic]

/-- Integrating the first coordinate leaves a cubic in the length of the slice. -/
theorem integral_maynardQuadratic (a b c d y : ℝ) :
    (∫ x in (0 : ℝ)..(1 - y), maynardQuadratic a b c d x y) =
      (1 - y) * ((a + d) + (b / 2 - 2 * d) * (1 - y) +
        (c / 3 + 4 * d / 3) * (1 - y) ^ 2) := by
  have expand (x : ℝ) : maynardQuadratic a b c d x y =
      (a + b * (1 - y) + c * (1 - y) ^ 2 + d * y ^ 2) +
        (-b - 2 * c * (1 - y)) * x + (c + d) * x ^ 2 := by
    unfold maynardQuadratic
    ring
  simp_rw [expand]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  · norm_num [smul_eq_mul]
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- The fibre form vanishes exactly on the line spanned by `(-1,4,-4,1)`. -/
theorem integral_sq_integral_maynardQuadratic_eq_zero_iff (a b c d : ℝ) :
    (∫ y in (0 : ℝ)..1, (∫ x in (0 : ℝ)..(1 - y), maynardQuadratic a b c d x y) ^ 2) = 0 ↔
      a = -d ∧ b = 4 * d ∧ c = -4 * d := by
  simp_rw [integral_maynardQuadratic]
  let f := fun y : ℝ ↦ (1 - y) * ((a + d) + (b / 2 - 2 * d) * (1 - y) +
    (c / 3 + 4 * d / 3) * (1 - y) ^ 2)
  constructor
  · intro h
    have he (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : f y = 0 := by
      by_contra hn
      have hc : Continuous (fun y ↦ f y ^ 2) := by unfold f; fun_prop
      exact (intervalIntegral.integral_pos zero_lt_one hc.continuousOn
        (fun _ _ ↦ sq_nonneg _) ⟨y, hy, sq_pos_of_ne_zero hn⟩).ne' h
    have h₀ := he 0 (by norm_num)
    have h₁ := he (1 / 2) (by norm_num)
    have h₂ := he (1 / 3) (by norm_num)
    unfold f at h₀ h₁ h₂
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    ring_nf
    simp

/-- No nonzero constant or linear combination of `1` and `1-P₁` annihilates the fibre form. -/
theorem integral_sq_integral_maynardLinear_pos_iff (a b : ℝ) :
    0 < (∫ y in (0 : ℝ)..1, (∫ x in (0 : ℝ)..(1 - y), maynardQuadratic a b 0 0 x y) ^ 2) ↔
      a ≠ 0 ∨ b ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, integral_sq_integral_maynardQuadratic_eq_zero_iff]
  have hn : 0 ≤ (∫ y in (0 : ℝ)..1,
      (∫ x in (0 : ℝ)..(1 - y), maynardQuadratic a b 0 0 x y) ^ 2) :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  simp only [hn, true_and, mul_zero, neg_zero, and_true]
  tauto

/-- A generator of the kernel of the quadratic fibre form. -/
def maynardTriangleKernel (x y : ℝ) : ℝ :=
  x ^ 2 + y ^ 2 - (1 - 2 * (x + y)) ^ 2

/-- Pointwise formula for the quadratic generator of the kernel. -/
theorem maynardTriangleKernel_def (x y : ℝ) :
    maynardTriangleKernel x y = x ^ 2 + y ^ 2 - (1 - 2 * (x + y)) ^ 2 := (rfl)

/-- The generator belongs to the four-dimensional family in the statement of Lemma 8.2. -/
theorem maynardTriangleKernel_eq (x y : ℝ) :
    maynardTriangleKernel x y = maynardQuadratic (-1) 4 (-4) 1 x y := by
  unfold maynardTriangleKernel maynardQuadratic
  ring

/-- The two families of coordinate integrals vanish pointwise. -/
@[simp] theorem integral_maynardTriangleKernel (y : ℝ) :
    (∫ x in (0 : ℝ)..(1 - y), maynardTriangleKernel x y) = 0 ∧
    (∫ x in (0 : ℝ)..(1 - y), maynardTriangleKernel y x) = 0 := by
  simp_rw [maynardTriangleKernel_eq, maynardQuadratic_comm _ _ _ _ y, integral_maynardQuadratic]
  constructor <;> ring

private theorem integral_sq_maynardTriangleKernel_slice (y : ℝ) :
    ∫ x in (0 : ℝ)..(1 - y), maynardTriangleKernel x y ^ 2 =
      4 / 3 * (1 - y) ^ 3 + (-10 / 3) * (1 - y) ^ 4 + 32 / 15 * (1 - y) ^ 5 := by
  let a := 2 * (1 - y) - 3 * (1 - y) ^ 2
  let b := 4 - 8 * y
  have expand (x : ℝ) : maynardTriangleKernel x y ^ 2 =
      a ^ 2 + (2 * a * b) * x + (b ^ 2 - 6 * a) * x ^ 2 +
        (-6 * b) * x ^ 3 + 9 * x ^ 4 := by
    unfold a b maynardTriangleKernel
    ring
  simp_rw [expand]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_add, intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_const_mul (2 * a * b), integral_id]
    simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_pow, smul_eq_mul]
    unfold a b
    norm_num
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- The generator nevertheless has strictly positive squared norm on the triangle. -/
@[simp] theorem integral_sq_maynardTriangleKernel :
    ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(1 - y), maynardTriangleKernel x y ^ 2 =
      (1 : ℝ) / 45 := by
  simp_rw [integral_sq_maynardTriangleKernel_slice]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add]
  · have h (n : ℕ) : ∫ y in (0 : ℝ)..1, (1 - y) ^ n = 1 / (n + 1 : ℝ) := by
      rw [intervalIntegral.integral_comp_sub_left (fun y ↦ y ^ n) 1, integral_pow]
      simp
    simp only [intervalIntegral.integral_const_mul, h]
    norm_num
  all_goals apply Continuous.intervalIntegrable; fun_prop

end TauCeti.SieveMaynard
