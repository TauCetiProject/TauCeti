/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Defs
import TauCeti.Algebra.MonoidAlgebra.Basic

/-!
# Counting and probability convolution on a finite group

Counting convolution sums over the group, and in a semiring it gives the coefficient formula
for group-algebra multiplication. Probability convolution scales the counting sum by the inverse
of the cast group order and is zero if that cast vanishes. Both products are associative under the
corresponding coefficient hypotheses.
-/

public section

open scoped BigOperators MonoidAlgebra

namespace TauCeti

variable {A G : Type*} [Group G] [Fintype G]

/-- Counting convolution of functions on a finite group. -/
def countingConvolution [AddCommMonoid A] [Mul A] (f g : G → A) (x : G) : A :=
  ∑ y : G, f (x * y⁻¹) * g y

/-- The counting convolution as a sum over the argument of the right factor. -/
theorem countingConvolution_apply [AddCommMonoid A] [Mul A] (f g : G → A) (x : G) :
    countingConvolution f g x = ∑ y : G, f (x * y⁻¹) * g y :=
  (rfl)

/-- The counting convolution as a sum over the argument of the left factor. -/
theorem countingConvolution_apply_left [AddCommMonoid A] [Mul A] (f g : G → A) (x : G) :
    countingConvolution f g x = ∑ y : G, f y * g (y⁻¹ * x) := by
  rw [countingConvolution_apply]
  exact Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft x)) _ _ fun y ↦ by
    simp [mul_inv_rev, mul_assoc]

/-- The coefficient of a group-algebra product is the counting convolution of its factors. -/
theorem _root_.MonoidAlgebra.coeff_mul_eq_countingConvolution [Semiring A] (a b : A[G]) (x : G) :
    (a * b).coeff x = countingConvolution a.coeff b.coeff x := by
  rw [countingConvolution_apply_left, MonoidAlgebra.coeff_mul_eq_sum]

/-- Counting convolution with zero in the first argument is zero. -/
@[simp] theorem countingConvolution_zero_left [NonUnitalNonAssocSemiring A] (g : G → A) :
    countingConvolution 0 g = 0 := by
  funext x
  simp only [countingConvolution_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

/-- Counting convolution with zero in the second argument is zero. -/
@[simp] theorem countingConvolution_zero_right [NonUnitalNonAssocSemiring A] (f : G → A) :
    countingConvolution f 0 = 0 := by
  funext x
  simp only [countingConvolution_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

/-- Counting convolution is additive in its first argument. -/
theorem countingConvolution_add_left [AddCommMonoid A] [Mul A] [RightDistribClass A]
    (f₁ f₂ g : G → A) :
    countingConvolution (f₁ + f₂) g = countingConvolution f₁ g + countingConvolution f₂ g := by
  funext x
  simp only [countingConvolution_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Counting convolution is additive in its second argument. -/
theorem countingConvolution_add_right [AddCommMonoid A] [Mul A] [LeftDistribClass A]
    (f g₁ g₂ : G → A) :
    countingConvolution f (g₁ + g₂) = countingConvolution f g₁ + countingConvolution f g₂ := by
  funext x
  simp only [countingConvolution_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Counting convolution commutes with scaling its first argument. -/
theorem countingConvolution_smul_left {R : Type*} [AddCommMonoid A] [Mul A]
    [DistribSMul R A] [IsScalarTower R A A] (c : R) (f g : G → A) :
    countingConvolution (c • f) g = c • countingConvolution f g := by
  funext x
  simp only [countingConvolution_apply, Pi.smul_apply, smul_mul_assoc, Finset.smul_sum]

/-- Counting convolution commutes with scaling its second argument. -/
theorem countingConvolution_smul_right {R : Type*} [AddCommMonoid A] [Mul A]
    [DistribSMul R A] [SMulCommClass R A A] (c : R) (f g : G → A) :
    countingConvolution f (c • g) = c • countingConvolution f g := by
  funext x
  simp only [countingConvolution_apply, Pi.smul_apply, mul_smul_comm, Finset.smul_sum]

/-- Counting convolution is associative on functions on a finite group. -/
theorem countingConvolution_assoc [Semiring A] (f g h : G → A) :
    countingConvolution (countingConvolution f g) h =
      countingConvolution f (countingConvolution g h) := by
  let e : A[G] ≃ₗ[A] (G → A) := (MonoidAlgebra.coeffLinearEquiv A (M := G)).trans
    (Finsupp.linearEquivFunOnFinite A A G)
  have hmul (a b : A[G]) : countingConvolution (e a) (e b) = e (a * b) :=
    funext fun x ↦ (MonoidAlgebra.coeff_mul_eq_countingConvolution a b x).symm
  obtain ⟨a, rfl⟩ := e.surjective f
  obtain ⟨b, rfl⟩ := e.surjective g
  obtain ⟨c, rfl⟩ := e.surjective h
  simp only [hmul, mul_assoc]

/-- Counting convolution scaled by the inverse of the cast group order.
If that cast vanishes, the resulting function is zero. -/
def probabilityConvolution [DivisionSemiring A] (f g : G → A) : G → A :=
  (Fintype.card G : A)⁻¹ • countingConvolution f g

/-- Probability convolution scales the counting convolution by the inverse of the cast group
order, giving zero when that cast vanishes. -/
theorem probabilityConvolution_eq_inv_card_smul_countingConvolution [DivisionSemiring A]
    (f g : G → A) :
    probabilityConvolution f g = (Fintype.card G : A)⁻¹ • countingConvolution f g :=
  (rfl)

/-- The probability convolution value is the counting sum times the inverse cast group
order, and is zero when that cast vanishes. -/
theorem probabilityConvolution_apply [DivisionSemiring A] (f g : G → A) (x : G) :
    probabilityConvolution f g x = (Fintype.card G : A)⁻¹ * countingConvolution f g x :=
  (rfl)

/-- Probability convolution with zero in the first argument is zero. -/
@[simp] theorem probabilityConvolution_zero_left [DivisionSemiring A] (g : G → A) :
    probabilityConvolution 0 g = 0 := by
  simp [probabilityConvolution_eq_inv_card_smul_countingConvolution]

/-- Probability convolution with zero in the second argument is zero. -/
@[simp] theorem probabilityConvolution_zero_right [DivisionSemiring A] (f : G → A) :
    probabilityConvolution f 0 = 0 := by
  simp [probabilityConvolution_eq_inv_card_smul_countingConvolution]

/-- Probability convolution is additive in its first argument. -/
theorem probabilityConvolution_add_left [DivisionSemiring A] (f₁ f₂ g : G → A) :
    probabilityConvolution (f₁ + f₂) g =
      probabilityConvolution f₁ g + probabilityConvolution f₂ g := by
  simp only [probabilityConvolution_eq_inv_card_smul_countingConvolution,
    countingConvolution_add_left, smul_add]

/-- Probability convolution is additive in its second argument. -/
theorem probabilityConvolution_add_right [DivisionSemiring A] (f g₁ g₂ : G → A) :
    probabilityConvolution f (g₁ + g₂) =
      probabilityConvolution f g₁ + probabilityConvolution f g₂ := by
  simp only [probabilityConvolution_eq_inv_card_smul_countingConvolution,
    countingConvolution_add_right, smul_add]

/-- Probability convolution commutes with scaling its first argument by compatible scalars. -/
theorem probabilityConvolution_smul_left {R : Type*} [DivisionSemiring A]
    [DistribSMul R A] [IsScalarTower R A A] [SMulCommClass R A A] (c : R) (f g : G → A) :
    probabilityConvolution (c • f) g = c • probabilityConvolution f g := by
  simp only [probabilityConvolution_eq_inv_card_smul_countingConvolution,
    countingConvolution_smul_left]
  exact (smul_comm c _ _).symm

/-- Probability convolution commutes with scaling its second argument. -/
theorem probabilityConvolution_smul_right {R : Type*} [DivisionSemiring A]
    [DistribSMul R A] [SMulCommClass R A A] (c : R) (f g : G → A) :
    probabilityConvolution f (c • g) = c • probabilityConvolution f g := by
  simp only [probabilityConvolution_eq_inv_card_smul_countingConvolution,
    countingConvolution_smul_right]
  exact (smul_comm c _ _).symm

/-- Probability convolution is associative on functions on a finite group. -/
theorem probabilityConvolution_assoc [Semifield A] (f g h : G → A) :
    probabilityConvolution (probabilityConvolution f g) h =
      probabilityConvolution f (probabilityConvolution g h) := by
  simp only [probabilityConvolution_eq_inv_card_smul_countingConvolution,
    countingConvolution_smul_left, countingConvolution_smul_right,
    countingConvolution_assoc]

end TauCeti
