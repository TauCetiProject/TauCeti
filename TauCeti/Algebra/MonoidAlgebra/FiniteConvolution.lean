/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import TauCeti.Algebra.MonoidAlgebra.Basic

/-!
# Counting and normalized convolution on a finite group

Counting convolution sums over the group, and in a semiring it gives the coefficient formula
for group-algebra multiplication; point masses multiply as in the group algebra
(`TauCeti.countingConvolution_single_single`). Normalized convolution scales the counting sum by
the inverse of the cast group order and is zero if that cast vanishes. Both products are
associative under the corresponding coefficient hypotheses.

The elements of the monoid algebra `S[M]` of a finite type `M` are the functions on `M`, by the
linear equivalence `MonoidAlgebra.coeffFunLinearEquiv`. For a finite group it carries the product
of the group algebra to the counting convolution (`MonoidAlgebra.coeffFunLinearEquiv_mul`).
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

/-- Counting convolution on a commutative finite group is commutative. -/
theorem countingConvolution_comm [IsMulCommutative G] [AddCommMonoid A] [CommMagma A]
    (f g : G → A) : countingConvolution f g = countingConvolution g f := by
  funext x
  rw [countingConvolution_apply_left, countingConvolution_apply]
  exact Fintype.sum_congr _ _ fun y ↦ by rw [mul_comm' y⁻¹ x, mul_comm]

/-- A class function commutes with every function under counting convolution: if
`f (a * b) = f (b * a)` for all `a b`, then `f * g = g * f`. -/
theorem countingConvolution_comm_of_apply_mul_comm [AddCommMonoid A] [CommMagma A] {f : G → A}
    (hf : ∀ a b, f (a * b) = f (b * a)) (g : G → A) :
    countingConvolution f g = countingConvolution g f := by
  funext x
  rw [countingConvolution_apply, countingConvolution_apply_left]
  exact Fintype.sum_congr _ _ fun y ↦ by rw [hf, mul_comm]

/-- The coefficient of a group-algebra product is the counting convolution of its factors. -/
theorem _root_.MonoidAlgebra.coeff_mul_eq_countingConvolution [Semiring A] (a b : A[G]) (x : G) :
    (a * b).coeff x = countingConvolution a.coeff b.coeff x := by
  rw [countingConvolution_apply_left, MonoidAlgebra.coeff_mul_eq_sum]

/-- The function of the coefficients of a product in the group algebra of a finite group is the
counting convolution of the functions of the coefficients of its factors. -/
theorem _root_.MonoidAlgebra.coeffFunLinearEquiv_mul {R : Type*} [Semiring R] [Semiring A]
    [Module R A] (a b : A[G]) :
    MonoidAlgebra.coeffFunLinearEquiv R (a * b) =
      countingConvolution (MonoidAlgebra.coeffFunLinearEquiv R a)
        (MonoidAlgebra.coeffFunLinearEquiv R b) := by
  funext x
  simp only [MonoidAlgebra.coeffFunLinearEquiv_apply,
    MonoidAlgebra.coeff_mul_eq_countingConvolution, countingConvolution_apply]

/-- The counting convolution of two point masses is the point mass at the product, with the
product of the values. -/
@[simp] theorem countingConvolution_single_single [DecidableEq G] [NonUnitalNonAssocSemiring A]
    (a b : G) (r s : A) :
    countingConvolution (Pi.single a r) (Pi.single b s) = Pi.single (a * b) (r * s) := by
  funext x
  rw [countingConvolution_apply, Fintype.sum_eq_single b fun y hy ↦ by
    rw [Pi.single_eq_of_ne hy, mul_zero]]
  simp [Pi.single_apply, mul_inv_eq_iff_eq_mul]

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
  obtain ⟨a, rfl⟩ := (MonoidAlgebra.coeffFunLinearEquiv A).surjective f
  obtain ⟨b, rfl⟩ := (MonoidAlgebra.coeffFunLinearEquiv A).surjective g
  obtain ⟨c, rfl⟩ := (MonoidAlgebra.coeffFunLinearEquiv A).surjective h
  simp only [← MonoidAlgebra.coeffFunLinearEquiv_mul, mul_assoc]

/-- Counting convolution scaled by the inverse of the cast group order.
If that cast vanishes, the resulting function is zero. -/
def normalizedConvolution [DivisionSemiring A] (f g : G → A) : G → A :=
  (Fintype.card G : A)⁻¹ • countingConvolution f g

/-- Normalized convolution scales the counting convolution by the inverse of the cast group
order, giving zero when that cast vanishes. -/
theorem normalizedConvolution_eq_inv_card_smul_countingConvolution [DivisionSemiring A]
    (f g : G → A) :
    normalizedConvolution f g = (Fintype.card G : A)⁻¹ • countingConvolution f g :=
  (rfl)

/-- The normalized convolution value is the counting sum times the inverse cast group
order, and is zero when that cast vanishes. -/
theorem normalizedConvolution_apply [DivisionSemiring A] (f g : G → A) (x : G) :
    normalizedConvolution f g x = (Fintype.card G : A)⁻¹ * countingConvolution f g x :=
  (rfl)

/-- Normalized convolution with zero in the first argument is zero. -/
@[simp] theorem normalizedConvolution_zero_left [DivisionSemiring A] (g : G → A) :
    normalizedConvolution 0 g = 0 := by
  simp [normalizedConvolution_eq_inv_card_smul_countingConvolution]

/-- Normalized convolution with zero in the second argument is zero. -/
@[simp] theorem normalizedConvolution_zero_right [DivisionSemiring A] (f : G → A) :
    normalizedConvolution f 0 = 0 := by
  simp [normalizedConvolution_eq_inv_card_smul_countingConvolution]

/-- Normalized convolution is additive in its first argument. -/
theorem normalizedConvolution_add_left [DivisionSemiring A] (f₁ f₂ g : G → A) :
    normalizedConvolution (f₁ + f₂) g =
      normalizedConvolution f₁ g + normalizedConvolution f₂ g := by
  simp only [normalizedConvolution_eq_inv_card_smul_countingConvolution,
    countingConvolution_add_left, smul_add]

/-- Normalized convolution is additive in its second argument. -/
theorem normalizedConvolution_add_right [DivisionSemiring A] (f g₁ g₂ : G → A) :
    normalizedConvolution f (g₁ + g₂) =
      normalizedConvolution f g₁ + normalizedConvolution f g₂ := by
  simp only [normalizedConvolution_eq_inv_card_smul_countingConvolution,
    countingConvolution_add_right, smul_add]

/-- Normalized convolution commutes with scaling its first argument by compatible scalars. -/
theorem normalizedConvolution_smul_left {R : Type*} [DivisionSemiring A]
    [DistribSMul R A] [IsScalarTower R A A] [SMulCommClass R A A] (c : R) (f g : G → A) :
    normalizedConvolution (c • f) g = c • normalizedConvolution f g := by
  simp only [normalizedConvolution_eq_inv_card_smul_countingConvolution,
    countingConvolution_smul_left]
  exact (smul_comm c _ _).symm

/-- Normalized convolution commutes with scaling its second argument. -/
theorem normalizedConvolution_smul_right {R : Type*} [DivisionSemiring A]
    [DistribSMul R A] [SMulCommClass R A A] (c : R) (f g : G → A) :
    normalizedConvolution f (c • g) = c • normalizedConvolution f g := by
  simp only [normalizedConvolution_eq_inv_card_smul_countingConvolution,
    countingConvolution_smul_right]
  exact (smul_comm c _ _).symm

/-- A class function commutes with every function under normalized convolution. -/
theorem normalizedConvolution_comm_of_apply_mul_comm [Semifield A] {f : G → A}
    (hf : ∀ a b, f (a * b) = f (b * a)) (g : G → A) :
    normalizedConvolution f g = normalizedConvolution g f := by
  rw [normalizedConvolution, normalizedConvolution, countingConvolution_comm_of_apply_mul_comm hf]

/-- Normalized convolution is associative on functions on a finite group. -/
theorem normalizedConvolution_assoc [Semifield A] (f g h : G → A) :
    normalizedConvolution (normalizedConvolution f g) h =
      normalizedConvolution f (normalizedConvolution g h) := by
  simp only [normalizedConvolution_eq_inv_card_smul_countingConvolution,
    countingConvolution_smul_left, countingConvolution_smul_right,
    countingConvolution_assoc]

end TauCeti
