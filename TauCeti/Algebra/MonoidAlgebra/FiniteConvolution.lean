/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.LinearAlgebra.Finsupp.Defs
import TauCeti.Algebra.MonoidAlgebra.Basic

/-!
# Counting and probability convolution on a finite group

Counting convolution sums over the group, and in a semiring it gives the coefficient formula
for group-algebra multiplication. Probability convolution scales the counting sum by the inverse
of the group order. Both products are associative under the corresponding coefficient hypotheses.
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

/-- Counting convolution is associative on functions on a finite group. -/
theorem countingConvolution_assoc [Semiring A] (f g h : G → A) :
    countingConvolution (countingConvolution f g) h =
      countingConvolution f (countingConvolution g h) := by
  let e : A[G] ≃ₗ[A] (G → A) := (MonoidAlgebra.coeffLinearEquiv A (M := G)).trans
    (Finsupp.linearEquivFunOnFinite A A G)
  have hmul (a b : A[G]) : countingConvolution (e a) (e b) = e (a * b) :=
    funext fun x ↦ (countingConvolution_apply_left _ _ x).trans
      (MonoidAlgebra.coeff_mul_eq_sum a b x).symm
  obtain ⟨a, rfl⟩ := e.surjective f
  obtain ⟨b, rfl⟩ := e.surjective g
  obtain ⟨c, rfl⟩ := e.surjective h
  simp only [hmul, mul_assoc]

/-- Convolution with respect to the uniform probability normalization on the group. -/
def probabilityConvolution [DivisionSemiring A] (f g : G → A) : G → A :=
  (Fintype.card G : A)⁻¹ • countingConvolution f g

/-- The probability convolution divides the counting sum by the group order. -/
theorem probabilityConvolution_apply [DivisionSemiring A] (f g : G → A) (x : G) :
    probabilityConvolution f g x = (Fintype.card G : A)⁻¹ * countingConvolution f g x :=
  (rfl)

/-- Probability convolution is associative on functions on a finite group. -/
theorem probabilityConvolution_assoc [Semifield A] (f g h : G → A) :
    probabilityConvolution (probabilityConvolution f g) h =
      probabilityConvolution f (probabilityConvolution g h) := by
  let c : A := (Fintype.card G : A)⁻¹
  have hleft (u v : G → A) : countingConvolution (c • u) v = c • countingConvolution u v := by
    funext x
    simp only [countingConvolution_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hright (u v : G → A) : countingConvolution u (c • v) = c • countingConvolution u v := by
    funext x
    simp only [countingConvolution_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  unfold probabilityConvolution
  rw [hleft, hright, countingConvolution_assoc]

end TauCeti
