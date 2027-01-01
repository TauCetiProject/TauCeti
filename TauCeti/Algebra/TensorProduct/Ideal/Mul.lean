/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TensorProduct.Ideal

/-!
# Products of extended left ideals

Products of left ideals commute with extension along the right tensor inclusion.
The two tensor factors commute with one another inside the tensor product, so neither
algebra needs to be commutative.
-/

public section

open scoped TensorProduct

namespace Ideal

/-- Extending left ideals along the right tensor inclusion preserves their products, even
when neither tensor factor is commutative. -/
@[simp]
theorem rightTensorIdeal_mul (R S : Type*) {A : Type*} [CommSemiring R] [Semiring S]
    [Semiring A] [Algebra R S] [Algebra R A] (I J : Ideal A) :
    rightTensorIdeal R S (I * J) = rightTensorIdeal R S I * rightTensorIdeal R S J := by
  apply le_antisymm
  · rw [rightTensorIdeal_le_iff, Ideal.mul_le]
    intro x hx y hy
    rw [mem_comap, _root_.map_mul]
    exact mul_mem_mul (includeRight_mem_rightTensorIdeal R S hx)
      (includeRight_mem_rightTensorIdeal R S hy)
  · rw [Ideal.mul_le]
    intro x hx y hy
    obtain ⟨u, rfl⟩ := (mem_rightTensorIdeal_iff R S).mp hx
    obtain ⟨v, rfl⟩ := (mem_rightTensorIdeal_iff R S).mp hy
    clear hx hy
    induction u with
    | add a b ha hb => rw [map_add, add_mul]; exact add_mem ha hb
    | tmul s i =>
      induction v with
      | add a b ha hb => rw [map_add, mul_add]; exact add_mem ha hb
      | tmul t j =>
        rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul]
        exact tmul_mem_rightTensorIdeal R S _ (mul_mem_mul i.property j.property)

end Ideal
