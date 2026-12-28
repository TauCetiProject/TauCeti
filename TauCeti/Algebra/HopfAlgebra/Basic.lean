/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# Hopf algebra morphisms

Mathlib defines morphisms in `HopfAlgCat R` to be bialgebra morphisms; the missing
algebraic fact is that such a morphism automatically preserves the antipode.
We prove that here by the uniqueness of inverses in the convolution monoid. The same uniqueness
shows that a bialgebra carries at most one Hopf algebra structure.

## Main results

* `BialgHomClass.coe_comp_antipode`: a bialgebra morphism between Hopf algebras commutes
  with the antipodes as underlying linear maps.
* `BialgHomClass.map_antipode`: a bialgebra morphism between Hopf algebras commutes with
  the antipodes, pointwise.
* `HopfAlgebra.toBialgebra_injective`: two Hopf algebra structures with the same underlying
  bialgebra are equal.

## References

The proof uses Mathlib's convolution product on linear maps, due to Yaël Dillies,
Michał Mrugała and Yunzhou Xie.
-/

public section

open WithConv

namespace BialgHomClass

variable {R A B F : Type*} [CommSemiring R]
variable [Semiring A] [Semiring B] [HopfAlgebra R A] [HopfAlgebra R B]
variable [FunLike F A B] [BialgHomClass F R A B]

/-- A bialgebra-hom-like map between Hopf algebras commutes with the antipodes, as a statement
about underlying linear maps. -/
@[simp]
theorem coe_comp_antipode (φ : F) :
    (φ : A →ₗ[R] B).comp (HopfAlgebra.antipode R (A := A)) =
      (HopfAlgebra.antipode R (A := B)).comp (φ : A →ₗ[R] B) := by
  -- Postcomposing `S * id = 1` with `φ` makes `φ ∘ S` a left convolution inverse of `φ`;
  -- precomposing `id * S = 1` with `φ` makes `S ∘ φ` a right one.
  apply toConv_injective
  refine left_inv_eq_right_inv (a := toConv (φ : A →ₗ[R] B)) ?_ ?_
  · have h := congr((AlgHom.ofClass φ).convPostcomp $(LinearMap.antipode_mul_id (C := A)))
    rw [map_mul, map_one] at h
    convert h using 2 <;> ext <;> simp
  · have h := congr((CoalgHom.ofClass φ).convPrecomp $(LinearMap.id_mul_antipode (C := B)))
    rw [map_mul, map_one] at h
    convert h using 2 <;> ext <;> simp

/-- A bialgebra-hom-like map between Hopf algebras commutes with the antipodes, pointwise. -/
@[simp]
theorem map_antipode (φ : F) (a : A) :
    φ (HopfAlgebra.antipode R a) = HopfAlgebra.antipode R (φ a) :=
  LinearMap.congr_fun (coe_comp_antipode φ) a

end BialgHomClass

namespace HopfAlgebra

variable {R A : Type*} [CommSemiring R] [Semiring A]

/-- A bialgebra has at most one antipode: two Hopf algebra structures on `A` with the same
underlying bialgebra are equal. -/
theorem toBialgebra_injective :
    Function.Injective fun h : HopfAlgebra R A => h.toBialgebra := by
  intro h₁ h₂ hb
  cases h₁ with | @mk s₁ p₁ q₁ =>
  cases h₂ with | @mk s₂ p₂ q₂ =>
  cases s₁ with | @mk b₁ S₁ =>
  cases s₂ with | @mk b₂ S₂ =>
  obtain rfl : b₁ = b₂ := hb
  -- `S₁` is a left and `S₂` a right convolution inverse of the identity.
  have h₁ : toConv S₁ * toConv LinearMap.id = (1 : WithConv (A →ₗ[R] A)) := by
    rw [LinearMap.convMul_def, LinearMap.convOne_def, ofConv_toConv, ofConv_toConv,
      ← LinearMap.rTensor_def]
    exact congrArg toConv p₁
  have h₂ : toConv LinearMap.id * toConv S₂ = (1 : WithConv (A →ₗ[R] A)) := by
    rw [LinearMap.convMul_def, LinearMap.convOne_def, ofConv_toConv, ofConv_toConv,
      ← LinearMap.lTensor_def]
    exact congrArg toConv q₂
  obtain rfl : S₁ = S₂ := toConv_injective (left_inv_eq_right_inv h₁ h₂)
  rfl

end HopfAlgebra
