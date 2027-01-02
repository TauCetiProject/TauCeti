/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.Algebra.Vertex.Poisson.Quotient
public import TauCeti.Algebra.Vertex.Poisson.Transport
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# Differential polynomial examples of Poisson vertex operations

On pairs of rational polynomials, componentwise differentiation is nonzero. The
zero-product PVA admits the nonzero proper kernel of the first projection as a
stable ideal, and swapping the two factors gives a nonidentity transport equivalence.
The examples use only the public application and projection lemmas of the constructions,
and the example objects are not exposed.

This contribution was aided by Muse Spark and Codex; Claude also assisted.
-/

public section

namespace TauCeti.PoissonVertexAlgebra.Examples
noncomputable section
open Polynomial

/-- Componentwise differentiation on pairs of rational polynomials. -/
def polynomialProductTranslation :
    Derivation ℚ (ℚ[X] × ℚ[X]) (ℚ[X] × ℚ[X]) :=
  Derivation.mk' (derivative.prodMap derivative) fun a b ↦ by
    ext <;> simp [derivative_mul, add_comm, mul_comm]

/-- Componentwise differentiation differentiates each factor. -/
theorem polynomialProductTranslation_apply (x : ℚ[X] × ℚ[X]) :
    polynomialProductTranslation x = (derivative x.1, derivative x.2) := by
  rw [polynomialProductTranslation, Derivation.coe_mk', LinearMap.prodMap_apply]

/-- The zero-product PVA with nonzero polynomial translation. -/
def polynomialProduct : TauCeti.PoissonVertexAlgebra ℚ (ℚ[X] × ℚ[X]) :=
  polynomialProductTranslation.zeroPoissonVertexAlgebra

/-- The translation of the example PVA is componentwise differentiation. -/
theorem polynomialProduct_translation :
    polynomialProduct.translation = polynomialProductTranslation := by
  rw [polynomialProduct, Derivation.zeroPoissonVertexAlgebra_translation]

/-- Every product of the example PVA vanishes. -/
theorem polynomialProduct_mode (n : ℕ) (x y : ℚ[X] × ℚ[X]) :
    polynomialProduct.mode n x y = 0 := by
  rw [polynomialProduct, Derivation.zeroPoissonVertexAlgebra_mode]

/-- A nonzero proper ideal stable under componentwise differentiation. -/
def firstProjectionKernel : Ideal (ℚ[X] × ℚ[X]) :=
  RingHom.ker (RingHom.fst ℚ[X] ℚ[X])

/-- Membership in the kernel of the first projection means a zero first factor. -/
theorem mem_firstProjectionKernel {x : ℚ[X] × ℚ[X]} :
    x ∈ firstProjectionKernel ↔ x.1 = 0 := by
  rw [firstProjectionKernel, RingHom.mem_ker, RingHom.coe_fst]

/-- Translation preserves the kernel of the first projection. -/
theorem translation_mem {x : ℚ[X] × ℚ[X]} (hx : x ∈ firstProjectionKernel) :
    polynomialProduct.translation x ∈ firstProjectionKernel := by
  rw [mem_firstProjectionKernel] at hx ⊢
  rw [polynomialProduct_translation, polynomialProductTranslation_apply, hx, derivative_zero]

/-- All modes take values in the ideal, so it is stable in both slots. -/
theorem mode_mem (n : ℕ) (x y : ℚ[X] × ℚ[X]) :
    polynomialProduct.mode n x y ∈ firstProjectionKernel := by
  rw [polynomialProduct_mode]
  exact Ideal.zero_mem _

/-- The PVA projection onto this nontrivial stable ideal quotient. -/
def polynomialQuotientProjection :
    Hom polynomialProduct (polynomialProduct.quotient firstProjectionKernel
      (fun _ => translation_mem) (fun n x _ y => mode_mem n x y)) :=
  polynomialProduct.quotientHom firstProjectionKernel
    (fun _ => translation_mem) (fun n x _ y => mode_mem n x y)

/-- The example projection acts by the quotient map. -/
theorem polynomialQuotientProjection_apply (x : ℚ[X] × ℚ[X]) :
    polynomialQuotientProjection x = Ideal.Quotient.mk firstProjectionKernel x := by
  rw [polynomialQuotientProjection, quotientHom_apply]

/-- Swapping the polynomial factors is an algebra equivalence. -/
def swapPolynomials : (ℚ[X] × ℚ[X]) ≃ₐ[ℚ] (ℚ[X] × ℚ[X]) :=
  RingEquiv.prodComm.toRatAlgEquiv

/-- Factor swapping exchanges the two factors. -/
theorem swapPolynomials_apply (x : ℚ[X] × ℚ[X]) : swapPolynomials x = (x.2, x.1) := by
  rw [swapPolynomials, RingEquiv.coe_toRatAlgEquiv, RingEquiv.coe_prodComm, Prod.swap]

/-- Factor swapping commutes with componentwise differentiation. -/
theorem swap_translation (x : ℚ[X] × ℚ[X]) :
    swapPolynomials (polynomialProductTranslation x) =
      polynomialProduct.translation (swapPolynomials x) := by
  rw [polynomialProduct_translation, swapPolynomials_apply, swapPolynomials_apply,
    polynomialProductTranslation_apply, polynomialProductTranslation_apply]

/-- The canonical transport equivalence for nonidentity factor swapping. -/
def polynomialSwapEquiv :
    Equiv (polynomialProduct.transport swapPolynomials
      polynomialProductTranslation swap_translation) polynomialProduct :=
  polynomialProduct.transportEquiv swapPolynomials
    polynomialProductTranslation swap_translation

/-- The transport equivalence exchanges the two factors. -/
theorem polynomialSwapEquiv_apply (x : ℚ[X] × ℚ[X]) :
    polynomialSwapEquiv x = (x.2, x.1) := by
  rw [polynomialSwapEquiv, transportEquiv_apply, swapPolynomials_apply]

example : TauCeti.PoissonVertexAlgebra ℂ ℂ :=
  (0 : Derivation ℂ ℂ ℂ).zeroPoissonVertexAlgebra

example : polynomialQuotientProjection.comp (Hom.id polynomialProduct) =
    polynomialQuotientProjection := by
  ext x
  rw [Hom.comp_apply, Hom.id_apply]

example : polynomialProduct.translation (X, 0) = (1, 0) := by
  rw [polynomialProduct_translation, polynomialProductTranslation_apply, derivative_X,
    derivative_zero]

example : ((0, 1) : ℚ[X] × ℚ[X]) ∈ firstProjectionKernel :=
  mem_firstProjectionKernel.mpr rfl

example : ((0, 1) : ℚ[X] × ℚ[X]) ≠ 0 := by simp

example : ((1, 0) : ℚ[X] × ℚ[X]) ∉ firstProjectionKernel := by
  rw [mem_firstProjectionKernel]
  exact one_ne_zero

example : polynomialQuotientProjection (0, 1) = 0 := by
  rw [polynomialQuotientProjection_apply, Ideal.Quotient.eq_zero_iff_mem]
  exact mem_firstProjectionKernel.mpr rfl

example : polynomialQuotientProjection (1, 0) ≠ 0 := by
  rw [polynomialQuotientProjection_apply, Ne, Ideal.Quotient.eq_zero_iff_mem,
    mem_firstProjectionKernel]
  exact one_ne_zero

-- The quotient's universal property: the projection is the lift of itself.
example : polynomialProduct.quotientLift firstProjectionKernel (fun _ => translation_mem)
    (fun n x _ y => mode_mem n x y) polynomialQuotientProjection
    (fun a ha => by
      rw [polynomialQuotientProjection_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact ha) = Hom.id _ := by
  refine (eq_quotientLift _ _ _ _ _ _ ?_).symm
  ext x
  rw [Hom.comp_apply, Hom.id_apply, polynomialQuotientProjection]

example : polynomialSwapEquiv (X, 0) = (0, X) := polynomialSwapEquiv_apply _

example : polynomialSwapEquiv (1, 0) ≠ (1, 0) := by
  rw [polynomialSwapEquiv_apply]
  simp

example : polynomialSwapEquiv.symm (polynomialSwapEquiv (X, 0)) = (X, 0) :=
  polynomialSwapEquiv.symm_apply_apply _

example : polynomialSwapEquiv.trans polynomialSwapEquiv.symm =
    Equiv.refl (polynomialProduct.transport swapPolynomials
      polynomialProductTranslation swap_translation) :=
  polynomialSwapEquiv.self_trans_symm

example : polynomialSwapEquiv.symm.trans polynomialSwapEquiv = Equiv.refl polynomialProduct :=
  polynomialSwapEquiv.symm_trans_self

example : Equiv.ofBijective polynomialSwapEquiv.toHom
    (by rw [Equiv.toHom_toAlgHom]; exact polynomialSwapEquiv.toAlgEquiv.bijective) (X, 0) =
      polynomialSwapEquiv (X, 0) := by
  rw [Equiv.ofBijective_apply, Equiv.toHom_apply]

end
end TauCeti.PoissonVertexAlgebra.Examples
