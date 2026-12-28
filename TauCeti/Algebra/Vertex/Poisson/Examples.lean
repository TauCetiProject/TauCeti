/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.Algebra.Vertex.Poisson.Quotient
public import TauCeti.Algebra.Vertex.Poisson.Transport
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Algebra.Rat

/-!
# Differential polynomial examples of Poisson vertex operations

On pairs of rational polynomials, componentwise differentiation is nonzero. The
zero-product PVA admits the nonzero proper kernel of the first projection as a
stable ideal, and swapping the two factors gives a nonidentity transport equivalence.

This contribution was aided by Muse Spark and Codex; Claude also assisted.
-/

public section

namespace TauCeti.PoissonVertexAlgebra.Examples
noncomputable section
open Polynomial

/-- Componentwise differentiation on pairs of rational polynomials. -/
@[expose] def polynomialProductTranslation :
    Derivation ℚ (ℚ[X] × ℚ[X]) (ℚ[X] × ℚ[X]) where
  toFun x := (derivative x.1, derivative x.2)
  map_add' x y := by ext <;> simp [derivative_add]
  map_smul' c x := by ext <;> simp
  map_one_eq_zero' := by ext <;> simp
  leibniz' x y := by ext <;> simp [derivative_mul, add_comm, mul_comm]

/-- The zero-product PVA with nonzero polynomial translation. -/
@[expose] def polynomialProduct :
    TauCeti.PoissonVertexAlgebra ℚ (ℚ[X] × ℚ[X]) :=
  PoissonVertexAlgebra.zero polynomialProductTranslation

/-- A nonzero proper ideal stable under componentwise differentiation. -/
def firstProjectionKernel : Ideal (ℚ[X] × ℚ[X]) :=
  (AlgHom.fst ℚ ℚ[X] ℚ[X]).toRingHom.ker

/-- Translation preserves the kernel of the first projection. -/
theorem translation_mem {x : ℚ[X] × ℚ[X]} (hx : x ∈ firstProjectionKernel) :
    polynomialProduct.translation x ∈ firstProjectionKernel := by
  change x.1 = 0 at hx
  change derivative x.1 = 0
  rw [hx, derivative_zero]

/-- All modes take values in the ideal, so it is stable in both slots. -/
theorem mode_mem (n : ℕ) (x y : ℚ[X] × ℚ[X]) :
    polynomialProduct.mode n x y ∈ firstProjectionKernel := by
  change (0 : ℚ[X]) = 0
  rfl

/-- The PVA projection onto this nontrivial stable ideal quotient. -/
@[expose] def polynomialQuotientProjection :
    Hom polynomialProduct (polynomialProduct.quotient firstProjectionKernel
      (fun _ => translation_mem) (fun n x _ y => mode_mem n x y)) :=
  polynomialProduct.quotientHom firstProjectionKernel
    (fun _ => translation_mem) (fun n x _ y => mode_mem n x y)

/-- Swapping the polynomial factors is an algebra equivalence. -/
@[expose] def swapPolynomials : (ℚ[X] × ℚ[X]) ≃ₐ[ℚ] (ℚ[X] × ℚ[X]) where
  __ := (RingEquiv.prodComm : (ℚ[X] × ℚ[X]) ≃+* (ℚ[X] × ℚ[X]))
  map_smul' _ _ := rfl

/-- Factor swapping commutes with componentwise differentiation. -/
theorem swap_translation (x : ℚ[X] × ℚ[X]) :
    swapPolynomials (polynomialProductTranslation x) =
      polynomialProduct.translation (swapPolynomials x) := rfl

/-- The canonical transport equivalence for nonidentity factor swapping. -/
@[expose] def polynomialSwapEquiv :
    Equiv (polynomialProduct.transport swapPolynomials
      polynomialProductTranslation swap_translation) polynomialProduct :=
  polynomialProduct.transportEquiv swapPolynomials
    polynomialProductTranslation swap_translation

example : TauCeti.PoissonVertexAlgebra ℂ ℂ :=
  PoissonVertexAlgebra.zero (0 : Derivation ℂ ℂ ℂ)

example : polynomialQuotientProjection.comp (Hom.id polynomialProduct) =
    polynomialQuotientProjection := by
  ext x
  rfl

example : polynomialProduct.translation (X, 0) = (1, 0) := by
  change (derivative X, derivative (0 : ℚ[X])) = _
  simp

example : ((0, 1) : ℚ[X] × ℚ[X]) ∈ firstProjectionKernel := rfl

example : ((0, 1) : ℚ[X] × ℚ[X]) ≠ 0 := by simp

example : ((1, 0) : ℚ[X] × ℚ[X]) ∉ firstProjectionKernel := by
  change (1 : ℚ[X]) ≠ 0
  exact one_ne_zero

example : polynomialQuotientProjection (0, 1) = 0 := by
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (show (0, 1) ∈ firstProjectionKernel from rfl)

example : polynomialQuotientProjection (1, 0) ≠ 0 := by
  intro h
  have hm := Ideal.Quotient.eq_zero_iff_mem.mp h
  change (1 : ℚ[X]) = 0 at hm
  exact one_ne_zero hm

example : polynomialSwapEquiv (X, 0) = (0, X) := rfl

example : polynomialSwapEquiv (1, 0) ≠ (1, 0) := by
  change ((0, 1) : ℚ[X] × ℚ[X]) ≠ (1, 0)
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
    polynomialSwapEquiv.toAlgEquiv.bijective (X, 0) = polynomialSwapEquiv (X, 0) := rfl

end
end TauCeti.PoissonVertexAlgebra.Examples
