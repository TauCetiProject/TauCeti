/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.OreExtension.Derivation
import Mathlib.Algebra.Ring.Opposite
import TauCeti.Algebra.Algebra.Opposite

/-!
# The formal adjoint of a linear differential operator

Let `A` be a commutative algebra with a derivation `D`. The *formal adjoint* of the linear
differential operator `P = ∑ aᵢ Xⁱ` in `D.OperatorRing` is `∑ (-X)ⁱ aᵢ`. It is the unique
anti-automorphism of the ring of differential operators that fixes the coefficients and sends `X` to
`-X`, and it is an involution.

`TauCeti.OreExtension.opRingEquiv` is the variant that fixes `X` instead of changing its sign. It
takes values in the operators for `-D`, whereas the formal adjoint stays in the same ring.

## Main definitions

* `Derivation.OperatorRing.formalAdjoint`: the formal adjoint, as an `R`-linear equivalence.
* `Derivation.OperatorRing.formalAdjointAlgEquiv`: the same map, as an isomorphism of algebras onto
  the opposite algebra.

## Main results

* `Derivation.OperatorRing.formalAdjoint_mul`: the formal adjoint reverses products.
* `Derivation.OperatorRing.formalAdjoint_formalAdjoint`: it is an involution.
* `Derivation.OperatorRing.eq_formalAdjointAlgEquiv`: it is determined by its values on the
  coefficients and on `X`.
* `Derivation.OperatorRing.map_formalAdjoint`: it is natural in the differential algebra.
-/

public section

noncomputable section

open MulOpposite TauCeti TauCeti.OreExtension

namespace Derivation.OperatorRing

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A] {D : Derivation R A A}

variable (D) in
/-- The formal adjoint, as a homomorphism to the opposite ring. -/
private def formalAdjointHom : D.OperatorRing →ₐ[R] D.OperatorRingᵐᵒᵖ :=
  liftAlgHom CAlgHom.toOppositeOfComm (op (-X)) fun a ↦ by
    apply unop_injective
    simp [OperatorRing.X_mul_C]

private theorem formalAdjointHom_C (a : A) : formalAdjointHom D (C a) = op (C a) := by
  simp [formalAdjointHom]

private theorem formalAdjointHom_X : formalAdjointHom D X = op (-X) := by
  simp [formalAdjointHom]

private theorem unop_formalAdjointHom_involutive :
    Function.Involutive fun P : D.OperatorRing ↦ unop (formalAdjointHom D P) := fun P ↦ by
  induction P using induction_on_mul with
  | C a => simp [formalAdjointHom_C]
  | X => simp [formalAdjointHom_X]
  | add P Q hP hQ => simp_all
  | mul P Q hP hQ => simp_all

/-- **The formal adjoint** `∑ aᵢ Xⁱ ↦ ∑ (-X)ⁱ aᵢ` of linear differential operators. It fixes the
coefficients, changes the sign of `X` and reverses products
(`Derivation.OperatorRing.formalAdjoint_mul`). -/
def formalAdjoint : D.OperatorRing ≃ₗ[R] D.OperatorRing :=
  .ofInvolutive ((opLinearEquiv R).symm.toLinearMap ∘ₗ (formalAdjointHom D).toLinearMap)
    unop_formalAdjointHom_involutive

private theorem formalAdjoint_eq (P : D.OperatorRing) :
    formalAdjoint P = unop (formalAdjointHom D P) := (rfl)

@[simp]
theorem formalAdjoint_C (a : A) : formalAdjoint (C a : D.OperatorRing) = C a := by
  simp [formalAdjoint_eq, formalAdjointHom_C]

@[simp]
theorem formalAdjoint_X : formalAdjoint (X : D.OperatorRing) = -X := by
  simp [formalAdjoint_eq, formalAdjointHom_X]

@[simp]
theorem formalAdjoint_one : formalAdjoint (1 : D.OperatorRing) = 1 := by
  simp [formalAdjoint_eq]

/-- **The formal adjoint reverses products.** -/
@[simp]
theorem formalAdjoint_mul (P Q : D.OperatorRing) :
    formalAdjoint (P * Q) = formalAdjoint Q * formalAdjoint P := by
  simp [formalAdjoint_eq]

@[simp]
theorem formalAdjoint_pow (P : D.OperatorRing) (n : ℕ) :
    formalAdjoint (P ^ n) = formalAdjoint P ^ n := by
  simp [formalAdjoint_eq]

/-- The formal adjoint of `a Xⁿ` is `(-X)ⁿ a`. -/
@[simp]
theorem formalAdjoint_monomial (n : ℕ) (a : A) :
    formalAdjoint (monomial n a : D.OperatorRing) = (-X) ^ n * C a := by
  rw [← C_mul_X_pow_eq_monomial, formalAdjoint_mul, formalAdjoint_pow, formalAdjoint_X,
    formalAdjoint_C]

/-- The formal adjoint of `a P` is `P* a`. -/
@[simp]
theorem formalAdjoint_smul (a : A) (P : D.OperatorRing) :
    formalAdjoint (a • P) = formalAdjoint P * C a := by
  rw [smul_eq_C_mul, formalAdjoint_mul, formalAdjoint_C]

/-- **The formal adjoint is an involution.** -/
@[simp]
theorem formalAdjoint_formalAdjoint (P : D.OperatorRing) :
    formalAdjoint (formalAdjoint P) = P :=
  unop_formalAdjointHom_involutive P

@[simp]
theorem formalAdjoint_symm : (formalAdjoint (D := D)).symm = formalAdjoint :=
  (rfl)

variable (D) in
/-- The formal adjoint as an isomorphism of the algebra of differential operators with its opposite
algebra. -/
def formalAdjointAlgEquiv : D.OperatorRing ≃ₐ[R] D.OperatorRingᵐᵒᵖ :=
  .ofLinearEquiv (formalAdjoint.trans (opLinearEquiv R)) fun P Q ↦ by simp

@[simp]
theorem formalAdjointAlgEquiv_apply (P : D.OperatorRing) :
    formalAdjointAlgEquiv D P = op (formalAdjoint P) :=
  (rfl)

@[simp]
theorem formalAdjointAlgEquiv_symm_apply (P : D.OperatorRingᵐᵒᵖ) :
    (formalAdjointAlgEquiv D).symm P = formalAdjoint (unop P) :=
  (rfl)

/-- **Uniqueness of the formal adjoint.** It is the only homomorphism to the opposite algebra which
fixes the coefficients and sends `X` to `-X`. -/
theorem eq_formalAdjointAlgEquiv {f : D.OperatorRing →ₐ[R] D.OperatorRingᵐᵒᵖ}
    (hC : ∀ a, f (C a) = op (C a)) (hX : f X = op (-X)) : f = formalAdjointAlgEquiv D :=
  algHom_ext (fun a ↦ by simp [hC]) (by simp [hX])

/-- The formal adjoint commutes with the maps of rings of differential operators induced by
homomorphisms of differential algebras. -/
theorem map_formalAdjoint {R' A' : Type*} [CommSemiring R'] [CommRing A'] [Algebra R' A']
    {D' : Derivation R' A' A'} (φ : A →+* A') (hφ : ∀ a, φ (D a) = D' (φ a))
    (P : D.OperatorRing) : map φ hφ (formalAdjoint P) = formalAdjoint (map φ hφ P) := by
  induction P using induction_on_mul with
  | C a => simp
  | X => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul P Q hP hQ => simp [hP, hQ]

end Derivation.OperatorRing
