/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Homogeneous.Action
public import TauCeti.LinearAlgebra.SymmetricPower.Algebra
public import TauCeti.RepresentationTheory.ClassicalGroups.Standard
public import TauCeti.RepresentationTheory.SymmetricPower
public import TauCeti.RepresentationTheory.Tensor.External
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.RepresentationTheory.ClassicalGroups.Diagonal
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic

/-!
# Symmetric powers and forms on rectangular matrices

In the tensor product of the two standard representations, the tensor of the `i`-th and `j`-th
standard vectors corresponds to the variable `X (i, j)`. Multiplication identifies the `d`-th
symmetric power with the degree-`d` forms carrying the two-sided transpose action. This is the
coordinate identification used before applying Schur–Weyl duality to decompose the forms.

Over any commutative ring, a pair of diagonal matrices scales each standard basis tensor
`eᵢ ⊗ eⱼ` by `xᵢ yⱼ`. The trace on the symmetric power is the complete homogeneous symmetric
polynomial in these products (`TauCeti.char_rectangularHomogeneousMatrixRep_diagGL`).
-/

public section

open Matrix MvPolynomial Module
open scoped TensorProduct Kronecker

namespace TauCeti

section CommSemiring

variable (R : Type*) [CommSemiring R] (m n d : ℕ)

/-- The symmetric power of the external tensor product of the two standard representations is
the representation on forms in the matrix entries, via the tensor product of their bases. -/
noncomputable def symmetricPowerExternalTensorStdEquivMatrixForms :
    (((stdRep R m).externalTensor (stdRep R n)).symmetricPower d).Equiv
      (rectangularHomogeneousMatrixRep (m := Fin m) (n := Fin n) (R := R) d) := by
  let b := (Pi.basisFun R (Fin m)).tensorProduct (Pi.basisFun R (Fin n))
  refine .mk ((SymmetricPower.equivHomogeneous d).trans
    (SymmetricAlgebra.homogeneousSubmoduleEquivMvPolynomial R _ b d)) fun g ↦ ?_
  -- The product-basis calculation of `TensorProduct.toMatrix_map`, here over a semiring.
  have hmat : LinearMap.toMatrix b b ((stdRep R m).externalTensor (stdRep R n) g) =
      (g.1 : Matrix (Fin m) (Fin m) R) ⊗ₖ (g.2 : Matrix (Fin n) (Fin n) R) := by
    ext ⟨i, j⟩ ⟨a, c⟩
    simp [b, LinearMap.toMatrix_apply, Basis.tensorProduct_apply, mul_comm]
  refine SymmetricPower.ext fun v ↦ Subtype.ext ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    Representation.symmetricPower_apply_tprod, LinearEquiv.trans_apply,
    SymmetricAlgebra.coe_homogeneousSubmoduleEquivMvPolynomial_apply,
    SymmetricPower.coe_equivHomogeneous_apply, SymmetricPower.toSymmetricAlgebra_tprod,
    map_prod, _root_.SymmetricAlgebra.equivMvPolynomial_ι, Basis.constr_apply_fintype,
    smul_eq_C_mul, coe_rectangularHomogeneousMatrixRep_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [polynomialAction_sum_C_mul_X, ← hmat]
  simp only [Basis.equivFun_apply, LinearMap.toMatrix_mulVec_repr]

/-- The comparison sends the symmetric tensor of the pairs `vᵢ ⊗ wᵢ` to the form
`Z ↦ ∏ᵢ vᵢᵀ Z wᵢ`, the product of the bilinear forms `∑_{a, b} vᵢ(a) wᵢ(b) X (a, b)`. -/
-- For standard basis pairs, prefer the product of variables below to the coordinate sums.
@[simp low]
theorem coe_symmetricPowerExternalTensorStdEquivMatrixForms_tprod_tmul
    (v : Fin d → Fin m → R) (w : Fin d → Fin n → R) :
    (symmetricPowerExternalTensorStdEquivMatrixForms R m n d (⨂ₛ[R] i, v i ⊗ₜ[R] w i) :
        MvPolynomial (Fin m × Fin n) R) =
      ∏ i, ∑ a, ∑ b, C (v i a * w i b) * X (a, b) := by
  simp only [symmetricPowerExternalTensorStdEquivMatrixForms, Representation.Equiv.mk_apply,
    LinearEquiv.trans_apply, SymmetricAlgebra.coe_homogeneousSubmoduleEquivMvPolynomial_apply,
    SymmetricPower.coe_equivHomogeneous_apply, SymmetricPower.toSymmetricAlgebra_tprod, map_prod,
    _root_.SymmetricAlgebra.equivMvPolynomial_ι, Basis.constr_apply_fintype, smul_eq_C_mul,
    Basis.equivFun_apply, Basis.tensorProduct_repr_tmul_apply, Pi.basisFun_repr,
    Fintype.sum_prod_type, smul_eq_mul, mul_comm (w _ _)]

/-- The comparison sends a pure symmetric tensor of standard basis pairs to the product of the
corresponding matrix-entry variables. -/
@[simp]
theorem coe_symmetricPowerExternalTensorStdEquivMatrixForms_tprod
    (a : Fin d → Fin m) (b : Fin d → Fin n) :
    (symmetricPowerExternalTensorStdEquivMatrixForms R m n d
        (⨂ₛ[R] i, Pi.single (a i) 1 ⊗ₜ[R] Pi.single (b i) 1) :
          MvPolynomial (Fin m × Fin n) R) = ∏ i, X (a i, b i) := by
  rw [coe_symmetricPowerExternalTensorStdEquivMatrixForms_tprod_tmul R m n d
    (fun i ↦ Pi.single (a i) 1) (fun i ↦ Pi.single (b i) 1)]
  simp only [map_mul, mul_assoc, ← Finset.mul_sum]
  simp [Pi.single_apply, apply_ite C, ite_mul]

end CommSemiring

/-- The character of degree-`d` rectangular forms on a pair of diagonal matrices is the
complete homogeneous symmetric polynomial in the pairwise products of their diagonal entries. -/
@[simp]
theorem char_rectangularHomogeneousMatrixRep_diagGL {k : Type*} [CommRing k] {m n : ℕ}
    (d : ℕ) (x : Fin m → kˣ) (y : Fin n → kˣ) :
    (rectangularHomogeneousMatrixRep d).character (GeneralLinearGroup.diagonal x,
        GeneralLinearGroup.diagonal y) =
      eval (fun p : Fin m × Fin n ↦ (x p.1 : k) * (y p.2 : k)) (hsymm _ k d) := by
  let b := (Pi.basisFun k (Fin m)).tensorProduct (Pi.basisFun k (Fin n))
  -- Supply the additive group inducing the additive monoid used by the tensor action.
  let _ : AddCommGroup ((Fin m → k) ⊗[k] (Fin n → k)) := TensorProduct.addCommGroup
  have hchar := Representation.char_iso
    (V := Sym[k]^d ((Fin m → k) ⊗[k] (Fin n → k)))
    (symmetricPowerExternalTensorStdEquivMatrixForms k m n d)
  rw [← hchar, Representation.character, Representation.symmetricPower_apply, eval_hsymm]
  refine b.trace_map_symmetricPower_of_apply _ _ d fun ⟨i, j⟩ ↦ ?_
  simp only [b, Basis.tensorProduct_apply, Representation.externalTensor_apply_tmul,
    stdRep_diagGL_apply_basisFun, TensorProduct.smul_tmul', TensorProduct.tmul_smul, mul_smul,
    smul_comm (x i : k) (y j : k)]

end TauCeti
