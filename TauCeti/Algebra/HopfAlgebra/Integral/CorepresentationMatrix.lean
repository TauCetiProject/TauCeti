/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.Integral.WoronowiczCharacter
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix.Constructions
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Product
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Convolution
import TauCeti.Algebra.Coalgebra.Comodule.Unitary.Basic
import TauCeti.Algebra.HopfAlgebra.Integral.CompactType
import TauCeti.Algebra.HopfAlgebra.Integral.Kac
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Woronowicz matrices of finite corepresentations

Applying the character `f_z` entrywise to a finite coefficient matrix gives the matrix of
the corresponding convolution action. At `z = 1` this is the Woronowicz matrix `F`.
The convolution law gives its inverse, and the star and antipode laws show that evaluation at
a real parameter is Hermitian on unitary coefficient matrices. Factoring the evaluation at
`t` as the adjoint square of the invertible evaluation at `t / 2` gives positive definiteness
without an irreducibility hypothesis. These matrices implement the square of the antipode
and respect direct sums and tensor products.

## References

* S. Neshveyev and L. Tuset, *Compact Quantum Groups and Their Representation Categories*,
  Definition 1.7.1, Proposition 1.7.2 and Theorem 1.7.3.
-/

public noncomputable section

open Module Matrix WithConv
open scoped Kronecker

namespace TauCeti.AlgebraicHaar

open Comodule

universe u

variable {A : Type u} [Ring A] [StarRing A] [HopfAlgebra ℂ A] [StarModule ℂ A] [StarCoalgebra ℂ A]
  (h : AlgebraicHaar A)
variable {M N ι κ : Type*} [AddCommGroup M] [Module ℂ M] [Comodule ℂ A M]
  [AddCommGroup N] [Module ℂ N] [Comodule ℂ A N]

/-- The matrix obtained by evaluating the Woronowicz character `f_z` on the coefficients
of a comodule in the basis `b`. At `z = 1` this is the modular matrix `F` in that basis. -/
def woronowiczMatrix (z : ℂ) (b : Basis ι ℂ M) : Matrix ι ι ℂ :=
  (coefficientMatrix (C := A) b).map (h.woronowiczCharacter z)

/-- The entries of the Woronowicz matrix are the character values of the coefficients. -/
@[simp]
theorem woronowiczMatrix_apply (z : ℂ) (b : Basis ι ℂ M) (i j : ι) :
    h.woronowiczMatrix z b i j = h.woronowiczCharacter z (coefficientMatrix (C := A) b i j) :=
  (rfl)

/-- Evaluating the counit gives the identity matrix. -/
@[simp]
theorem woronowiczMatrix_zero [DecidableEq ι] (b : Basis ι ℂ M) :
    h.woronowiczMatrix 0 b = 1 := by
  ext i j
  simp [h.woronowiczCharacter_zero, counit_coefficientMatrix, Matrix.one_apply]

section Fintype

variable [Fintype ι]

/-- The convolution action of `f_z` on the comodule is represented by its Woronowicz matrix. -/
theorem toMatrix_convolutionAction_woronowiczCharacter [DecidableEq ι] (z : ℂ) (b : Basis ι ℂ M) :
    LinearMap.toMatrix b b (convolutionAction (toConv (h.woronowiczCharacter z).toLinearMap)) =
      h.woronowiczMatrix z b :=
  b.toMatrix_convolutionAction _

/-- Addition of character parameters becomes multiplication of the corresponding matrices. -/
theorem woronowiczMatrix_add (z w : ℂ) (b : Basis ι ℂ M) :
    h.woronowiczMatrix (z + w) b = h.woronowiczMatrix z b * h.woronowiczMatrix w b := by
  ext i j
  rw [woronowiczMatrix_apply, ← ofConv_toConv (h.woronowiczCharacter (z + w)),
    h.toConv_woronowiczCharacter_add, convMul_apply_coefficientMatrix b]
  simp [Matrix.mul_apply]

/-- Evaluating the character at the negative parameter gives the inverse matrix. -/
@[simp]
theorem inv_woronowiczMatrix [DecidableEq ι] (z : ℂ) (b : Basis ι ℂ M) :
    (h.woronowiczMatrix z b)⁻¹ = h.woronowiczMatrix (-z) b :=
  Matrix.inv_eq_right_inv <| by
    rw [← h.woronowiczMatrix_add, add_neg_cancel, h.woronowiczMatrix_zero]

/-- Every Woronowicz matrix is invertible, in any finite coefficient basis. -/
theorem isUnit_woronowiczMatrix [DecidableEq ι] (z : ℂ) (b : Basis ι ℂ M) :
    IsUnit (h.woronowiczMatrix z b) :=
  isUnit_of_mul_isUnit_left (y := h.woronowiczMatrix (-z) b) <| by
    rw [← h.woronowiczMatrix_add, add_neg_cancel, h.woronowiczMatrix_zero]
    exact isUnit_one

/-- In a unitary coefficient basis, the adjoint corresponds to conjugation of the parameter. -/
@[simp]
theorem conjTranspose_woronowiczMatrix [DecidableEq ι] (z : ℂ) (b : Basis ι ℂ M)
    (hb : coefficientMatrix (C := A) b ∈ unitary (Matrix ι ι A)) :
    (h.woronowiczMatrix z b)ᴴ = h.woronowiczMatrix (star z) b := by
  ext i j
  simpa only [Matrix.conjTranspose_apply, woronowiczMatrix_apply,
    antipode_coefficientMatrix_of_mem_unitary b hb, h.woronowiczCharacter_star,
    star_neg, star_star, neg_neg] using
    h.woronowiczCharacter_antipode (-star z) (coefficientMatrix (C := A) b i j)

open scoped ComplexOrder in
/-- In a unitary coefficient basis, the Woronowicz matrix at every real parameter is
positive definite. In particular this applies to `F` at parameter one. -/
theorem posDef_woronowiczMatrix [DecidableEq ι] (t : ℝ) (b : Basis ι ℂ M)
    (hb : coefficientMatrix (C := A) b ∈ unitary (Matrix ι ι A)) :
    (h.woronowiczMatrix (t : ℂ) b).PosDef := by
  let s : ℂ := (t / 2 : ℝ)
  have hs : star s = s := by simp [s]
  have ht : (t : ℂ) = s + s := by push_cast [s]; ring
  have hsquare : h.woronowiczMatrix (t : ℂ) b =
      (h.woronowiczMatrix s b)ᴴ * h.woronowiczMatrix s b := by
    rw [ht, h.woronowiczMatrix_add, h.conjTranspose_woronowiczMatrix s b hb, hs]
  rw [hsquare]
  exact Matrix.PosDef.conjTranspose_mul_self _
    (Matrix.mulVec_injective_iff_isUnit.mpr (h.isUnit_woronowiczMatrix s b))

/-- On a simple comodule, the modular matrix is the transpose of the normalized
unitarizing matrix from weighted Schur orthogonality. -/
theorem woronowiczMatrix_one [DecidableEq ι] [IsSimpleOrder (Subcomodule ℂ A M)]
    (b : Basis ι ℂ M) (hb : coefficientMatrix (C := A) b ∈ unitary (Matrix ι ι A)) :
    h.woronowiczMatrix 1 b = (unitarizingMatrix h.toLinearMap b)ᵀ :=
  h.map_woronowiczCharacter_one_coefficientMatrix b hb

/-- On every finite comodule, evaluation at one intertwines its coefficient matrix
with the coefficient matrix obtained by applying the square of the antipode. -/
theorem map_antipode_comp_antipode_eq_woronowiczMatrix (b : Basis ι ℂ M) :
    (coefficientMatrix (C := A) b).map (HopfAlgebra.antipode ℂ ∘ₗ HopfAlgebra.antipode ℂ) =
      (h.woronowiczMatrix 1 b).map (algebraMap ℂ A) * coefficientMatrix (C := A) b *
        (h.woronowiczMatrix (-1) b).map (algebraMap ℂ A) := by
  have hmatrix := map_convMul_id_convMul_coefficientMatrix b (h.woronowiczCharacter 1).toLinearMap
    (h.woronowiczCharacter (-1)).toLinearMap
  rw [← h.toConv_antipode_comp_antipode, ofConv_toConv] at hmatrix
  exact hmatrix

end Fintype

/-- A direct sum has block diagonal Woronowicz matrix in the sum basis. -/
@[simp]
theorem woronowiczMatrix_prod (z : ℂ) (b : Basis ι ℂ M) (c : Basis κ ℂ N) :
    letI : Comodule ℂ A (M × N) := Comodule.Prod
    h.woronowiczMatrix z (b.prod c) =
      Matrix.fromBlocks (h.woronowiczMatrix z b) 0 0 (h.woronowiczMatrix z c) := by
  let _ : Comodule ℂ A (M × N) := Comodule.Prod
  rw [woronowiczMatrix, coefficientMatrix_prod]
  ext (i | i) (j | j) <;> simp

/-- A tensor product has the Kronecker product of the two Woronowicz matrices
in the tensor product basis. -/
@[simp]
theorem woronowiczMatrix_tensorProduct (z : ℂ) (b : Basis ι ℂ M) (c : Basis κ ℂ N) :
    letI := Comodule.tensor ℂ A M N
    h.woronowiczMatrix z (b.tensorProduct c) =
      h.woronowiczMatrix z b ⊗ₖ h.woronowiczMatrix z c := by
  let _ := Comodule.tensor ℂ A M N
  ext ⟨i, k⟩ ⟨j, l⟩
  simp

/-- For an involutive antipode every Woronowicz character is the counit, since both
the modular automorphism and the square of the antipode are the identity. -/
theorem woronowiczCharacter_eq_counit_of_involutive
    (hS : Function.Involutive (HopfAlgebra.antipode ℂ : A → A)) (z : ℂ) :
    h.woronowiczCharacter z = Bialgebra.counitAlgHom ℂ A := by
  have hmod := h.modularAut_eq_refl_iff.mpr ((haar_trace_iff_antipode_involutive h).mpr hS)
  ext a
  have hfixed : h.modularAut (HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ a)) =
      ((1 : ℝ) : ℂ) ^ 2 • a := by simp [hS a, hmod]
  simpa using h.woronowiczCharacter_apply_of_modularAut_antipode_antipode_eq z one_pos hfixed

/-- The Kac condition is equivalent to every finite unitary coefficient matrix having
identity modular matrix. When the antipode is involutive, the matrix is the identity in any
finite coefficient basis. -/
theorem forall_woronowiczMatrix_one_eq_one_iff :
    (∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [Comodule ℂ A V] (n : ℕ)
      (b : Basis (Fin n) ℂ V),
      coefficientMatrix (C := A) b ∈ unitary (Matrix (Fin n) (Fin n) A) →
        h.woronowiczMatrix 1 b = 1) ↔
      Function.Involutive (HopfAlgebra.antipode ℂ : A → A) := by
  refine ⟨fun hF a ↦ ?_, fun hS V _ _ _ n b _ ↦ ?_⟩
  · refine LinearMap.congr_fun (h.linearMap_ext
      (f := HopfAlgebra.antipode ℂ ∘ₗ HopfAlgebra.antipode ℂ) (g := LinearMap.id)
      fun V _ _ _ _ b hb i j ↦ ?_) a
    have hOne := hF V _ b hb
    have hinv : h.woronowiczMatrix (-1) b = 1 := by
      rw [← h.inv_woronowiczMatrix, hOne]
      simp
    have hmatrix := h.map_antipode_comp_antipode_eq_woronowiczMatrix b
    rw [hOne, hinv] at hmatrix
    simpa using congrFun (congrFun hmatrix i) j
  · have hchars : h.woronowiczCharacter 1 = h.woronowiczCharacter 0 :=
      (h.woronowiczCharacter_eq_counit_of_involutive hS 1).trans h.woronowiczCharacter_zero.symm
    simpa only [woronowiczMatrix, hchars] using h.woronowiczMatrix_zero b

end TauCeti.AlgebraicHaar
