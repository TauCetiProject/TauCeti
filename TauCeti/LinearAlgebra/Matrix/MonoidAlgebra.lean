/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Constant matrices and universal diagonal matrices

Comparing monomial coefficients detects the off-diagonal entries of a matrix commuting with
a diagonalizable group, without requiring an infinite field or reduced coefficients.
The diagonal entries are universal characters in a monoid algebra, rather than scalar
values of those characters at a single point. In the same way, a constant matrix with nonzero
determinant which carries one such diagonal matrix to another one permutes the characters.

The coefficient argument follows
`TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Centralizer`.
-/

public section

open TensorProduct

namespace Matrix

/-- A constant matrix commuting with the universal diagonal matrix of monomial characters has
zero entries between distinct characters. The coefficient algebra may have nilpotents. -/
theorem apply_eq_zero_of_commute_diagonal_monomial
    {R A X ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Monoid X]
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι A) (χ : ι → X)
    (h : Commute
      (M.map (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] MonoidAlgebra R X))
      (diagonal fun i ↦ (1 : A) ⊗ₜ[R] MonoidAlgebra.single (χ i) (1 : R)))
    {i j : ι} (hij : χ j ≠ χ i) : M i j = 0 := by
  have he := congrArg (fun N : Matrix ι ι (A ⊗[R] MonoidAlgebra R X) ↦ N i j) h.eq
  simp only [mul_diagonal, diagonal_mul, map_apply,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul] at he
  have hc := congrArg
    (LinearMap.tensorComponent (R := R) (M := A) (TauCeti.Comodule.monoidCoeff R X (χ i))) he
  simpa [MonoidAlgebra.coeff_single, hij] using hc.symm

/-- If a constant matrix `M` with nonzero determinant intertwines two diagonal matrices whose
entries are monomial characters, then the two families of characters agree up to a permutation,
which can be chosen to pick out nonzero entries of `M`. -/
theorem exists_perm_of_map_mul_diagonal_monomial_eq {A X ι : Type*} [CommRing A] [Monoid X]
    [Fintype ι] [DecidableEq ι] {M : Matrix ι ι A} (hM : M.det ≠ 0) {χ ψ : ι → X}
    (h : M.map (algebraMap A (MonoidAlgebra A X)) *
        diagonal (fun i ↦ MonoidAlgebra.single (χ i) 1) =
      diagonal (fun i ↦ MonoidAlgebra.single (ψ i) 1) *
        M.map (algebraMap A (MonoidAlgebra A X))) :
    ∃ σ : Equiv.Perm ι, (∀ i, ψ (σ i) = χ i) ∧ ∀ i, M (σ i) i ≠ 0 := by
  -- Some permutation picks a nonzero entry of `M` in every column, and a nonzero entry at `(i, j)`
  -- forces `ψ i = χ j`: compare the entries of the two products.
  obtain ⟨σ, hσ⟩ := exists_perm_forall_ne_zero_of_det_ne_zero hM
  refine ⟨σ, fun j ↦ ?_, hσ⟩
  have he := congrArg (fun N : Matrix ι ι (MonoidAlgebra A X) ↦ N (σ j) j) h
  simp only [mul_diagonal, diagonal_mul, map_apply, MonoidAlgebra.coe_algebraMap,
    Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply,
    MonoidAlgebra.single_mul_single, one_mul, mul_one] at he
  exact (MonoidAlgebra.single_left_injective (hσ j) he).symm

end Matrix
