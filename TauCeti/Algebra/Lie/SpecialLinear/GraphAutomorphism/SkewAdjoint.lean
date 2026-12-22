/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.SpecialLinear.GraphAutomorphism
public import TauCeti.Algebra.Lie.Subalgebra.Fixed.Basic
public import TauCeti.LinearAlgebra.Matrix.SkewAdjoint
import TauCeti.Logic.Equiv.Fin.Basic

/-!
# The native type-A fixed Lie algebra as skew-adjoint matrices

When `r` is odd or `2` is a non-zero-divisor, the fixed Lie subalgebra of the native type-A graph
automorphism is Lie equivalent to the matrices skew-adjoint for the inverse signed reversal form.
Both maps retain the underlying matrix.
-/

public section

open Matrix LieAlgebra.SpecialLinear
open scoped nonZeroDivisors

namespace TauCeti

variable (r : ℕ) (A : Type*) [CommRing A]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A trace-zero matrix is fixed exactly when it is skew-adjoint for the inverse conjugator. -/
theorem mem_typeASpecialLinearGraphAutomorphism_fixedSubalgebra_iff
    (X : sl (Fin (r + 1)) A) :
    X ∈ (typeASpecialLinearGraphAutomorphism r A).toLieHom.fixedSubalgebra ↔
      (typeAGraphConjugator r A : Matrix (Fin (r + 1)) (Fin (r + 1)) A)⁻¹.IsSkewAdjoint X :=
  LieHom.mem_fixedSubalgebra.trans (typeASpecialLinearGraphAutomorphism_eq_self_iff r A X)

private theorem isUnit_typeAGraphConjugator_inv :
    IsUnit ((typeAGraphConjugator r A : Matrix (Fin (r + 1)) (Fin (r + 1)) A)⁻¹) := by
  rw [← GeneralLinearGroup.coe_inv]
  exact ((typeAGraphConjugator r A)⁻¹).isUnit

private theorem trace_eq_zero_of_isSkewAdjoint (h : Odd r ∨ (2 : A) ∈ A⁰)
    {Y : Matrix (Fin (r + 1)) (Fin (r + 1)) A}
    (hY : (typeAGraphConjugator r A : Matrix (Fin (r + 1)) (Fin (r + 1)) A)⁻¹.IsSkewAdjoint Y) :
    Y.trace = 0 := by
  rcases h with ⟨k, rfl⟩ | h2
  · have hfix := (typeAGraphLieEquiv_eq_self_iff (2 * k + 1) A Y).mpr hY
    have hdiag (i : Fin (2 * k + 1 + 1)) : Y i i = -Y i.rev i.rev := by
      have hi := congrFun (congrFun hfix i) i
      rw [typeAGraphLieEquiv_apply_apply] at hi
      simpa [mul_right_comm, ← pow_add, ← two_mul, pow_mul] using hi.symm
    let e := finSumFinRevEquiv (k + 1) (k + 1) (2 * k + 1 + 1) (by omega)
    rw [Matrix.trace, ← e.sum_comp, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ by
      dsimp only [Matrix.diag_apply, e]
      rw [← Sum.swap_inl (x := i), finSumFinRevEquiv_swap, hdiag, neg_add_cancel]
  · exact Matrix.IsSkewAdjoint.trace_eq_zero
      ((isUnit_iff_isUnit_det _).mp (isUnit_typeAGraphConjugator_inv r A)).mem_nonZeroDivisors
      h2 hY

/-- The native fixed special linear Lie algebra is the skew-adjoint matrix Lie algebra for
the inverse signed reversal form. Both directions retain the underlying matrix. -/
def typeASpecialLinearFixedSkewAdjointEquiv (h : Odd r ∨ (2 : A) ∈ A⁰) :
    (typeASpecialLinearGraphAutomorphism r A).toLieHom.fixedSubalgebra ≃ₗ⁅A⁆
      skewAdjointMatricesLieSubalgebra
        ((typeAGraphConjugator r A : Matrix (Fin (r + 1)) (Fin (r + 1)) A)⁻¹) where
  toFun X := ⟨X.val.val, by
    simpa only [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] using
      (mem_typeASpecialLinearGraphAutomorphism_fixedSubalgebra_iff r A X.val).mp X.property⟩
  invFun Y :=
    let hY :
        ((typeAGraphConjugator r A : Matrix (Fin (r + 1)) (Fin (r + 1)) A)⁻¹).IsSkewAdjoint
          Y.val := by
      simpa only [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] using
        Y.property
    ⟨⟨Y.val, trace_eq_zero_of_isSkewAdjoint r A h hY⟩,
      (mem_typeASpecialLinearGraphAutomorphism_fixedSubalgebra_iff r A _).mpr hY⟩
  -- The carriers inherit their operations from matrices, and both maps retain the matrix.
  left_inv X := Subtype.ext (Subtype.ext rfl)
  right_inv Y := Subtype.ext rfl
  map_add' X Y := Subtype.ext rfl
  map_smul' a X := Subtype.ext rfl
  map_lie' {X Y} := Subtype.ext rfl

/-- The forward equivalence retains the underlying matrix of a fixed trace-zero element. -/
@[simp]
theorem coe_typeASpecialLinearFixedSkewAdjointEquiv_apply (h : Odd r ∨ (2 : A) ∈ A⁰)
    (X : (typeASpecialLinearGraphAutomorphism r A).toLieHom.fixedSubalgebra) :
    (typeASpecialLinearFixedSkewAdjointEquiv r A h X :
      Matrix (Fin (r + 1)) (Fin (r + 1)) A) = X.val.val := by
  ext i j
  rfl

/-- The inverse equivalence retains the underlying skew-adjoint matrix. -/
@[simp]
theorem coe_typeASpecialLinearFixedSkewAdjointEquiv_symm_apply (h : Odd r ∨ (2 : A) ∈ A⁰)
    (Y : skewAdjointMatricesLieSubalgebra
      ((typeAGraphConjugator r A : Matrix (Fin (r + 1)) (Fin (r + 1)) A)⁻¹)) :
    ((typeASpecialLinearFixedSkewAdjointEquiv r A h).symm Y).val.val = Y.val := by
  ext i j
  rfl

end TauCeti
