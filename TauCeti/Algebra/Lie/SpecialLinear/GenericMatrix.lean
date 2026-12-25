/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Lie.Module
import TauCeti.RingTheory.Derivation.Determinant

/-!
# The generic trace-zero matrix

The symmetric algebra `S(sl_n)` is the algebra of polynomial functions on the dual of `sl_n`. When
`n` is invertible in the commutative ring `R`, identify `sl_n` with its dual by the trace form. The
coordinate functions then form a trace-zero matrix `TauCeti.genericSlMatrix` with entries in
`S(sl_n)`. An element `x` of `sl_n` acts on it by a commutator, so the coefficients of its
characteristic polynomial are invariant under the adjoint action.

## Main definitions

* `TauCeti.genericSlMatrix`: the generic trace-zero matrix, with entries in `S(sl_n)`.

## Main results

* `TauCeti.map_lieModuleDerivation_genericSlMatrix`: the adjoint action on the generic matrix.
* `TauCeti.lieModuleDerivation_charpoly_coeff_genericSlMatrix`: the coefficients of the
  characteristic polynomial are invariant.
-/

public section

noncomputable section

open LieAlgebra.SpecialLinear Matrix

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R n : Type*) [CommRing R] [Fintype n] [DecidableEq n] [Invertible (Fintype.card n : R)]

/-- The **generic trace-zero matrix**, with entries in the symmetric algebra of `sl n R`: the matrix
of coordinate functions on the dual of `sl n R`, identified with `sl n R` by the trace form. The
entry `(i, j)` is the element of `sl n R` representing `z ↦ zᵢⱼ`, which is the trace-zero part of
the matrix unit `Eⱼᵢ`. -/
def genericSlMatrix : Matrix n n (SymmetricAlgebra R (sl n R)) :=
  of fun i j ↦ SymmetricAlgebra.ι R (sl n R) (slProjection R n (single j i 1))

variable {R n}

theorem genericSlMatrix_apply (i j : n) :
    genericSlMatrix R n i j = SymmetricAlgebra.ι R (sl n R) (slProjection R n (single j i 1)) :=
  (rfl)

/-- The generic trace-zero matrix has trace zero. -/
@[simp]
theorem trace_genericSlMatrix : (genericSlMatrix R n).trace = 0 := by
  simp only [trace, diag_apply, genericSlMatrix_apply, ← map_sum, sum_single_one,
    slProjection_one, map_zero]

/-- An element `x` of `sl n R` acts on the generic trace-zero matrix `A` by `A ↦ A * x - x * A`. -/
theorem map_lieModuleDerivation_genericSlMatrix (x : sl n R) :
    (genericSlMatrix R n).map (SymmetricAlgebra.lieModuleDerivation R (sl n R) (sl n R) x) =
      genericSlMatrix R n * (x : Matrix n n R).map (algebraMap R _) -
        (x : Matrix n n R).map (algebraMap R _) * genericSlMatrix R n := by
  have h₁ (i j : n) : (x : Matrix n n R) * single j i 1 = ∑ k, x.val k j • single k i 1 := by
    ext a b
    simp [Matrix.sum_apply, Matrix.mul_apply, single_apply, ite_and]
  have h₂ (i j : n) : single j i 1 * (x : Matrix n n R) = ∑ k, x.val i k • single j k 1 := by
    ext a b
    simp [Matrix.sum_apply, Matrix.mul_apply, single_apply, ite_and]
  -- the projection onto `sl n R` commutes with the bracket by `x`
  have hx (A : Matrix n n R) :
      ⁅x, slProjection R n A⁆ = slProjection R n ⁅(x : Matrix n n R), A⁆ := by
    rw [LieHom.map_lie, slProjection_coe]
  ext i j
  rw [map_apply, genericSlMatrix_apply, SymmetricAlgebra.lieModuleDerivation_ι,
    hx, Ring.lie_def, h₁, h₂]
  simp only [map_sub, map_sum, map_smul, Matrix.sub_apply, Matrix.mul_apply, map_apply,
    genericSlMatrix_apply]
  simp only [Algebra.smul_def, mul_comm]

/-- **The coefficients of the characteristic polynomial are invariant** under the adjoint action. -/
theorem lieModuleDerivation_charpoly_coeff_genericSlMatrix (x : sl n R) (i : ℕ) :
    SymmetricAlgebra.lieModuleDerivation R (sl n R) (sl n R) x
      ((genericSlMatrix R n).charpoly.coeff i) = 0 := by
  refine Derivation.map_charpoly_coeff_eq_zero_of_map_eq_mul_sub_mul _ (M := genericSlMatrix R n)
    (B := -(x : Matrix n n R).map (algebraMap R _)) ?_ i
  rw [map_lieModuleDerivation_genericSlMatrix]
  simp [sub_eq_add_neg, add_comm]

end TauCeti
