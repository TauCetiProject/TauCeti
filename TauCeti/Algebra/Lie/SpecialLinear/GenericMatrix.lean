/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.Basic
public import TauCeti.Algebra.Lie.Killing.SymmetricAlgebra
public import TauCeti.Algebra.Lie.SpecialLinear.TraceForm
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Lie.Module
import TauCeti.Algebra.Lie.Sl2.Killing
import TauCeti.Algebra.Lie.TracePowerPolynomial

/-!
# The generic trace-zero matrix

The symmetric algebra `S(sl_n)` is the algebra of polynomial functions on the dual of `sl_n`. When
`n` is invertible in the commutative ring `R`, identify `sl_n` with its dual by the trace form. The
coordinate functions then form a trace-zero matrix `TauCeti.genericSlMatrix` with entries in
`S(sl_n)`. It is the image under this identification of the generic action matrix
`TauCeti.genericActionMatrix` of the standard module, so the coefficients of its characteristic
polynomial are invariant under the adjoint action.

## Main definitions

* `TauCeti.genericSlMatrix`: the generic trace-zero matrix, with entries in `S(sl_n)`.

## Main results

* `TauCeti.genericSlMatrix_apply`: the entries are the trace-zero parts of the matrix units.
* `TauCeti.map_genericSlMatrix_lift_tracePairing`: evaluated at a trace-zero matrix `Y`, the generic
  trace-zero matrix is `Y`.
* `TauCeti.charpoly_coeff_genericSlMatrix_mem_lieInvariants`: the coefficients of the
  characteristic polynomial are invariant.
* `TauCeti.charpoly_coeff_zero_genericSlMatrix_two`: for `sl₂`, the determinant is `-2` times the
  quadratic Casimir element of the Killing form.
-/

public section

noncomputable section

open LieAlgebra.SpecialLinear Matrix

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R n : Type*) [CommRing R] [Fintype n] [DecidableEq n] [Invertible (Fintype.card n : R)]

/-- The **generic trace-zero matrix**, with entries in the symmetric algebra of `sl n R`: the matrix
of coordinate functions on the dual of `sl n R`, identified with `sl n R` by the trace form. It is
the image of the generic action matrix of the standard module `n → R` under the trace duality. The
entry `(i, j)` is the element of `sl n R` representing `z ↦ zᵢⱼ`, which is the trace-zero part of
the matrix unit `Eⱼᵢ` (`TauCeti.genericSlMatrix_apply`). -/
def genericSlMatrix : Matrix n n (SymmetricAlgebra R (sl n R)) :=
  (genericActionMatrix R (sl n R) (Pi.basisFun R n)).map
    (SymmetricAlgebra.map R ((traceDuality R n).symm : Module.Dual R (sl n R) →ₗ[R] sl n R))

variable {R n}

theorem genericSlMatrix_apply (i j : n) :
    genericSlMatrix R n i j = SymmetricAlgebra.ι R (sl n R) (slProjection R n (single j i 1)) := by
  rw [genericSlMatrix, map_apply, genericActionMatrix_apply, SymmetricAlgebra.map_apply_ι]
  congr 1
  refine (LieModuleEquiv.symm_apply_eq _).2 (LinearMap.ext fun z ↦ ?_)
  simp [sub_mul, mem_sl_iff.1 z.property, trace_single_mul]

/-- The generic trace-zero matrix has trace zero. -/
@[simp]
theorem trace_genericSlMatrix : (genericSlMatrix R n).trace = 0 := by
  simp only [trace, diag_apply, genericSlMatrix_apply, ← map_sum, sum_single_one,
    slProjection_one, map_zero]

/-- **Evaluation of the generic trace-zero matrix.** The algebra map `S(sl_n) → B` attached to a
trace-zero matrix `Y` over `B`, viewed as the linear function `z ↦ tr (Y z)` on `sl_n`, sends the
generic trace-zero matrix to `Y`. -/
@[simp]
theorem map_genericSlMatrix_lift_tracePairing {B : Type*} [CommRing B] [Algebra R B]
    {Y : Matrix n n B} (hY : Y.trace = 0) :
    (genericSlMatrix R n).map (SymmetricAlgebra.lift (tracePairing R Y)) = Y := by
  ext i j : 1
  rw [map_apply, genericSlMatrix_apply, SymmetricAlgebra.lift_ι_apply, tracePairing_slProjection hY]
  simp [trace_mul_single]

/-- **The coefficients of the characteristic polynomial are invariant** under the adjoint action. -/
theorem charpoly_coeff_genericSlMatrix_mem_lieInvariants (i : ℕ) :
    (genericSlMatrix R n).charpoly.coeff i ∈
      SymmetricAlgebra.lieInvariants R (sl n R) (sl n R) := by
  have h := (traceDuality R n).symm.map_mem_lieInvariants_iff.2
    (charpoly_coeff_genericActionMatrix_mem_lieInvariants R (sl n R) (Pi.basisFun R n) i)
  rwa [genericSlMatrix, ← AlgHom.coe_toRingHom, Matrix.charpoly_map, Polynomial.coeff_map]

/-! ### The case of `sl₂` -/

/-- The determinant of the generic trace-zero matrix of size two is `-2` times the quadratic
Casimir element of the Killing form. -/
theorem charpoly_coeff_zero_genericSlMatrix_two (K : Type*) [Field K]
    [Invertible (Fintype.card (Fin 2) : K)] [LieAlgebra.IsKilling K (sl (Fin 2) K)] :
    (genericSlMatrix K (Fin 2)).charpoly.coeff 0 =
      (-2 : K) • symmetricCasimir K (sl (Fin 2) K) := by
  have h2 := (neZero_two_of_isKilling_slFinTwo K).ne
  have hhalf : (1 : K) - 2⁻¹ = 2⁻¹ := by field_simp; norm_num
  have h00 : slProjection K (Fin 2) (Matrix.single 0 0 1) = (2⁻¹ : K) • slFinTwoBasis K 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hhalf]
  have h11 : slProjection K (Fin 2) (Matrix.single 1 1 1) = -((2⁻¹ : K) • slFinTwoBasis K 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h01 : slProjection K (Fin 2) (Matrix.single 0 1 1) = slFinTwoBasis K 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h10 : slProjection K (Fin 2) (Matrix.single 1 0 1) = slFinTwoBasis K 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hdet := Matrix.det_eq_sign_charpoly_coeff (genericSlMatrix K (Fin 2))
  simp only [Fintype.card_fin, even_two, Even.neg_pow, one_pow, one_mul] at hdet
  rw [← hdet, Matrix.det_fin_two, symmetricCasimir_eq_sum (slFinTwoBasis K),
    killingDualBasis_slFinTwoBasis, Fin.sum_univ_three]
  simp only [genericSlMatrix_apply, h00, h11, h01, h10]
  have hcomm := mul_comm (SymmetricAlgebra.ι K _ (slFinTwoBasis K 1))
    (SymmetricAlgebra.ι K _ (slFinTwoBasis K 0))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_smul, map_neg, mul_neg,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hcomm]
  have h8 := pow_ne_zero 3 h2
  match_scalars <;> grind

end TauCeti
