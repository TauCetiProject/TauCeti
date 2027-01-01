/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Killing.SymmetricAlgebra
public import TauCeti.Algebra.Lie.SpecialLinear.GenericMatrix
import TauCeti.Algebra.Lie.Sl2.Killing

/-!
# The `sl₂` Casimir element as a determinant

Identify `sl₂` with its dual by the trace form. The determinant of trace-zero matrices of size two
is then an element of `S(sl₂)`, the determinant of `TauCeti.genericSlMatrix`. We compute it in terms
of the quadratic Casimir element `TauCeti.symmetricCasimir` of the Killing form.

## Main results

* `TauCeti.charpoly_coeff_zero_genericSlMatrix_two`: the determinant of the generic trace-zero
  matrix of size two, as the constant coefficient of its characteristic polynomial, is `-2` times
  the quadratic Casimir element.
-/

public section

open LieAlgebra.SpecialLinear

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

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
