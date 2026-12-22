/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Pauli
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Star.CHSH

/-!
# Exchanging the Pauli axes

Exchanging the two real Pauli matrices forces a sign change on the imaginary one.
The normalized Hadamard matrix `TauCeti.pauliHadamard` realizes this signed permutation.
This fixes the orientation convention when comparing ordered generators of the real
Clifford plane.
-/

public section

open Matrix Complex

namespace TauCeti

/-- The normalized Hadamard matrix `(X + Z) / √2`, where `X` and `Z` are the two real Pauli
matrices. -/
noncomputable def pauliHadamard : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.sqrt 2)⁻¹ • pauli ![1, 0, 1]

/-- The normalized Hadamard matrix as a scaled value of the Pauli map. -/
theorem pauliHadamard_def : pauliHadamard = (Real.sqrt 2)⁻¹ • pauli ![1, 0, 1] :=
  (rfl)

/-- The normalized Hadamard matrix is its own inverse. -/
@[simp]
theorem pauliHadamard_mul_self : pauliHadamard * pauliHadamard = 1 := by
  rw [pauliHadamard_def, smul_mul_smul_comm, TsirelsonInequality.sqrt_two_inv_mul_self,
    pauli_mul_self, Complex.coe_smul, smul_smul]
  norm_num [vec3_dotProduct]

/-- Hadamard conjugation exchanges the real Pauli axes and negates the imaginary axis. -/
@[simp]
theorem pauliHadamard_mul_pauli_mul_pauliHadamard (x : Fin 3 → ℝ) :
    pauliHadamard * pauli x * pauliHadamard = pauli ![x 2, -x 1, x 0] := by
  rw [pauliHadamard_def, smul_mul_assoc, smul_mul_smul_comm,
    TsirelsonInequality.sqrt_two_inv_mul_self, pauli_mul_pauli_mul_pauli_self, ← map_smul]
  congr 1
  ext i
  fin_cases i <;> simp [vecHead, vecTail] <;> ring

/-- Among conjugations exchanging X and Z, the only possible image of Y is −Y,
and this image is attained. -/
@[simp]
theorem exists_pauli_swap_intertwiner_iff {B : Matrix (Fin 2) (Fin 2) ℂ} :
    (∃ A : (Matrix (Fin 2) (Fin 2) ℂ)ˣ,
      A.val * pauli ![1, 0, 0] = pauli ![0, 0, 1] * A.val ∧
      A.val * pauli ![0, 0, 1] = pauli ![1, 0, 0] * A.val ∧
      A.val * pauli ![0, 1, 0] = B * A.val) ↔ B = -pauli ![0, 1, 0] := by
  constructor
  · rintro ⟨A, hx, hz, hy⟩
    have h := mul_pauli_cross_eq_of_intertwine hz hx
    have hzx : (![0, 0, 1] : Fin 3 → ℝ) ⨯₃ ![1, 0, 0] = ![0, 1, 0] := by
      simp [cross_apply]
    rw [hzx, ← cross_anticomm, hzx, map_neg, hy] at h
    exact A.mul_left_inj.mp h
  · rintro rfl
    have h (x : Fin 3 → ℝ) :
        pauliHadamard * pauli x = pauli ![x 2, -x 1, x 0] * pauliHadamard := by
      rw [← pauliHadamard_mul_pauli_mul_pauliHadamard, mul_assoc (pauliHadamard * pauli x),
        pauliHadamard_mul_self, mul_one]
    refine ⟨⟨pauliHadamard, pauliHadamard, pauliHadamard_mul_self, pauliHadamard_mul_self⟩,
      ?_, ?_, ?_⟩
    · simpa using h ![1, 0, 0]
    · simpa using h ![0, 0, 1]
    · rw [← map_neg]
      have hn : -(![0, 1, 0] : Fin 3 → ℝ) = ![0, -1, 0] := by simp
      rw [hn]
      simpa using h ![0, 1, 0]

end TauCeti
