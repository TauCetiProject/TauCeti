/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Pauli
public import Mathlib.Analysis.Real.Sqrt

/-!
# Exchanging the Pauli axes

Exchanging the two real Pauli matrices forces a sign change on the imaginary one.
The normalized Hadamard matrix realizes this signed permutation. This fixes the
orientation convention when comparing ordered generators of the real Clifford plane.
-/

public section

open Matrix Complex

namespace TauCeti

/-- An intertwiner of two pairs of Pauli matrices also intertwines their cross products.
No invertibility or unitarity is required. -/
theorem mul_pauli_cross_eq_of_intertwine {A : Matrix (Fin 2) (Fin 2) ℂ}
    {x y u v : Fin 3 → ℝ} (hx : A * pauli x = pauli u * A)
    (hy : A * pauli y = pauli v * A) :
    A * pauli (x ⨯₃ y) = pauli (u ⨯₃ v) * A := by
  apply smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero)
  dsimp only
  rw [← mul_smul_comm, ← smul_mul_assoc, ← pauli_mul_sub_mul_pauli,
    ← pauli_mul_sub_mul_pauli, mul_sub, sub_mul]
  simp only [← mul_assoc, hx, hy]
  simp only [mul_assoc, hx, hy]

/-- Sandwiching by a Pauli matrix gives the half-turn around its axis, scaled by the
squared length of the axis vector. -/
theorem pauli_mul_pauli_mul_pauli_self (x y : Fin 3 → ℝ) :
    pauli x * pauli y * pauli x = pauli ((2 * (x ⬝ᵥ y)) • x - (x ⬝ᵥ x) • y) := by
  have h : pauli x * pauli y + pauli y * pauli x =
      (2 * (x ⬝ᵥ y)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [pauli_mul_pauli, pauli_mul_pauli, dotProduct_comm y x, ← cross_anticomm, map_neg,
      Complex.coe_smul]
    rw [add_add_add_comm, smul_neg, neg_add_cancel, add_zero, two_mul, add_smul]
  rw [eq_sub_iff_add_eq.mpr h, sub_mul, smul_mul_assoc, one_mul, mul_assoc,
    pauli_mul_self, mul_smul_comm, mul_one, Complex.coe_smul]
  simp only [map_sub, map_smul]

local notation "H" => (Real.sqrt 2)⁻¹ • pauli ![1, 0, 1]

/-- The normalized Hadamard matrix is its own inverse. -/
theorem pauliHadamard_mul_self : H * H = 1 := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_inv, Real.mul_self_sqrt (by norm_num),
    pauli_mul_self, Complex.coe_smul, smul_smul]
  norm_num [dotProduct, Fin.sum_univ_three]

/-- Hadamard conjugation exchanges the real Pauli axes and negates the imaginary axis. -/
theorem pauliHadamard_mul_pauli_mul_pauliHadamard (x : Fin 3 → ℝ) :
    H * pauli x * H = pauli ![x 2, -x 1, x 0] := by
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_inv,
    Real.mul_self_sqrt (by norm_num), pauli_mul_pauli_mul_pauli_self, ← map_smul]
  congr 1
  ext i
  fin_cases i <;> simp [vecHead, vecTail, dotProduct, Fin.sum_univ_three] <;> ring

/-- Among conjugations exchanging X and Z, the only possible image of Y is −Y,
and this image is attained. -/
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
    have h (x : Fin 3 → ℝ) : H * pauli x = pauli ![x 2, -x 1, x 0] * H := by
      rw [← pauliHadamard_mul_pauli_mul_pauliHadamard, mul_assoc (H * pauli x),
        pauliHadamard_mul_self, mul_one]
    refine ⟨⟨H, H, pauliHadamard_mul_self, pauliHadamard_mul_self⟩, ?_, ?_, ?_⟩
    · simpa using h ![1, 0, 0]
    · simpa using h ![0, 0, 1]
    · rw [← map_neg]
      have hn : -(![0, 1, 0] : Fin 3 → ℝ) = ![0, -1, 0] := by simp
      rw [hn]
      simpa using h ![0, 1, 0]

end TauCeti
