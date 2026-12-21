/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The trace of arithmetic Frobenius at a protected place

For a unipotent inertia generator `1 + N` with `N ^ 2 = 0`, arithmetic Frobenius `Φ` satisfies
`Φ * N = q • (N * Φ)`, where `q` is the residue field size. When the upper right entry of `N`
is a unit, the basis `(N e₂, e₂)` puts `Φ` in upper triangular form with diagonal `(qδ, δ)`.
This gives a trace identity over the coefficient ring without dividing by `q` or `1 + q`.

This generalizes the matrix argument in CaptainSude, *Every elliptic curve over a CM number
field is modular* (v1.0.0, 2026), Lemma 3.1 and its proof, to arbitrary commutative rings.
-/

public section

namespace Matrix

/-- In the basis `(N e₂, e₂)`, the square-zero operator becomes the upper matrix unit
and its intertwiner is upper triangular with diagonal entries `q * δ` and `δ`. -/
theorem exists_conj_eq_of_mul_eq_smul_mul_fin_two {R : Type*} [CommRing R]
    {Φ N : Matrix (Fin 2) (Fin 2) R} {q : R} (hN : N ^ 2 = 0) (hu : IsUnit (N 0 1))
    (hΦ : Φ * N = q • (N * Φ)) :
    let P := !![N 0 1, 0; N 1 1, 1]
    IsUnit P ∧ N * P = P * !![0, 1; 0, 0] ∧
      ∃ δ z : R, P⁻¹ * Φ * P = !![q * δ, z; 0, δ] := by
  let P := !![N 0 1, 0; N 1 1, 1]
  let E : Matrix (Fin 2) (Fin 2) R := !![0, 1; 0, 0]
  have hd : IsUnit P.det := by simpa [P, det_fin_two_of] using hu
  have hP : IsUnit P := P.isUnit_iff_isUnit_det.mpr hd
  -- The columns of N * P are zero and N e₂.
  have hNP : N * P = P * E := by
    ext i j
    have hi := congrArg (fun A : Matrix (Fin 2) (Fin 2) R ↦ A i 1) hN
    simp only [pow_two, Matrix.mul_apply, Fin.sum_univ_two] at hi ⊢
    fin_cases j
    · fin_cases i <;> simpa [P, E] using hi
    · fin_cases i <;> simp [P, E]
  let F := P⁻¹ * Φ * P
  have hPF : P * F = Φ * P := by
    unfold F
    rw [← Matrix.mul_assoc, mul_nonsing_inv_cancel_left P Φ hd]
  have hFE : F * E = q • (E * F) := by
    apply hP.mul_right_inj.mp
    calc
      P * (F * E) = Φ * N * P := by
        rw [← Matrix.mul_assoc, hPF, Matrix.mul_assoc, ← hNP, Matrix.mul_assoc]
      _ = q • (N * Φ) * P := by rw [hΦ]
      _ = P * (q • (E * F)) := by
        rw [mul_smul_comm, ← Matrix.mul_assoc P, ← hNP, Matrix.mul_assoc N, hPF,
          smul_mul_assoc, Matrix.mul_assoc]
  have hentry (i j : Fin 2) := congrArg (fun A : Matrix (Fin 2) (Fin 2) R ↦ A i j) hFE
  simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul] at hentry
  have h10 : F 1 0 = 0 := by
    simpa [E] using
      hentry 1 1
  have h00 : F 0 0 = q * F 1 1 := by
    simpa [E] using
      hentry 0 1
  refine ⟨hP, hNP, F 1 1, F 0 1, ?_⟩
  change F = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h10, h00]

/-- The rank-two Frobenius trace identity for a square-zero operator with unit upper right
entry. The scalar `q` and the intertwining matrix `Φ` need not be invertible. -/
theorem mul_trace_sq_eq_of_mul_eq_smul_mul_fin_two {R : Type*} [CommRing R]
    {Φ N : Matrix (Fin 2) (Fin 2) R} {q : R} (hN : N ^ 2 = 0) (hu : IsUnit (N 0 1))
    (hΦ : Φ * N = q • (N * Φ)) :
    q * Φ.trace ^ 2 = (1 + q) ^ 2 * Φ.det := by
  obtain ⟨hP, _, δ, z, hF⟩ := exists_conj_eq_of_mul_eq_smul_mul_fin_two hN hu hΦ
  rw [← trace_conj' hP Φ, ← det_conj' hP Φ, hF, trace_fin_two, det_fin_two_of]
  simp
  ring

end Matrix
