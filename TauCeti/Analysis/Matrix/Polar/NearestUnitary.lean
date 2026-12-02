/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.Polar
import Mathlib.Tactic.NoncommRing

/-!
# The unitary polar factor is the nearest unitary matrix

For the Frobenius norm, a unitary matrix `U` with `Uᴴ M` positive semidefinite is a unitary matrix
nearest to `M`, and if `Uᴴ M` is positive definite it is the only one. The reason is the identity
(`Matrix.frobenius_norm_sub_sq_eq_add`)

  `‖M - V‖² = ‖M - U‖² + ‖√(Uᴴ M) (Uᴴ V - 1)‖²`

for every unitary `V`. For an invertible matrix `A = P U` with `P = √(A Aᴴ)` (Tau Ceti's
`Units.polarUnitary`), `Uᴴ A = Uᴴ P U` is positive definite, so the unitary polar factor is the
unique unitary matrix nearest to `A`
(`Matrix.GeneralLinearGroup.eq_polarUnitary_of_frobenius_norm_sub_le`).

## Main results

* `Matrix.frobenius_norm_sub_sq_eq_add`: the identity above.
* `Matrix.frobenius_norm_sub_le_of_posSemidef`, `Matrix.eq_of_frobenius_norm_sub_le_of_posDef`:
  `U` is nearest to `M`, uniquely when `Uᴴ M` is positive definite.
* `Matrix.GeneralLinearGroup.frobenius_norm_sub_polarUnitary_le`,
  `Matrix.GeneralLinearGroup.eq_polarUnitary_of_frobenius_norm_sub_le`: the unitary polar factor of
  an invertible matrix is its unique nearest unitary matrix.

## References

* K. Fan and A. J. Hoffman, *Some metric inequalities in the space of matrices*, Proc. Amer.
  Math. Soc. 6 (1955), 111–116.
* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008, §8.1, Theorem 8.4.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius MatrixOrder ComplexOrder

namespace Matrix

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **The distance to a unitary matrix.** If `U` and `V` are unitary and `Uᴴ M` is positive
semidefinite, then `‖M - V‖² = ‖M - U‖² + ‖√(Uᴴ M) (Uᴴ V - 1)‖²` for the Frobenius norm. -/
theorem frobenius_norm_sub_sq_eq_add {M U V : Matrix n n 𝕜} (hU : U ∈ unitaryGroup n 𝕜)
    (hV : V ∈ unitaryGroup n 𝕜) (hP : (Uᴴ * M).PosSemidef) :
    ‖M - V‖ ^ 2 = ‖M - U‖ ^ 2 + ‖CFC.sqrt (Uᴴ * M) * (Uᴴ * V - 1)‖ ^ 2 := by
  have hUU : U * Uᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU
  have hW : Uᴴ * V ∈ unitaryGroup n 𝕜 := by
    simpa only [star_eq_conjTranspose] using (unitaryGroup n 𝕜).mul_mem (Unitary.star_mem hU) hV
  set P := Uᴴ * M with hPdef
  set W := Uᴴ * V with hWdef
  set Q := CFC.sqrt P
  have hMV : M - V = U * (P - W) := by
    rw [hPdef, hWdef, mul_sub, ← mul_assoc, ← mul_assoc, hUU, one_mul, one_mul]
  have hMU : M - U = U * (P - 1) := by
    rw [hPdef, mul_sub, ← mul_assoc, hUU, one_mul, mul_one]
  have hPh : Pᴴ = P := hP.isHermitian.eq
  have hQh : Qᴴ = Q := (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg P)).isHermitian.eq
  have hQQ : Q * Q = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  have hWW : Wᴴ * W = 1 := by
    simpa only [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hW
  have hWW' : W * Wᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hW
  rw [hMV, hMU, UnitaryGroup.frobenius_norm_mul_left ⟨U, hU⟩,
    UnitaryGroup.frobenius_norm_mul_left ⟨U, hU⟩,
    ← re_trace_conjTranspose_mul_self, ← re_trace_conjTranspose_mul_self,
    ← re_trace_conjTranspose_mul_self, ← map_add, ← trace_add]
  congr 1
  have key : (P - W)ᴴ * (P - W) = (P - 1)ᴴ * (P - 1) + (Q * (W - 1))ᴴ * (Q * (W - 1)) +
      (P - Wᴴ * (Q * Q * W)) + (Wᴴ * W - 1) := by
    simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_one, hPh, hQh]
    rw [← hQQ]
    noncomm_ring
  have h₁ : (P - Wᴴ * (Q * Q * W)).trace = 0 := by
    rw [trace_sub, trace_mul_comm Wᴴ (Q * Q * W), mul_assoc (Q * Q), hWW', mul_one, hQQ,
      sub_self]
  have h₂ : (Wᴴ * W - 1).trace = 0 := by rw [hWW, sub_self, trace_zero]
  rw [key, trace_add, trace_add, h₁, h₂, add_zero, add_zero]

/-- If `U` is unitary and `Uᴴ M` is positive semidefinite, then `U` is a unitary matrix nearest
to `M` for the Frobenius norm. -/
theorem frobenius_norm_sub_le_of_posSemidef {M U V : Matrix n n 𝕜} (hU : U ∈ unitaryGroup n 𝕜)
    (hV : V ∈ unitaryGroup n 𝕜) (hP : (Uᴴ * M).PosSemidef) : ‖M - U‖ ≤ ‖M - V‖ := by
  have h := frobenius_norm_sub_sq_eq_add hU hV hP
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [h]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- If `U` is unitary and `Uᴴ M` is positive definite, then `U` is the only unitary matrix nearest
to `M` for the Frobenius norm. -/
theorem eq_of_frobenius_norm_sub_le_of_posDef {M U V : Matrix n n 𝕜} (hU : U ∈ unitaryGroup n 𝕜)
    (hV : V ∈ unitaryGroup n 𝕜) (hP : (Uᴴ * M).PosDef) (h : ‖M - V‖ ≤ ‖M - U‖) : V = U := by
  have hsq := frobenius_norm_sub_sq_eq_add hU hV hP.posSemidef
  have hle : ‖M - V‖ ^ 2 ≤ ‖M - U‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  have h0 : CFC.sqrt (Uᴴ * M) * (Uᴴ * V - 1) = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff]
    nlinarith [sq_nonneg ‖CFC.sqrt (Uᴴ * M) * (Uᴴ * V - 1)‖]
  have hunit : IsUnit (CFC.sqrt (Uᴴ * M)) := hP.isStrictlyPositive.isUnit_cfcSqrt _
  have h1 : Uᴴ * V = 1 := by
    rw [← sub_eq_zero]
    exact (hunit.mul_right_eq_zero).1 h0
  have hUU : U * Uᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU
  calc V = U * Uᴴ * V := by rw [hUU, one_mul]
    _ = U := by rw [mul_assoc, h1, mul_one]

namespace GeneralLinearGroup

/-- For the polar decomposition `A = P U`, `Uᴴ A = √(Aᴴ A)` is positive definite. -/
theorem posDef_conjTranspose_polarUnitary_mul (A : GL n 𝕜) :
    (((Units.polarUnitary A : unitaryGroup n 𝕜) : Matrix n n 𝕜)ᴴ * (A : Matrix n n 𝕜)).PosDef := by
  rw [← Units.polarUnitary_mul_sqrt_star_mul A, ← star_eq_conjTranspose, ← mul_assoc,
    Unitary.star_mul_self_of_mem (Units.polarUnitary A).property, one_mul]
  exact posDef_sqrt_star_mul A

/-- The unitary polar factor of an invertible matrix is a unitary matrix nearest to it for the
Frobenius norm. -/
theorem frobenius_norm_sub_polarUnitary_le (A : GL n 𝕜) {V : Matrix n n 𝕜}
    (hV : V ∈ unitaryGroup n 𝕜) :
    ‖(A : Matrix n n 𝕜) - (Units.polarUnitary A : unitaryGroup n 𝕜)‖ ≤
      ‖(A : Matrix n n 𝕜) - V‖ :=
  frobenius_norm_sub_le_of_posSemidef (Units.polarUnitary A).property hV
    (posDef_conjTranspose_polarUnitary_mul A).posSemidef

/-- The unitary polar factor of an invertible matrix is the only unitary matrix nearest to it for
the Frobenius norm. -/
theorem eq_polarUnitary_of_frobenius_norm_sub_le (A : GL n 𝕜) {V : Matrix n n 𝕜}
    (hV : V ∈ unitaryGroup n 𝕜)
    (h : ‖(A : Matrix n n 𝕜) - V‖ ≤
      ‖(A : Matrix n n 𝕜) - (Units.polarUnitary A : unitaryGroup n 𝕜)‖) :
    V = (Units.polarUnitary A : unitaryGroup n 𝕜) :=
  eq_of_frobenius_norm_sub_le_of_posDef (Units.polarUnitary A).property hV
    (posDef_conjTranspose_polarUnitary_mul A) h

end GeneralLinearGroup

end Matrix
