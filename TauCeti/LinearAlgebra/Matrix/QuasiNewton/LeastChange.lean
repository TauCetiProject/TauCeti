/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.QuasiNewton.Basic
import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef.LDL
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.Logic.Function.Basic

/-!
# The least-change characterization of the DFP update

Let `B` be a symmetric matrix, `s` a step and `y` a gradient change, and let `W` be a positive
definite weight with `W s = y`. Among the symmetric matrices `X` with `X s = y`, the DFP update
`D = dfpUpdate B s y` is the unique one closest to `B` in the weighted Frobenius norm
`‖W^(-1/2) (X - B) W^(-1/2)‖`, whose square is `trace (W⁻¹ (X - B) W⁻¹ (X - B))`.

The argument is a Pythagorean identity. With `M = W⁻¹`, so that `M y = s`, the matrix
`M (D - B) M` has the form `a sᵀ + s bᵀ`. Hence it is orthogonal, in the trace pairing, to every
symmetric `Z` with `Z s = 0`, and these `Z` are the differences `X - D` of feasible matrices. So
the objective at `X` exceeds the objective at `D` by `trace (M Z M Z)`, which is positive for
`Z ≠ 0` (`Matrix.PosDef.trace_conjTranspose_mul_mul_mul_pos`).

The inverse BFGS update is the DFP update with `s` and `y` interchanged, so it has the dual
characterization: for a positive definite weight `M` with `M y = s`, `bfgsInvUpdate H s y` is the
unique symmetric `X` with `X y = s` closest to `H` in the norm defined by `M`.

## Main results

* `Matrix.trace_mul_dfpUpdate_sub_mul_mul_eq_zero`: if `M y = s`, `yᵀ M = sᵀ`, `Z s = 0` and
  `sᵀ Z = 0`, then `trace (M (dfpUpdate B s y - B) M Z) = 0`, over any field.
* `Matrix.dfpUpdate_mulVec_of_posDef`: if `W` is positive definite and `W s = y`, the DFP update
  sends `s` to `y`.
* `Matrix.dfpUpdate_least_change`: the DFP update is the unique closest symmetric matrix
  satisfying the secant equation.
* `Matrix.bfgsInvUpdate_least_change`: the dual statement for the inverse BFGS update.

## References

* J. E. Dennis and J. J. Moré, *Quasi-Newton methods, motivation and theory*, SIAM Review 19
  (1977), 46-89: Theorem 7.3. The characterization is due to J. Greenstadt and D. Goldfarb
  (1970).
-/

public section

namespace Matrix

variable {𝕜 ι : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]

/-- **Orthogonality of the DFP correction.** Let `M` satisfy `M y = s` and `yᵀ M = sᵀ` (for
instance a symmetric `M` with `M y = s`), and let `Z` satisfy `Z s = 0` and `sᵀ Z = 0`. Then the
DFP correction `dfpUpdate B s y - B` is orthogonal to `Z` in the trace pairing weighted by `M`:
`trace (M (dfpUpdate B s y - B) M Z) = 0`. No condition on `B` is needed. -/
theorem trace_mul_dfpUpdate_sub_mul_mul_eq_zero (B : Matrix ι ι 𝕜) {s y : ι → 𝕜}
    {M Z : Matrix ι ι 𝕜} (hMy : M *ᵥ y = s) (hyM : y ᵥ* M = s) (hZs : Z *ᵥ s = 0)
    (hsZ : s ᵥ* Z = 0) : (M * (dfpUpdate B s y - B) * M * Z).trace = 0 := by
  set ρ := (y ⬝ᵥ s)⁻¹ with hρ
  set Q : Matrix ι ι 𝕜 := 1 - ρ • vecMulVec s y with hQ
  -- With `P = M - ρ s sᵀ`, `M Qᵀ = Q M = P`, so `M D M = P B P + ρ s sᵀ`.
  set P : Matrix ι ι 𝕜 := M - ρ • vecMulVec s s
  have hMQ : M * Qᵀ = P := by
    simp [Q, P, Matrix.mul_sub, transpose_smul, transpose_vecMulVec, mul_vecMulVec, hMy]
  have hQM : Q * M = P := by
    simp [Q, P, Matrix.sub_mul, vecMulVec_mul, hyM]
  have hMyyM : M * vecMulVec y y * M = vecMulVec s s := by
    rw [mul_vecMulVec, vecMulVec_mul, hMy, hyM]
  have hMDM : M * dfpUpdate B s y * M = P * B * P + ρ • vecMulVec s s := by
    calc M * dfpUpdate B s y * M = M * Qᵀ * B * (Q * M) + ρ • (M * vecMulVec y y * M) := by
          rw [dfpUpdate_eq_transpose_mul_mul_add, ← hρ, ← hQ]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_assoc]
      _ = P * B * P + ρ • vecMulVec s s := by rw [hMQ, hQM, hMyyM]
  -- `Z` absorbs the correction `ρ s sᵀ` on both sides: `P Z = M Z` and `Z P = Z M`.
  have hPZ : P * Z = M * Z := by
    simp [P, Matrix.sub_mul, vecMulVec_mul, hsZ]
  have hZP : Z * P = Z * M := by
    simp [P, Matrix.mul_sub, mul_vecMulVec, hZs]
  have hPZP : P * Z * P = M * Z * M := by
    rw [hPZ, Matrix.mul_assoc, hZP, Matrix.mul_assoc]
  have hssZ : (vecMulVec s s * Z).trace = 0 := by
    simp [vecMulVec_mul, hsZ]
  -- By cyclicity of the trace, `trace (A B A Z) = trace (B (A Z A))`, and `P Z P = M Z M`.
  have hcyc (A : Matrix ι ι 𝕜) : (A * B * A * Z).trace = (B * (A * Z * A)).trace := by
    simpa only [Matrix.mul_assoc] using trace_mul_comm A (B * A * Z)
  have hPBPZ : (P * B * P * Z).trace = (M * B * M * Z).trace := by
    rw [hcyc P, hcyc M, hPZP]
  simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, hMDM, hssZ, hPBPZ]

/-- The secant equation for the DFP update with a positive definite weight: if `W` is positive
definite and `W s = y`, then `dfpUpdate B s y` sends `s` to `y`. For `s ≠ 0`, `sᵀ y = sᵀ W s` is
positive; for `s = 0`, also `y = 0`. -/
theorem dfpUpdate_mulVec_of_posDef [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [StarRing 𝕜]
    (B : Matrix ι ι 𝕜) {W : Matrix ι ι 𝕜} (hW : W.PosDef) {s y : ι → 𝕜} (hWs : W *ᵥ s = y) :
    dfpUpdate B s y *ᵥ s = y := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [← hWs]
  have := Function.nonempty_of_ne hs
  have := hW.trivialStar
  refine dfpUpdate_mulVec B ?_
  rw [← hWs]
  simpa using (hW.dotProduct_mulVec_pos hs).ne'

/-- The inverse secant equation for the inverse BFGS update with a positive definite weight: if
`M` is positive definite and `M y = s`, then `bfgsInvUpdate H s y` sends `y` to `s`. -/
theorem bfgsInvUpdate_mulVec_of_posDef [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [StarRing 𝕜]
    (H : Matrix ι ι 𝕜) {M : Matrix ι ι 𝕜} (hM : M.PosDef) {s y : ι → 𝕜} (hMy : M *ᵥ y = s) :
    bfgsInvUpdate H s y *ᵥ y = s := by
  rw [bfgsInvUpdate_eq_dfpUpdate]
  exact dfpUpdate_mulVec_of_posDef H hM hMy

section Real

/-- **The least-change characterization of the DFP update** (Greenstadt, Goldfarb). Let `B` be
symmetric and `W` positive definite with `W s = y`. Among the symmetric matrices `X` with
`X s = y`, the DFP update `D = dfpUpdate B s y` (which is one of them, by
`Matrix.IsSymm.dfpUpdate` and `Matrix.dfpUpdate_mulVec_of_posDef`) is the unique minimizer of
`trace (W⁻¹ (X - B) W⁻¹ (X - B))`, the squared Frobenius norm of `W^(-1/2) (X - B) W^(-1/2)`:
every other such `X` gives a strictly larger value. -/
theorem dfpUpdate_least_change {B W X : Matrix ι ι ℝ} (hB : B.IsSymm) (hW : W.PosDef)
    {s y : ι → ℝ} (hWs : W *ᵥ s = y) (hX : X.IsSymm) (hXs : X *ᵥ s = y)
    (hXD : X ≠ dfpUpdate B s y) :
    (W⁻¹ * (dfpUpdate B s y - B) * W⁻¹ * (dfpUpdate B s y - B)).trace <
      (W⁻¹ * (X - B) * W⁻¹ * (X - B)).trace := by
  set D := dfpUpdate B s y
  set M := W⁻¹
  have hM : M.PosDef := hW.inv
  have hMy : M *ᵥ y = s := by
    rw [← hWs, mulVec_mulVec, nonsing_inv_mul _ (W.isUnit_iff_isUnit_det.1 hW.isUnit),
      one_mulVec]
  have hyM : y ᵥ* M = s := by
    rw [← mulVec_transpose, hM.isHermitian.isSymm.eq, hMy]
  -- `Z = X - D` is symmetric, nonzero and kills `s` on both sides.
  set Z := X - D
  have hZ : Z.IsSymm := hX.sub (hB.dfpUpdate s y)
  have hZs : Z *ᵥ s = 0 := by
    simp [Z, sub_mulVec, hXs, D, dfpUpdate_mulVec_of_posDef B hW hWs]
  have hsZ : s ᵥ* Z = 0 := by rw [← mulVec_transpose, hZ.eq, hZs]
  have hZ0 : Z ≠ 0 := sub_ne_zero.2 hXD
  -- The objective at `X = D + Z` is the objective at `D` plus `trace (M Z M Z)`, since the
  -- cross term vanishes.
  have hcyc (A : Matrix ι ι ℝ) : (M * A * M * A).trace = (A * M * A * M).trace := by
    simpa only [Matrix.mul_assoc] using trace_mul_comm M (A * M * A)
  have hcross : ((D - B) * M * Z * M).trace = 0 := by
    rw [← trace_mul_dfpUpdate_sub_mul_mul_eq_zero B hMy hyM hZs hsZ]
    simpa only [Matrix.mul_assoc] using trace_mul_comm ((D - B) * M * Z) M
  have hpos := hM.trace_conjTranspose_mul_mul_mul_pos hM hZ0
  rw [conjTranspose_eq_transpose_of_trivial, hZ.eq] at hpos
  have hpyth : (M * (X - B) * M * (X - B)).trace =
      (M * (D - B) * M * (D - B)).trace + (Z * M * Z * M).trace := by
    rw [hcyc (X - B), hcyc (D - B), show X - B = (D - B) + Z by simp only [Z]; abel,
      trace_add_mul_add_mul, hcross]
    ring
  linarith

/-- **The least-change characterization of the inverse BFGS update.** Let `H` be symmetric and
`M` positive definite with `M y = s`. Among the symmetric matrices `X` with `X y = s`, the inverse
BFGS update `bfgsInvUpdate H s y` is the unique minimizer of
`trace (M⁻¹ (X - H) M⁻¹ (X - H))`. This is `Matrix.dfpUpdate_least_change` with `s` and `y`
interchanged. -/
theorem bfgsInvUpdate_least_change {H M X : Matrix ι ι ℝ} (hH : H.IsSymm) (hM : M.PosDef)
    {s y : ι → ℝ} (hMy : M *ᵥ y = s) (hX : X.IsSymm) (hXy : X *ᵥ y = s)
    (hXD : X ≠ bfgsInvUpdate H s y) :
    (M⁻¹ * (bfgsInvUpdate H s y - H) * M⁻¹ * (bfgsInvUpdate H s y - H)).trace <
      (M⁻¹ * (X - H) * M⁻¹ * (X - H)).trace := by
  rw [bfgsInvUpdate_eq_dfpUpdate] at hXD ⊢
  exact dfpUpdate_least_change hH hM hMy hX hXy hXD

end Real

end Matrix
