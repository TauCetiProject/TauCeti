/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.QuasiNewton.Basic
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

/-!
# Trace and determinant of the BFGS update

The BFGS update `B₊ = B - (sᵀ B s)⁻¹ (B s)(sᵀ B) + (yᵀ s)⁻¹ y yᵀ` changes the trace and the
determinant of `B` by explicit amounts:

* `trace B₊ = trace B - (sᵀ B s)⁻¹ (B s) ⬝ᵥ (sᵀ B) + (yᵀ s)⁻¹ yᵀ y`, over any field;
* `det B₊ = det B · (yᵀ s) / (sᵀ B s)`, over any field, when `sᵀ B s ≠ 0`.

The determinant formula holds for singular `B` as well. When `yᵀ s ≠ 0`, the secant equation
`B₊ s = y` turns `B₊ (1 - s uᵀ)`, for a suitable `u` with `uᵀ s = 0`, into a rank-one
perturbation of `B`, whose determinant is given by the matrix determinant lemma
`Matrix.det_add_vecMulVec`. When `yᵀ s = 0`, `B₊` is `B` times a singular rank-one perturbation
of the identity.

For a real positive definite matrix `B`, the quantity `trace B - log (det B)` is at least the
dimension (`Matrix.PosDef.log_re_det_le_re_trace_sub_card`). Under the BFGS update along a step `s`
with `yᵀ s > 0` it changes by the difference of the values of the expression
`(yᵀ y)/(yᵀ s) - log ((yᵀ s)/(sᵀ s)) - 1` at `y` and at `B s`, and it grows by at most

`(yᵀ y)/(yᵀ s) - log ((yᵀ s)/(sᵀ s)) - 1 + log cos² θ`,

where `cos θ = (sᵀ B s)/(‖s‖ ‖B s‖)` is the cosine of the angle between `s` and `B s`. When the
ratios `(yᵀ s)/(sᵀ s)` and `(yᵀ y)/(yᵀ s)` stay between positive bounds along a run of the BFGS
method, the first part of the growth stays bounded, so the lower bound forbids `log cos² θ` from
tending to `-∞`. This is the estimate behind the global convergence of the BFGS method.

## Main results

* `Matrix.trace_bfgsUpdate`: the trace of the BFGS update.
* `Matrix.det_bfgsUpdate`: the determinant of the BFGS update.
* `Matrix.trace_sub_log_det_bfgsUpdate`: the exact change of `trace B - log (det B)` under the
  BFGS update of a symmetric matrix `B` with `det B ≠ 0` and `sᵀ B s ≠ 0`.
* `Matrix.PosDef.trace_sub_log_det_bfgsUpdate_le`: the growth of `trace B - log (det B)` under
  the BFGS update.

## References

* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006, §6.4,
  proof of Theorem 6.5, (6.45)–(6.50).
* R. H. Byrd, J. Nocedal and Y.-X. Yuan, Global convergence of a class of quasi-Newton methods on
  convex problems, *SIAM J. Numer. Anal.* 24 (1987), 1171–1190.
-/

public section

namespace Matrix

variable {𝕜 ι : Type*} [Field 𝕜] [Fintype ι]

/-- The trace of the BFGS update:
`trace B₊ = trace B - (sᵀ B s)⁻¹ (B s) ⬝ᵥ (sᵀ B) + (yᵀ s)⁻¹ yᵀ y`. -/
theorem trace_bfgsUpdate (B : Matrix ι ι 𝕜) (s y : ι → 𝕜) :
    (bfgsUpdate B s y).trace =
      B.trace - (s ⬝ᵥ (B *ᵥ s))⁻¹ * ((B *ᵥ s) ⬝ᵥ (s ᵥ* B)) + (y ⬝ᵥ s)⁻¹ * (y ⬝ᵥ y) := by
  simp [bfgsUpdate_def]

variable [DecidableEq ι]

/-- The determinant of the BFGS update along a step `s` with `sᵀ B s ≠ 0`:
`det B₊ = det B · (yᵀ s) / (sᵀ B s)`. Both sides vanish when `B` is singular. -/
theorem det_bfgsUpdate (B : Matrix ι ι 𝕜) {s : ι → 𝕜} (hs : s ⬝ᵥ (B *ᵥ s) ≠ 0) (y : ι → 𝕜) :
    (bfgsUpdate B s y).det = B.det * (y ⬝ᵥ s) / (s ⬝ᵥ (B *ᵥ s)) := by
  set a := s ⬝ᵥ (B *ᵥ s)
  set b := y ⬝ᵥ s
  have hsB : (s ᵥ* B) ⬝ᵥ s = a := (dotProduct_mulVec s B s).symm
  rcases eq_or_ne b 0 with hb | hb
  · -- If `yᵀ s = 0`, then `B₊ = B (1 - a⁻¹ s sᵀ B)`, and the second factor is singular.
    have h : bfgsUpdate B s y = B * (1 - vecMulVec (a⁻¹ • s) (s ᵥ* B)) := by
      rw [bfgsUpdate_def, show y ⬝ᵥ s = 0 from hb, _root_.inv_zero, zero_smul, add_zero,
        Matrix.mul_sub, Matrix.mul_one, mul_vecMulVec, mulVec_smul, smul_vecMulVec]
    rw [h, det_mul, TauCeti.det_one_sub_vecMulVec, dotProduct_smul, smul_eq_mul, hsB,
      inv_mul_cancel₀ hs, hb]
    simp
  -- Otherwise, by the secant equation, `B₊ (1 - s uᵀ) = B + a⁻¹ (y - B s) sᵀ B` for
  -- `u = b⁻¹ y - a⁻¹ Bᵀ s`, and `uᵀ s = 0`.
  have h : bfgsUpdate B s y * (1 - vecMulVec s (b⁻¹ • y - a⁻¹ • (s ᵥ* B))) =
      B + vecMulVec (a⁻¹ • (y - B *ᵥ s)) (s ᵥ* B) := by
    rw [Matrix.mul_sub, Matrix.mul_one, mul_vecMulVec,
      bfgsUpdate_mulVec B (by rwa [dotProduct_comm]) hs, bfgsUpdate_def,
      show s ⬝ᵥ (B *ᵥ s) = a from rfl, show y ⬝ᵥ s = b from rfl]
    simp only [vecMulVec_sub, vecMulVec_smul, smul_vecMulVec, sub_vecMulVec]
    module
  -- The perturbing factor has determinant `1`, since `uᵀ s = 0`.
  have hu : (b⁻¹ • y - a⁻¹ • (s ᵥ* B)) ⬝ᵥ s = 0 := by
    simp [sub_dotProduct, hsB, hs, show y ⬝ᵥ s = b from rfl, hb]
  -- The matrix determinant lemma for `B + a⁻¹ (y - B s) sᵀ B` reduces via `B adj B = det B`.
  have hadj (v : ι → 𝕜) : (s ᵥ* B) ⬝ᵥ (B.adjugate *ᵥ v) = B.det * (s ⬝ᵥ v) := by
    rw [← dotProduct_mulVec, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
      dotProduct_smul, smul_eq_mul]
  have hsv : s ⬝ᵥ (a⁻¹ • (y - B *ᵥ s)) = a⁻¹ * (b - a) := by
    rw [dotProduct_smul, dotProduct_sub, smul_eq_mul, dotProduct_comm s y]
  have hdet := congrArg det h
  rw [det_mul, TauCeti.det_one_sub_vecMulVec, hu, sub_zero, mul_one, det_add_vecMulVec, hadj,
    hsv] at hdet
  rw [hdet]
  field_simp
  ring

/-- **The change of `trace B - log (det B)` under the BFGS update.** For a real symmetric
matrix `B` with `det B ≠ 0`, a step `s` with `sᵀ B s ≠ 0` and a gradient change `y` with
`yᵀ s ≠ 0`, the BFGS update `B₊` satisfies

`trace B₊ - log (det B₊) = trace B - log (det B) + ((yᵀ y)/(yᵀ s) - log ((yᵀ s)/(sᵀ s)) - 1)
  - (((B s)ᵀ (B s))/(sᵀ B s) - log ((sᵀ B s)/(sᵀ s)) - 1)`.

The two brackets are the same expression, in `y` and in `B s`; it vanishes when `y = s`
(Nocedal–Wright, (6.45)–(6.49)). -/
theorem trace_sub_log_det_bfgsUpdate {B : Matrix ι ι ℝ} (hB : B.IsSymm) (hdet : B.det ≠ 0)
    {s y : ι → ℝ} (ha : s ⬝ᵥ (B *ᵥ s) ≠ 0) (hsy : y ⬝ᵥ s ≠ 0) :
    (bfgsUpdate B s y).trace - Real.log (bfgsUpdate B s y).det =
      B.trace - Real.log B.det + (y ⬝ᵥ y / (y ⬝ᵥ s) - Real.log (y ⬝ᵥ s / (s ⬝ᵥ s)) - 1) -
        ((B *ᵥ s) ⬝ᵥ (B *ᵥ s) / (s ⬝ᵥ (B *ᵥ s)) - Real.log (s ⬝ᵥ (B *ᵥ s) / (s ⬝ᵥ s)) - 1) := by
  have hss : s ⬝ᵥ s ≠ 0 := dotProduct_self_eq_zero.not.2 fun h ↦ by simp [h] at hsy
  -- `B` is symmetric, so `sᵀ B = (B s)ᵀ`.
  have hsym : s ᵥ* B = B *ᵥ s := by rw [← mulVec_transpose, hB.eq]
  rw [trace_bfgsUpdate, det_bfgsUpdate B ha, hsym, Real.log_div (mul_ne_zero hdet hsy) ha,
    Real.log_mul hdet hsy, Real.log_div hsy hss, Real.log_div ha hss, inv_mul_eq_div,
    inv_mul_eq_div]
  ring

/-- **Growth of `trace B - log (det B)` under the BFGS update.** For a real positive definite
matrix `B`, a step `s` and a gradient change `y` with `yᵀ s > 0`, the BFGS update `B₊`
satisfies

`trace B₊ - log (det B₊) ≤ trace B - log (det B) + ((yᵀ y)/(yᵀ s) - log ((yᵀ s)/(sᵀ s)) - 1)
  + log ((sᵀ B s)² / ((sᵀ s) ((B s)ᵀ (B s))))`.

The last term is `log cos² θ` for the angle `θ` between `s` and `B s` (Nocedal–Wright, (6.50)). -/
theorem PosDef.trace_sub_log_det_bfgsUpdate_le {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {s y : ι → ℝ} (hsy : 0 < y ⬝ᵥ s) :
    (bfgsUpdate B s y).trace - Real.log (bfgsUpdate B s y).det ≤
      B.trace - Real.log B.det + (y ⬝ᵥ y / (y ⬝ᵥ s) - Real.log (y ⬝ᵥ s / (s ⬝ᵥ s)) - 1) +
        Real.log ((s ⬝ᵥ (B *ᵥ s)) ^ 2 / ((s ⬝ᵥ s) * ((B *ᵥ s) ⬝ᵥ (B *ᵥ s)))) := by
  have hs : s ≠ 0 := fun h ↦ by simp [h] at hsy
  have ha : 0 < s ⬝ᵥ (B *ᵥ s) := by simpa using hB.dotProduct_mulVec_pos hs
  have hss : 0 < s ⬝ᵥ s := dotProduct_self_pos_iff.2 hs
  have hc : 0 < (B *ᵥ s) ⬝ᵥ (B *ᵥ s) :=
    dotProduct_self_pos_iff.2 fun h ↦ by simp [h] at ha
  -- What remains is `log t ≤ t - 1` for `t = ((B s)ᵀ (B s)) / (sᵀ B s)`.
  have hkey := Real.log_le_sub_one_of_pos (div_pos hc ha)
  rw [Real.log_div hc.ne' ha.ne'] at hkey
  rw [trace_sub_log_det_bfgsUpdate hB.isHermitian.isSymm hB.det_pos.ne' ha.ne' hsy.ne',
    Real.log_div ha.ne' hss.ne',
    Real.log_div (pow_pos ha 2).ne' (mul_pos hss hc).ne', Real.log_mul hss.ne' hc.ne',
    Real.log_pow]
  push_cast
  linarith

end Matrix
