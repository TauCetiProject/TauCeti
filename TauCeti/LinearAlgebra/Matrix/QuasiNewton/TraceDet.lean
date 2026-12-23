/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.QuasiNewton.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Data.Matrix.DotProduct

/-!
# Trace and determinant of the BFGS update

The BFGS update `B₊ = B - (sᵀ B s)⁻¹ (B s)(sᵀ B) + (yᵀ s)⁻¹ y yᵀ` changes the trace and the
determinant of `B` by explicit amounts:

* `trace B₊ = trace B - (sᵀ B s)⁻¹ (B s) ⬝ᵥ (sᵀ B) + (yᵀ s)⁻¹ yᵀ y`, over any field;
* `det B₊ = det B · (yᵀ s) / (sᵀ B s)`, over any field, when `sᵀ B s ≠ 0`.

For invertible `B`, the determinant formula follows from the generalized matrix determinant lemma
`Matrix.det_add_mul`, which turns the rank-two correction `B₊ - B = U V` into a `2 × 2`
determinant. For singular `B`, both sides vanish.

For a real positive definite matrix `B`, the quantity `trace B - log (det B)` is at least the
dimension (`Matrix.PosDef.log_det_le_trace_sub_card`). Under the BFGS update along a step `s`
with `yᵀ s > 0` it grows by at most

`(yᵀ y)/(yᵀ s) - log ((yᵀ s)/(sᵀ s)) - 1 + log cos² θ`,

where `cos θ = (sᵀ B s)/(‖s‖ ‖B s‖)` is the cosine of the angle between `s` and `B s`. When the
ratios `(yᵀ s)/(sᵀ s)` and `(yᵀ y)/(yᵀ s)` stay between positive bounds along a run of the BFGS
method, the first part of the growth stays bounded, so the lower bound forbids `log cos² θ` from
tending to `-∞`. This is the estimate behind the global convergence of the BFGS method.

## Main results

* `Matrix.trace_bfgsUpdate`: the trace of the BFGS update.
* `Matrix.det_bfgsUpdate`: the determinant of the BFGS update.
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
  rw [bfgsUpdate_def, trace_add, trace_sub, trace_smul, trace_smul, trace_vecMulVec,
    trace_vecMulVec, smul_eq_mul, smul_eq_mul]

variable [DecidableEq ι]

/-- The BFGS update of a singular matrix along a step `s` with `sᵀ B s ≠ 0` is singular. -/
private theorem det_bfgsUpdate_eq_zero {B : Matrix ι ι 𝕜} (hB : B.det = 0) {s : ι → 𝕜}
    (hs : s ⬝ᵥ (B *ᵥ s) ≠ 0) (y : ι → 𝕜) : (bfgsUpdate B s y).det = 0 := by
  have hBs : B *ᵥ s ≠ 0 := fun h ↦ hs (by simp [h])
  -- `B₊ w = B w - (sᵀ B s)⁻¹ (sᵀ B w) B s + (yᵀ s)⁻¹ (yᵀ w) y`.
  have hmul (w : ι → 𝕜) : bfgsUpdate B s y *ᵥ w = B *ᵥ w -
      ((s ⬝ᵥ (B *ᵥ s))⁻¹ * (s ⬝ᵥ (B *ᵥ w))) • (B *ᵥ s) + ((y ⬝ᵥ s)⁻¹ * (y ⬝ᵥ w)) • y := by
    simp [bfgsUpdate_def, add_mulVec, sub_mulVec, smul_mulVec, vecMulVec_mulVec,
      ← dotProduct_mulVec, smul_smul]
  refine exists_mulVec_eq_zero_iff.1 ?_
  rcases eq_or_ne (y ⬝ᵥ s) 0 with hb | hb
  · -- If `yᵀ s = 0`, then `B₊` sends `s` to `0`.
    exact ⟨s, fun h ↦ hs (by simp [h]), by simp [hmul, hb, hs]⟩
  -- Otherwise `B₊` sends `w = (yᵀ s) v - (yᵀ v) s` to `0`, for `v ≠ 0` in the kernel of `B`.
  obtain ⟨v, hv, hBv⟩ := exists_mulVec_eq_zero_iff.2 hB
  refine ⟨(y ⬝ᵥ s) • v - (y ⬝ᵥ v) • s, fun h ↦ hv ?_, ?_⟩
  · have h' := congrArg (B *ᵥ ·) h
    simp only [mulVec_sub, mulVec_smul, hBv, smul_zero, zero_sub, mulVec_zero, neg_eq_zero,
      smul_eq_zero, hBs, or_false] at h'
    simpa [h', hb] using h
  · simp only [hmul, mulVec_sub, mulVec_smul, hBv, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hc : (s ⬝ᵥ (B *ᵥ s))⁻¹ * (y ⬝ᵥ v * s ⬝ᵥ (B *ᵥ s)) = y ⬝ᵥ v := by field_simp
    simp [mul_comm (y ⬝ᵥ s), hc]

/-- The determinant of the BFGS update along a step `s` with `sᵀ B s ≠ 0`:
`det B₊ = det B · (yᵀ s) / (sᵀ B s)`. Both sides vanish when `B` is singular. -/
theorem det_bfgsUpdate (B : Matrix ι ι 𝕜) {s : ι → 𝕜} (hs : s ⬝ᵥ (B *ᵥ s) ≠ 0) (y : ι → 𝕜) :
    (bfgsUpdate B s y).det = B.det * (y ⬝ᵥ s) / (s ⬝ᵥ (B *ᵥ s)) := by
  rcases eq_or_ne B.det 0 with hB | hB
  · rw [det_bfgsUpdate_eq_zero hB hs, hB, zero_mul, zero_div]
  replace hB : IsUnit B.det := hB.isUnit
  set a := s ⬝ᵥ (B *ᵥ s)
  set b := y ⬝ᵥ s
  -- The correction is `U V` with the columns `U = [-B s, y]` and the rows
  -- `V = [a⁻¹ sᵀ B; b⁻¹ yᵀ]`, so `Matrix.det_add_mul` applies.
  let U : Matrix ι (Fin 2) 𝕜 := of fun i j ↦ ![-(B *ᵥ s) i, y i] j
  let V : Matrix (Fin 2) ι 𝕜 := of ![a⁻¹ • (s ᵥ* B), b⁻¹ • y]
  have hupd : bfgsUpdate B s y = B + U * V := by
    rw [bfgsUpdate_def]
    ext i j
    simp [U, V, Matrix.mul_apply, vecMulVec_apply, Fin.sum_univ_two]
    ring
  have hBinv : B⁻¹ *ᵥ (B *ᵥ s) = s := by rw [mulVec_mulVec, nonsing_inv_mul B hB, one_mulVec]
  have hBU : B⁻¹ * U = of fun i j ↦ ![-s i, (B⁻¹ *ᵥ y) i] j := by
    ext i j
    fin_cases j
    · simpa [U, Matrix.mul_apply, mulVec, dotProduct] using congrFun hBinv i
    · simp [U, Matrix.mul_apply, mulVec, dotProduct]
  have hVU : V * (B⁻¹ * U) = !![a⁻¹ * ((s ᵥ* B) ⬝ᵥ -s), a⁻¹ * ((s ᵥ* B) ⬝ᵥ (B⁻¹ *ᵥ y));
      b⁻¹ * (y ⬝ᵥ -s), b⁻¹ * (y ⬝ᵥ (B⁻¹ *ᵥ y))] := by
    rw [hBU]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, dotProduct, Finset.mul_sum, mul_assoc]
  have hsBy : (s ᵥ* B) ⬝ᵥ (B⁻¹ *ᵥ y) = b := by
    rw [← dotProduct_mulVec, mulVec_mulVec, mul_nonsing_inv B hB, one_mulVec, dotProduct_comm]
  -- `det (1 + V B⁻¹ U) = a⁻¹ b⁻¹ b²`, which is `b / a` whether or not `b = 0`.
  have hb : b * (b⁻¹ * b) = b := by rcases eq_or_ne b 0 with h | h <;> simp [h]
  rw [hupd, det_add_mul U V hB, Matrix.mul_assoc, hVU, det_fin_two]
  simp only [Matrix.add_apply, one_apply_eq, one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), of_apply, cons_val', cons_val_zero,
    cons_val_one, empty_val', cons_val_fin_one, dotProduct_neg, ← dotProduct_mulVec, hsBy]
  linear_combination (B.det * a⁻¹) * hb -
    B.det * (1 + b⁻¹ * (y ⬝ᵥ (B⁻¹ *ᵥ y))) * mul_inv_cancel₀ hs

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
  -- `B` is symmetric, so `sᵀ B = (B s)ᵀ`.
  have hsym : s ᵥ* B = B *ᵥ s := by
    rw [← mulVec_transpose, ← conjTranspose_eq_transpose_of_trivial, hB.isHermitian.eq]
  have hdet := hB.det_pos
  rw [trace_bfgsUpdate, det_bfgsUpdate B ha.ne', hsym,
    Real.log_div (by positivity) ha.ne', Real.log_mul hdet.ne' hsy.ne',
    Real.log_div hsy.ne' hss.ne', Real.log_div (by positivity) (by positivity),
    Real.log_mul hss.ne' hc.ne', Real.log_pow]
  -- What remains is `log t ≤ t - 1` for `t = ((B s)ᵀ (B s)) / (sᵀ B s)`.
  have hkey := Real.log_le_sub_one_of_pos (div_pos hc ha)
  rw [Real.log_div hc.ne' ha.ne'] at hkey
  rw [inv_mul_eq_div, inv_mul_eq_div]
  push_cast
  linarith

end Matrix
