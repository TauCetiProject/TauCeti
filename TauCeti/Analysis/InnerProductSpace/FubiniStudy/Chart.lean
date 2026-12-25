/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.InnerProductSpace.FubiniStudy.Basic
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
import TauCeti.LinearAlgebra.Matrix.PosDef.RankOne

/-!
# The Fubini–Study metric of real projective space in an affine chart

In the affine chart `t ↦ [1 : t]` of real projective space, the Fubini–Study metric at `t ∈ ℝⁿ`
is the matrix `M(t) = ((1 + ‖t‖²) I - t tᵀ) / (1 + ‖t‖²)²`. This file proves that it is positive
definite with determinant `(1 + ‖t‖²)^{-(n+1)}`, and relates it to the homogeneous form
`TauCeti.fubiniStudyHermitian`.

## Main definitions

* `TauCeti.fubiniStudyMetric t`: the matrix `M(t)`.

## Main results

* `TauCeti.posDef_fubiniStudyMetric` and `TauCeti.det_fubiniStudyMetric`.
* `TauCeti.fubiniStudyMetric_apply_eq_pi_mul_fubiniStudyHermitian`: `M(t)` is `π` times the
  homogeneous form `TauCeti.fubiniStudyHermitian` at `(1, t)`, on the lifts of the coordinate
  vectors.
-/

public section

noncomputable section

open Matrix
open scoped RealInnerProductSpace

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Fubini–Study metric of real projective space in the affine chart `t ↦ [1 : t]`:
the matrix `((1 + ‖t‖²) I - t tᵀ) / (1 + ‖t‖²)²`. -/
def fubiniStudyMetric (t : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  ((1 + ‖t‖ ^ 2) ^ 2)⁻¹ • ((1 + ‖t‖ ^ 2) • (1 : Matrix ι ι ℝ) - vecMulVec t.ofLp t.ofLp)

/-- `TauCeti.fubiniStudyMetric t` as a matrix: `((1 + ‖t‖²) I - t tᵀ) / (1 + ‖t‖²)²`. -/
theorem fubiniStudyMetric_def (t : EuclideanSpace ℝ ι) :
    fubiniStudyMetric t =
      ((1 + ‖t‖ ^ 2) ^ 2)⁻¹ • ((1 + ‖t‖ ^ 2) • (1 : Matrix ι ι ℝ) - vecMulVec t.ofLp t.ofLp) :=
  (rfl)

/-- The entries of `TauCeti.fubiniStudyMetric`. -/
theorem fubiniStudyMetric_apply (t : EuclideanSpace ℝ ι) (k l : ι) :
    fubiniStudyMetric t k l =
      ((1 + ‖t‖ ^ 2) * (if k = l then 1 else 0) - t k * t l) / (1 + ‖t‖ ^ 2) ^ 2 := by
  simp only [fubiniStudyMetric_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    vecMulVec_apply, smul_eq_mul]
  ring

/-- The determinant of the Fubini–Study metric in the affine chart is
`(1 + ‖t‖²)^{-(n+1)}`, `n` being the dimension. -/
theorem det_fubiniStudyMetric (t : EuclideanSpace ℝ ι) :
    (fubiniStudyMetric t).det = ((1 + ‖t‖ ^ 2) ^ (Fintype.card ι + 1))⁻¹ := by
  set c := 1 + ‖t‖ ^ 2 with hc
  have hc0 : c ≠ 0 := by positivity
  have h : c • (1 : Matrix ι ι ℝ) - vecMulVec t.ofLp t.ofLp =
      c • (1 - vecMulVec (c⁻¹ • t.ofLp) t.ofLp) := by
    rw [smul_sub, ← smul_vecMulVec, smul_smul, mul_inv_cancel₀ hc0, one_smul]
  rw [fubiniStudyMetric_def, ← hc, h, det_smul, det_smul, det_one_sub_vecMulVec, dotProduct_smul,
    EuclideanSpace.dotProduct_ofLp_self, smul_eq_mul, show ‖t‖ ^ 2 = c - 1 by rw [hc]; ring,
    inv_pow, ← pow_mul, pow_succ]
  field_simp
  ring

/-- The Fubini–Study metric in the affine chart is positive definite. -/
theorem posDef_fubiniStudyMetric (t : EuclideanSpace ℝ ι) : (fubiniStudyMetric t).PosDef := by
  have hc : 0 < 1 + ‖t‖ ^ 2 := by positivity
  rw [fubiniStudyMetric_def]
  refine PosDef.smul ?_ (by positivity)
  have hinv : ((1 + ‖t‖ ^ 2) • (1 : Matrix ι ι ℝ))⁻¹ = (1 + ‖t‖ ^ 2)⁻¹ • 1 :=
    inv_eq_right_inv (by rw [smul_mul_smul, mul_inv_cancel₀ hc.ne', one_smul, mul_one])
  simpa only [one_smul] using (PosDef.sub_smul_vecMulVec_iff (PosDef.one.smul hc) 1 t.ofLp).mpr
    (by rw [hinv, smul_mulVec, one_mulVec, dotProduct_smul, EuclideanSpace.dotProduct_ofLp_self,
      smul_eq_mul, one_mul, inv_mul_lt_one₀ hc]; linarith)

/-- `TauCeti.fubiniStudyMetric` is `π` times the homogeneous Fubini–Study form
`TauCeti.fubiniStudyHermitian` at the point `(1, t)` of `ℝ^{m+1}`, evaluated on the lifts
`(0, eₖ)` and `(0, eₗ)` of the coordinate vectors of the affine chart. -/
theorem fubiniStudyMetric_apply_eq_pi_mul_fubiniStudyHermitian {m : ℕ}
    (t : EuclideanSpace ℝ (Fin m)) (k l : Fin m) :
    fubiniStudyMetric t k l = Real.pi * fubiniStudyHermitian ℝ
      (WithLp.toLp 2 (Fin.cons 1 t.ofLp : Fin (m + 1) → ℝ))
      (EuclideanSpace.single k.succ 1) (EuclideanSpace.single l.succ 1) := by
  have hnorm : ‖(WithLp.toLp 2 (Fin.cons 1 t.ofLp : Fin (m + 1) → ℝ))‖ ^ 2 = 1 + ‖t‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    simp
  rw [fubiniStudyMetric_apply, fubiniStudyHermitian_apply, hnorm,
    show ‖(WithLp.toLp 2 (Fin.cons 1 t.ofLp : Fin (m + 1) → ℝ))‖ ^ 4 = (1 + ‖t‖ ^ 2) ^ 2 by
      rw [← hnorm]; ring]
  simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    PiLp.single_apply, Fin.succ_inj, conj_trivial, one_mul, Fin.cons_succ,
    RCLike.ofReal_real_eq_id, id_eq]
  field_simp [Real.pi_ne_zero]
  rcases eq_or_ne k l with rfl | h
  · simp
  · simp [h, Ne.symm h]

end TauCeti
