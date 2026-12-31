/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Quaternion
public import TauCeti.Algebra.Quaternion.Matching.Basic
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.FinTwo

/-!
# Hamilton quaternions matching a multiple of a rotation

Every elliptic element of `GL₂(ℝ)` of positive determinant is conjugate to `r • r_θ`, for `r > 0`
and a rotation `r_θ`. A Hamilton quaternion matches this matrix, in the sense of
`QuaternionAlgebra.IsMatching`, when it has norm `r` and real part `r cos θ`.

## Main results

* `QuaternionAlgebra.IsMatching.norm_eq_and_re_eq`: a Hamilton quaternion that matches `r • r_θ`
  has norm `r` and real part `r cos θ`.
-/

public section

open Matrix Quaternion TauCeti

/-- A Hamilton quaternion that matches the matrix `r • r_θ`, with `r ≥ 0` and `r_θ` a rotation, has
norm `r` and real part `r cos θ`. -/
theorem QuaternionAlgebra.IsMatching.norm_eq_and_re_eq {q : ℍ[ℝ]} {r θ : ℝ} (hr : 0 ≤ r)
    (h : QuaternionAlgebra.IsMatching q
      (r • (orthogonalRotation θ : Matrix (Fin 2) (Fin 2) ℝ))) :
    ‖q‖ = r ∧ q.re = r * Real.cos θ := by
  obtain ⟨htr, hdet⟩ := QuaternionAlgebra.isMatching_iff.1 h
  rw [← normSq_eq_normForm, normSq_eq_norm_mul_self, det_smul, det_orthogonalRotation,
    Fintype.card_fin, mul_one, sq] at hdet
  rw [QuaternionAlgebra.reducedTrace_apply, trace_smul, coe_orthogonalRotation,
    trace_fin_two_of, smul_eq_mul] at htr
  exact ⟨(mul_self_inj (norm_nonneg q) hr).1 hdet.symm, by linear_combination -htr / 2⟩
