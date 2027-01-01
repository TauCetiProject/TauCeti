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
`QuaternionAlgebra.IsMatching`, exactly when it has norm `r` and real part `r cos θ`.

## Main results

* `QuaternionAlgebra.isMatching_smul_orthogonalRotation_iff`: a Hamilton quaternion matches
  `r • r_θ` exactly when it has norm `r` and real part `r cos θ`.
-/

public section

open Matrix Quaternion TauCeti

/-- A Hamilton quaternion matches the matrix `r • r_θ`, with `r ≥ 0` and `r_θ` a rotation, exactly
when it has norm `r` and real part `r cos θ`. -/
theorem QuaternionAlgebra.isMatching_smul_orthogonalRotation_iff {q : ℍ[ℝ]} {r θ : ℝ}
    (hr : 0 ≤ r) :
    QuaternionAlgebra.IsMatching q (r • (orthogonalRotation θ : Matrix (Fin 2) (Fin 2) ℝ)) ↔
      ‖q‖ = r ∧ q.re = r * Real.cos θ := by
  have htrace : (r • (orthogonalRotation θ : Matrix (Fin 2) (Fin 2) ℝ)).trace =
      2 * (r * Real.cos θ) := by
    rw [trace_smul, coe_orthogonalRotation, trace_fin_two_of, smul_eq_mul]
    ring
  have hdet : (r • (orthogonalRotation θ : Matrix (Fin 2) (Fin 2) ℝ)).det = r ^ 2 := by
    rw [det_smul, det_orthogonalRotation, Fintype.card_fin, mul_one]
  have hnorm : QuaternionAlgebra.normForm (-1) 0 (-1) q = ‖q‖ ^ 2 := by
    rw [← normSq_eq_normForm, normSq_eq_norm_mul_self, sq]
  rw [QuaternionAlgebra.isMatching_iff, htrace, hdet, hnorm, QuaternionAlgebra.reducedTrace_apply]
  constructor
  · rintro ⟨ht, hd⟩
    exact ⟨((sq_eq_sq₀ hr (norm_nonneg q)).1 hd).symm, by linarith⟩
  · rintro ⟨hn, hre⟩
    exact ⟨by linarith, by rw [hn]⟩
