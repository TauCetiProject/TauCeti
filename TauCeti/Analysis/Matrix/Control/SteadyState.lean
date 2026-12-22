/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Control.Stabilizability
public import TauCeti.LinearAlgebra.Matrix.Control.Riccati
import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.Matrix.Control.InfiniteHorizon
import TauCeti.LinearAlgebra.Matrix.Control.Regulator.Stability

/-!
# The steady-state Kalman filter

Consider a filter with process-noise covariance `G Gᵀ` and positive definite observation-noise
covariance `R`. If `(A, C)` is detectable and `(A, G)` is stabilizable,
`Matrix.exists_steadyState_riccatiMap` gives a unique positive semidefinite fixed point of the
filter Riccati map. The predicted covariances converge to it from every positive semidefinite
start. The Kalman gain `K` at that limit makes the prediction error matrix `A (1 - K C)` Schur
stable.

Under Kalman's duality, the covariance recursion is value iteration for the regulator with
state matrix `Aᵀ`, input matrix `Cᵀ` and state weight `G Gᵀ`. By
`Matrix.transpose_mul_one_sub_kalmanGain_mul`, the regulator's closed loop is the transpose
of the prediction error matrix.

## References

* B. D. O. Anderson and J. B. Moore, *Optimal Filtering* (1979), §4.4, p. 77
  (convergence and stability) and p. 82 (uniqueness).
-/

public section

open Filter Topology

namespace Matrix

variable {n p q : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] [Fintype q]

/-- **Steady-state Kalman filter.** Suppose `R` is positive definite, `(A, C)` is detectable
and `(A, G)` is stabilizable. With process-noise covariance `G Gᵀ`, the filter Riccati map has
a unique positive semidefinite fixed point. Its iterates from every positive semidefinite start
converge to that point, and the corresponding prediction error dynamics are Schur stable. -/
theorem exists_steadyState_riccatiMap (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    (G : Matrix n q ℝ) (R : Matrix p p ℝ) (hR : R.PosDef)
    (hd : IsSchurDetectable A C) (hs : IsSchurStabilizable A G) :
    ∃ P : Matrix n n ℝ, (P.PosSemidef ∧ riccatiMap A C (G * Gᵀ) R P = P) ∧
      (∀ P' : Matrix n n ℝ, P'.PosSemidef → riccatiMap A C (G * Gᵀ) R P' = P' → P' = P) ∧
      (∀ P₀ : Matrix n n ℝ, P₀.PosSemidef →
        Tendsto (fun k => (riccatiMap A C (G * Gᵀ) R)^[k] P₀) atTop (𝓝 P)) ∧
      IsSchurStable (A * (1 - kalmanGain C R P * C)) := by
  -- Detectability supplies a stabilizing feedback for the dual regulator.
  rw [isSchurDetectable_iff, isSchurStabilizable_iff] at hd
  obtain ⟨L, hL⟩ := hd
  have hQ : ((Gᵀ)ᵀ * Gᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self Gᵀ
  obtain ⟨P, hlim⟩ := hQ.exists_tendsto_riccatiMap_iterate_zero hR hL.isTopologicallyNilpotent
  obtain ⟨hP, hfix⟩ := posSemidef_and_riccatiMap_eq_of_tendsto_iterate hQ hR PosSemidef.zero hlim
  -- Stabilizability supplies the observer for the same regulator.
  have hobs : ∃ F : Matrix q n ℝ, IsTopologicallyNilpotent ((Aᵀ)ᵀ + (Gᵀ)ᵀ * F) := by
    simpa only [transpose_transpose, isSchurStable_iff_isTopologicallyNilpotent] using
      (isSchurStabilizable_iff A G).mp hs
  refine ⟨P, ⟨hP, ?_⟩, ?_, ?_, ?_⟩
  · simpa only [transpose_transpose] using hfix
  · intro P' hP' hfix'
    exact eq_of_posSemidef_riccatiMap hP' hP hR hobs
      (by simpa only [transpose_transpose] using hfix') hfix
  · intro P₀ hP₀
    simpa only [transpose_transpose] using
      tendsto_riccatiMap_iterate_of_detectable hP hP₀ hR hobs hfix
  · rw [← isSchurStable_transpose,
      transpose_mul_one_sub_kalmanGain_mul A C hP.isHermitian.isSymm hR.isHermitian.isSymm]
    exact isSchurStable_add_mul_lqrGain hP hR hobs hfix

end Matrix
