/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Control.Riccati
public import Mathlib.Topology.Algebra.Star.Real
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Field.Lemmas
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.Topology.Algebra.Matrix.Symmetric

/-!
# Value iteration for the discrete Riccati map

For a positive semidefinite `Q` and a positive definite `R`, the iterates
`(riccatiMap A C Q R)^[j] 0` of the discrete Riccati map from `0` are nondecreasing in the Loewner
order. If they converge, their limit `P` is positive semidefinite, solves the discrete algebraic
Riccati equation `riccatiMap A C Q R P = P`, and lies below every positive semidefinite solution.

For the transposed pair `(Aᵀ, Bᵀ)`, `riccatiMap Aᵀ Bᵀ Q R` is the control Riccati map of the
linear-quadratic regulator for `x ↦ A x + B u`, and its iterates from `0` are the cost-to-go
matrices of finite horizons with no terminal cost (`TauCeti.valueMatrix_const`); the iteration is
then called value iteration. For `(A, C)` itself the iterates are the predicted covariances of the
Kalman filter. The statements are made for any `A` and `C` and so cover both.

The limit solves the equation because the Riccati map is continuous at every `P` whose innovation
covariance `C P Cᵀ + R` is invertible (`Matrix.continuousAt_riccatiMap`), which holds at every
positive semidefinite `P` when `R` is positive definite.

## Main results

* `Matrix.continuousAt_riccatiMap`: the Riccati map is continuous where the innovation covariance
  is invertible.
* `Matrix.riccatiMap_iterate_sub_posSemidef`: the iterates of the Riccati map are monotone in the
  Loewner order.
* `Matrix.riccatiMap_iterate_zero_succ_sub_posSemidef`: the iterates from `0` are nondecreasing.
* `Matrix.sub_riccatiMap_iterate_zero_posSemidef_of_fixed`: every positive semidefinite
  fixed point bounds the iterates from `0` above.
* `Matrix.exists_tendsto_riccatiMap_iterate_zero_of_fixed`: such a fixed point ensures
  convergence from `0`.
* `Matrix.posSemidef_and_riccatiMap_eq_of_tendsto_iterate`: a limit from any positive
  semidefinite start is a positive semidefinite fixed point.
* `Matrix.dare_of_tendsto`: the limit of the iterates from `0`, when it exists, is the least
  positive semidefinite solution of the algebraic Riccati equation.

## References

* Brian D. O. Anderson and John B. Moore, *Optimal Filtering*, Prentice-Hall, 1979: §4.4,
  pp. 78–80, monotonicity of the Riccati iterates from the zero initial condition and the limit
  solving the steady-state equation.
* Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  second edition, Springer, 1998: Lemma/Exercise 8.4.4.
-/

public section

noncomputable section

open Filter Topology

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  {A Q P P' : Matrix ι ι ℝ} {C : Matrix κ ι ℝ} {R : Matrix κ κ ℝ}

/-- The Riccati map is continuous at every `P` whose innovation covariance `C P Cᵀ + R` is
invertible, in particular at every positive semidefinite `P` when `R` is positive definite. -/
theorem continuousAt_riccatiMap (hS : IsUnit (innovationCov C R P)) :
    ContinuousAt (riccatiMap A C Q R) P := by
  rw [innovationCov_def] at hS
  have hinv : ContinuousAt (fun X => (C * X * Cᵀ + R)⁻¹) P := by
    refine ContinuousAt.comp (g := Inv.inv) ?_ ?_
    · refine continuousAt_matrix_inv _ ?_
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ ((isUnit_iff_isUnit_det _).mp hS).ne_zero
    · exact (show Continuous fun X : Matrix ι ι ℝ => C * X * Cᵀ + R by fun_prop).continuousAt
  have hF : Continuous fun Y : Matrix ι ι ℝ × Matrix κ κ ℝ =>
      A * (Y.1 - Y.1 * Cᵀ * Y.2 * C * Y.1) * Aᵀ + Q := by fun_prop
  have hcomp : riccatiMap A C Q R = (fun Y : Matrix ι ι ℝ × Matrix κ κ ℝ =>
      A * (Y.1 - Y.1 * Cᵀ * Y.2 * C * Y.1) * Aᵀ + Q) ∘
        fun X => (X, (C * X * Cᵀ + R)⁻¹) := by
    funext X
    simp [riccatiMap_def, timeUpdate_def, measurementUpdate_def, kalmanGain_def,
      innovationCov_def, Matrix.mul_assoc]
  rw [hcomp]
  exact hF.continuousAt.comp (continuousAt_id.prodMk hinv)

/-- The iterates of the Riccati map preserve positive semidefiniteness: if `P`, `Q` and `R` are
positive semidefinite, so is every `(riccatiMap A C Q R)^[j] P`. -/
theorem PosSemidef.riccatiMap_iterate (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (A : Matrix ι ι ℝ) (C : Matrix κ ι ℝ) (j : ℕ) :
    ((Matrix.riccatiMap A C Q R)^[j] P).PosSemidef := by
  induction j with
  | zero => exact hP
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.riccatiMap hQ hR A C

/-- **Monotonicity of the Riccati iterates.** If `Q` is positive semidefinite, `R` positive
definite, `P` positive semidefinite and `P' - P` positive semidefinite, then so is
`(riccatiMap A C Q R)^[j] P' - (riccatiMap A C Q R)^[j] P` for every `j`. -/
theorem riccatiMap_iterate_sub_posSemidef (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hP : P.PosSemidef) (hPP' : (P' - P).PosSemidef) (j : ℕ) :
    ((riccatiMap A C Q R)^[j] P' - (riccatiMap A C Q R)^[j] P).PosSemidef := by
  induction j with
  | zero => exact hPP'
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact riccatiMap_sub_posSemidef hR (hP.riccatiMap_iterate hQ hR.posSemidef A C j) ih

/-- **Value iteration from `0` is nondecreasing.** If `Q` is positive semidefinite and `R`
positive definite, the iterates `(riccatiMap A C Q R)^[j] 0` are nondecreasing in the Loewner
order. -/
theorem riccatiMap_iterate_zero_succ_sub_posSemidef (hQ : Q.PosSemidef) (hR : R.PosDef)
    (j : ℕ) : ((riccatiMap A C Q R)^[j + 1] 0 - (riccatiMap A C Q R)^[j] 0).PosSemidef := by
  rw [Function.iterate_succ_apply, riccatiMap_zero_right]
  exact riccatiMap_iterate_sub_posSemidef hQ hR PosSemidef.zero (by simpa using hQ) j

/-- Every positive semidefinite fixed point bounds all Riccati iterates from zero
in the Loewner order. -/
theorem sub_riccatiMap_iterate_zero_posSemidef_of_fixed (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hP : P.PosSemidef) (hp : riccatiMap A C Q R P = P) (j : ℕ) :
    (P - (riccatiMap A C Q R)^[j] 0).PosSemidef := by
  have hj := riccatiMap_iterate_sub_posSemidef (A := A) (C := C) hQ hR PosSemidef.zero
    (P' := P) (by simpa using hP) j
  rwa [Function.iterate_fixed hp] at hj

/-- If the Riccati map has a positive semidefinite fixed point, the iterates from zero
converge. Their limit need not be the given fixed point. -/
theorem exists_tendsto_riccatiMap_iterate_zero_of_fixed (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hP : P.PosSemidef) (hp : riccatiMap A C Q R P = P) :
    ∃ D, Tendsto (fun j => (riccatiMap A C Q R)^[j] 0) atTop (𝓝 D) := by
  refine exists_tendsto_of_posSemidef_succ_sub
    (V := fun j => (riccatiMap A C Q R)^[j] 0)
    (riccatiMap_iterate_zero_succ_sub_posSemidef hQ hR) fun x => ?_
  refine ⟨x ⬝ᵥ P *ᵥ x, ?_⟩
  rintro _ ⟨j, rfl⟩
  have hj := sub_riccatiMap_iterate_zero_posSemidef_of_fixed hQ hR hP hp j
  simpa only [star_trivial] using hj.dotProduct_mulVec_le_of_sub x

/-- If Riccati iteration from a positive semidefinite start converges, its limit is a
positive semidefinite solution of the discrete algebraic Riccati equation. -/
theorem posSemidef_and_riccatiMap_eq_of_tendsto_iterate {S : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hS : S.PosSemidef)
    (h : Tendsto (fun j => (riccatiMap A C Q R)^[j] S) atTop (𝓝 P)) :
    P.PosSemidef ∧ riccatiMap A C Q R P = P := by
  have hP : P.PosSemidef := isClosed_setOfPred_posSemidef.mem_of_tendsto h
    (Eventually.of_forall fun j => hS.riccatiMap_iterate hQ hR.posSemidef A C j)
  -- The shifted sequence tends both to `P` and, by continuity, to the image of `P`.
  have ht : Tendsto (fun j => (riccatiMap A C Q R)^[j + 1] S) atTop
      (𝓝 (riccatiMap A C Q R P)) := by
    simp_rw [Function.iterate_succ_apply']
    exact (continuousAt_riccatiMap (hP.posDef_innovationCov hR C).isUnit).tendsto.comp h
  exact ⟨hP, tendsto_nhds_unique ht ((tendsto_add_atTop_iff_nat 1).mpr h)⟩

/-- **The limit of value iteration solves the algebraic Riccati equation.** If `Q` is positive
semidefinite, `R` positive definite and the iterates `(riccatiMap A C Q R)^[j] 0` converge to `P`,
then `P` is positive semidefinite, solves `riccatiMap A C Q R P = P`, and lies below every positive
semidefinite solution `P'` in the Loewner order. -/
theorem dare_of_tendsto (hQ : Q.PosSemidef) (hR : R.PosDef)
    (h : Tendsto (fun j => (riccatiMap A C Q R)^[j] 0) atTop (𝓝 P)) :
    P.PosSemidef ∧ riccatiMap A C Q R P = P ∧
      ∀ P', P'.PosSemidef → riccatiMap A C Q R P' = P' → (P' - P).PosSemidef := by
  obtain ⟨hP, he⟩ := posSemidef_and_riccatiMap_eq_of_tendsto_iterate hQ hR PosSemidef.zero h
  refine ⟨hP, he, fun P' hP' hfix => ?_⟩
  -- Every iterate lies below the fixed point `P'`, and the set below `P'` is closed.
  exact (isClosed_setOfPred_posSemidef.preimage
    (continuous_const.sub continuous_id)).mem_of_tendsto h
      (Eventually.of_forall (sub_riccatiMap_iterate_zero_posSemidef_of_fixed hQ hR hP' hfix))

end Matrix
