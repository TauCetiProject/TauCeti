/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Control.Regulator
public import TauCeti.LinearAlgebra.Matrix.Control.ValueIteration
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# The infinite-horizon linear-quadratic regulator

A controller steers the time-invariant system `x (k + 1) = A x k + B u k` and pays at every time
`k` the stage cost `x kᵀ Q x k + u kᵀ R u k`, with `Q` positive semidefinite and `R` positive
definite. The infinite-horizon cost `TauCeti.lqrCostInf A B Q R x₀ u` is the sum of the stage
costs in `ℝ≥0∞`, and may be `∞`.

If the iterates `(riccatiMap Aᵀ Bᵀ Q R)^[j] 0` of the control Riccati map converge to `P`, then the
least infinite-horizon cost from `x₀` is `x₀ᵀ P x₀`, and an input attains it exactly when it is the
stationary feedback `u k = K x k` with `K = Matrix.lqrGain A B R P`. Convergence of the iterates is
the only hypothesis on `(A, B)`; stabilizability of `(A, B)` is the standard condition that
ensures it.

The lower bound holds because every input costs at least its cost over the first `j` steps, which
is at least `x₀ᵀ (riccatiMap Aᵀ Bᵀ Q R)^[j] 0 x₀` by the finite-horizon regulator
(`TauCeti.isLeast_lqCost`), and these values tend to `x₀ᵀ P x₀`. The limit `P` solves the algebraic
Riccati equation (`Matrix.dare_of_tendsto`), so the completion of the square telescopes with `P` at
every time (`TauCeti.lqrCost_eq_add_sum_of_riccatiMap_eq`): the cost over `j` steps plus
`x jᵀ P x j` is `x₀ᵀ P x₀` plus the deviations from the feedback, weighted by `R + Bᵀ P B`. For the
feedback the deviations vanish, which gives the upper bound; for an optimal input the cost from
time `j` on is at least `x jᵀ P x j`, which forces every deviation to vanish.

## Main definitions

* `TauCeti.lqrCostInf A B Q R x₀ u`: the infinite-horizon cost of the input `u` from `x₀`.

## Main results

* `TauCeti.lqrCost_eq_add_sum_of_riccatiMap_eq`: the finite-horizon cost with a solution of the
  algebraic Riccati equation as terminal weight, as a sum of squares.
* `TauCeti.isLeast_lqrCostInf`: the least infinite-horizon cost is `x₀ᵀ P x₀`.
* `TauCeti.lqrCostInf_eq_iff`: an input attains it exactly when it is the stationary feedback.

## References

* Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  second edition, Springer, 1998: Lemma/Exercise 8.4.4, and Theorem 41, the continuous-time
  analogue, whose proof this follows.
-/

public section

noncomputable section

open Finset Filter Topology Matrix
open scoped ENNReal

namespace TauCeti

variable {n m : Type*} [Fintype n] [Fintype m]

/-- The infinite-horizon cost of the input sequence `u` from the initial state `x₀`: the sum in
`ℝ≥0∞` of the stage costs `x kᵀ Q x k + u kᵀ R u k` along the state `x` of the time-invariant
system `x (k + 1) = A x k + B u k`, each sent to `ℝ≥0∞` by `ENNReal.ofReal`. -/
def lqrCostInf (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) : ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal (ltvState (fun _ => A) (fun _ => B) x₀ u k ⬝ᵥ
    Q *ᵥ ltvState (fun _ => A) (fun _ => B) x₀ u k + u k ⬝ᵥ R *ᵥ u k)

variable {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q P : Matrix n n ℝ} {R : Matrix m m ℝ}
  {x₀ : n → ℝ} {u : ℕ → m → ℝ}

theorem lqrCostInf_def : lqrCostInf A B Q R x₀ u =
    ∑' k, ENNReal.ofReal (ltvState (fun _ => A) (fun _ => B) x₀ u k ⬝ᵥ
      Q *ᵥ ltvState (fun _ => A) (fun _ => B) x₀ u k + u k ⬝ᵥ R *ᵥ u k) := (rfl)

/-- With positive semidefinite weights every stage cost is nonnegative. -/
private theorem stageCost_nonneg (hQ : Q.PosSemidef) (hR : R.PosSemidef) (x : n → ℝ)
    (v : m → ℝ) : 0 ≤ x ⬝ᵥ Q *ᵥ x + v ⬝ᵥ R *ᵥ v :=
  add_nonneg (by simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg x)
    (by simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg v)

/-- The infinite-horizon cost is the cost of the first `j` steps plus the infinite-horizon cost
from the state at time `j` of the input shifted by `j`. -/
theorem lqrCostInf_eq_sum_add_lqrCostInf (j : ℕ) : lqrCostInf A B Q R x₀ u =
    ∑ k ∈ range j, ENNReal.ofReal (ltvState (fun _ => A) (fun _ => B) x₀ u k ⬝ᵥ
      Q *ᵥ ltvState (fun _ => A) (fun _ => B) x₀ u k + u k ⬝ᵥ R *ᵥ u k) +
      lqrCostInf A B Q R (ltvState (fun _ => A) (fun _ => B) x₀ u j) (fun k => u (j + k)) := by
  rw [lqrCostInf_def, lqrCostInf_def, ← Summable.sum_add_tsum_nat_add' (k := j)
    CompleteLattice.summable]
  congr 1
  refine tsum_congr fun k => ?_
  rw [add_comm k j, ltvState_add]

/-- With positive semidefinite weights, the cost over a finite horizon with no terminal cost is
at most the infinite-horizon cost. -/
theorem ofReal_lqrCost_le_lqrCostInf (hQ : Q.PosSemidef) (hR : R.PosSemidef) (N : ℕ) :
    ENNReal.ofReal (lqrCost (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) 0 N x₀ u) ≤
      lqrCostInf A B Q R x₀ u := by
  rw [lqrCost_def, zero_mulVec, dotProduct_zero, add_zero,
    ENNReal.ofReal_sum_of_nonneg fun k _ => stageCost_nonneg hQ hR _ _]
  exact sum_le_tsum _

omit [Fintype m] in
private theorem posDef_add_transpose_mul_mul (hR : R.PosDef) (hP : P.PosSemidef) :
    (R + Bᵀ * P * B).PosDef :=
  hR.add_posSemidef (by simpa using hP.mul_mul_transpose_same Bᵀ)

variable [DecidableEq m]

/-- **The completion of the square for a stationary solution.** If `P`, `Q` and `R` are
symmetric, `P` solves the algebraic Riccati equation `riccatiMap Aᵀ Bᵀ Q R P = P` and
`M = R + Bᵀ P B` is invertible, then for constant coefficients and terminal weight `P` the cost of
every input `u` over the horizon `N` is `x₀ᵀ P x₀` plus the sum over `k < N` of
`(u k - K x k)ᵀ M (u k - K x k)`, where `K = lqrGain A B R P` and `x` is the state driven by
`u`. -/
theorem lqrCost_eq_add_sum_of_riccatiMap_eq (hP : P.IsSymm) (hQ : Q.IsSymm) (hR : R.IsSymm)
    (hfix : riccatiMap Aᵀ Bᵀ Q R P = P) (hM : IsUnit (R + Bᵀ * P * B)) (N : ℕ) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) :
    lqrCost (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) P N x₀ u = x₀ ⬝ᵥ P *ᵥ x₀ +
      ∑ k ∈ range N,
        (u k - lqrGain A B R P *ᵥ ltvState (fun _ => A) (fun _ => B) x₀ u k) ⬝ᵥ
          (R + Bᵀ * P * B) *ᵥ
            (u k - lqrGain A B R P *ᵥ ltvState (fun _ => A) (fun _ => B) x₀ u k) := by
  have hV : ∀ k, valueMatrix (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) P N k = P :=
    fun k => by rw [valueMatrix_const, Function.iterate_fixed hfix]
  have := lqrCost_eq_add_sum (A := fun _ => A) (B := fun _ => B) hP
    (fun _ _ => hQ) (fun _ _ => hR) (fun k _ => by rw [hV]; exact hM) x₀ u
  simp only [hV] at this
  exact this

section Limit

variable (hQ : Q.PosSemidef) (hR : R.PosDef)
  (h : Tendsto (fun j => (riccatiMap Aᵀ Bᵀ Q R)^[j] 0) atTop (𝓝 P))
include hQ hR h

/-- If the iterates of the control Riccati map from `0` converge to `P`, every input costs at
least `x₀ᵀ P x₀`. -/
theorem ofReal_le_lqrCostInf (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    ENNReal.ofReal (x₀ ⬝ᵥ P *ᵥ x₀) ≤ lqrCostInf A B Q R x₀ u := by
  have hlim : Tendsto (fun j => ENNReal.ofReal (x₀ ⬝ᵥ (riccatiMap Aᵀ Bᵀ Q R)^[j] 0 *ᵥ x₀)) atTop
      (𝓝 (ENNReal.ofReal (x₀ ⬝ᵥ P *ᵥ x₀))) :=
    (ENNReal.continuous_ofReal.comp (continuous_const.dotProduct
      (continuous_id.matrix_mulVec continuous_const))).continuousAt.tendsto.comp h
  refine le_of_tendsto' hlim fun j => le_trans (ENNReal.ofReal_le_ofReal ?_)
    (ofReal_lqrCost_le_lqrCostInf hQ hR.posSemidef j)
  have hM : ∀ k < j, (R + Bᵀ * valueMatrix (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) 0
      j (k + 1) * B).PosDef := fun _ hk =>
    posDef_add_transpose_mul_valueMatrix_mul (A := fun _ => A) (B := fun _ => B) (Q := fun _ => Q)
      (R := fun _ => R) PosSemidef.zero (fun _ _ => hQ) (fun _ _ => hR) hk
  have := (isLeast_lqCost isHermitian_zero (fun _ _ => hQ.isHermitian) hM x₀).2 ⟨u, rfl⟩
  rwa [valueMatrix_const, Nat.sub_zero] at this

/-- If the iterates of the control Riccati map from `0` converge to `P`, the stationary feedback
`u k = K x k`, with `K = lqrGain A B R P`, costs at most `x₀ᵀ P x₀`. -/
private theorem lqrCostInf_le_of_forall_eq
    (hu : ∀ k, u k = lqrGain A B R P *ᵥ ltvState (fun _ => A) (fun _ => B) x₀ u k) :
    lqrCostInf A B Q R x₀ u ≤ ENNReal.ofReal (x₀ ⬝ᵥ P *ᵥ x₀) := by
  have hP := (dare_of_tendsto hQ hR h).1
  have hfix := (dare_of_tendsto hQ hR h).2.1
  have hM : (R + Bᵀ * P * B).PosDef := posDef_add_transpose_mul_mul hR hP
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  have hN := lqrCost_eq_add_sum_of_riccatiMap_eq hP.isHermitian.isSymm hQ.isHermitian.isSymm
    hR.isHermitian.isSymm hfix hM.isUnit N x₀ u
  simp only [← hu, sub_self, zero_dotProduct, sum_const_zero, add_zero, lqrCost_def] at hN
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => stageCost_nonneg hQ hR.posSemidef _ _]
  refine ENNReal.ofReal_le_ofReal ?_
  have := hP.dotProduct_mulVec_nonneg (ltvState (fun _ => A) (fun _ => B) x₀ u N)
  simp only [star_trivial] at this
  linarith

/-- **The infinite-horizon regulator: an input is optimal exactly when it is the stationary
feedback.** If `Q` is positive semidefinite, `R` positive definite and the iterates
`(riccatiMap Aᵀ Bᵀ Q R)^[j] 0` converge to `P`, an input sequence `u` attains the
infinite-horizon cost `x₀ᵀ P x₀` exactly when `u k = K x k` for every `k`, where
`K = lqrGain A B R P` and `x` is the state driven by `u`. -/
theorem lqrCostInf_eq_iff (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    lqrCostInf A B Q R x₀ u = ENNReal.ofReal (x₀ ⬝ᵥ P *ᵥ x₀) ↔
      ∀ k, u k = lqrGain A B R P *ᵥ ltvState (fun _ => A) (fun _ => B) x₀ u k := by
  refine ⟨fun hopt k => ?_, fun hu =>
    le_antisymm (lqrCostInf_le_of_forall_eq hQ hR h hu) (ofReal_le_lqrCostInf hQ hR h x₀ u)⟩
  have hP := (dare_of_tendsto hQ hR h).1
  have hfix := (dare_of_tendsto hQ hR h).2.1
  have hM : (R + Bᵀ * P * B).PosDef := posDef_add_transpose_mul_mul hR hP
  set x := ltvState (fun _ => A) (fun _ => B) x₀ u
  set K := lqrGain A B R P
  set d := fun i => (u i - K *ᵥ x i) ⬝ᵥ (R + Bᵀ * P * B) *ᵥ (u i - K *ᵥ x i)
  have hd : ∀ i, 0 ≤ d i := fun i => by
    simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg _
  have hstage : ∀ i, 0 ≤ x i ⬝ᵥ Q *ᵥ x i + u i ⬝ᵥ R *ᵥ u i := fun i =>
    stageCost_nonneg hQ hR.posSemidef _ _
  have hxP : ∀ y : n → ℝ, 0 ≤ y ⬝ᵥ P *ᵥ y := fun y => by
    simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg y
  -- The cost of the first `k + 1` steps plus the least cost from `x (k + 1)` is at most the
  -- optimal cost; by the telescoped identity this bounds the deviations from the feedback.
  have hle : ENNReal.ofReal (x₀ ⬝ᵥ P *ᵥ x₀ + ∑ i ∈ range (k + 1), d i) ≤
      ENNReal.ofReal (x₀ ⬝ᵥ P *ᵥ x₀) := by
    rw [← hopt, lqrCostInf_eq_sum_add_lqrCostInf (k + 1), ← lqrCost_eq_add_sum_of_riccatiMap_eq
      hP.isHermitian.isSymm hQ.isHermitian.isSymm hR.isHermitian.isSymm hfix hM.isUnit,
      lqrCost_def, ENNReal.ofReal_add (sum_nonneg fun i _ => hstage i) (hxP _),
      ENNReal.ofReal_sum_of_nonneg fun i _ => hstage i]
    exact add_le_add le_rfl (ofReal_le_lqrCostInf hQ hR h _ _)
  rw [ENNReal.ofReal_le_ofReal_iff (hxP x₀), add_le_iff_nonpos_right] at hle
  have hdk : d k = 0 := (sum_eq_zero_iff_of_nonneg fun i _ => hd i).1
    (le_antisymm hle (sum_nonneg fun i _ => hd i)) k (self_mem_range_succ k)
  exact sub_eq_zero.1 (hM.dotProduct_mulVec_eq_zero_iff.1 (by rwa [star_trivial]))

/-- **The infinite-horizon regulator: the least cost.** If `Q` is positive semidefinite, `R`
positive definite and the iterates `(riccatiMap Aᵀ Bᵀ Q R)^[j] 0` converge to `P`, the least
infinite-horizon cost from `x₀` over all input sequences is `x₀ᵀ P x₀`. -/
theorem isLeast_lqrCostInf (x₀ : n → ℝ) :
    IsLeast (Set.range (lqrCostInf A B Q R x₀)) (ENNReal.ofReal (x₀ ⬝ᵥ P *ᵥ x₀)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨u, hu⟩ := exists_forall_eq_mulVec_ltvState (fun _ => A) (fun _ => B)
      (fun _ => lqrGain A B R P) x₀
    exact ⟨u, (lqrCostInf_eq_iff hQ hR h x₀ u).2 hu⟩
  · rintro _ ⟨u, rfl⟩
    exact ofReal_le_lqrCostInf hQ hR h x₀ u

end Limit

end TauCeti
