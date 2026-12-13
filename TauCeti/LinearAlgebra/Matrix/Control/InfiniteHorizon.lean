/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Control.Regulator
public import TauCeti.LinearAlgebra.Matrix.Control.ValueIteration
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.GelfandRadius
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.LinearAlgebra.Matrix.Symmetric
import TauCeti.Topology.Instances.Matrix

/-!
# The infinite-horizon linear-quadratic regulator

A controller steers the time-invariant system `x (k + 1) = A x k + B u k` and pays at every time
`k` the stage cost `x kᵀ Q x k + u kᵀ R u k`, with `Q` positive semidefinite and `R` positive
definite. The infinite-horizon cost `TauCeti.lqrCostInf A B Q R x₀ u` is the sum of the stage
costs in `ℝ≥0∞`, and may be `∞`.

If the iterates `(riccatiMap Aᵀ Bᵀ Q R)^[j] 0` of the control Riccati map converge to `P`, then the
least infinite-horizon cost from `x₀` is `x₀ᵀ P x₀`, and an input attains it exactly when it is the
stationary feedback `u k = K x k` with `K = Matrix.lqrGain A B R P`. Convergence of the iterates is
equivalent to the existence of some finite-cost input from each initial state. Indeed, these
inputs bound the increasing finite-horizon values, and polarization recovers the limits of the
matrix entries. A stabilizing feedback supplies such inputs by geometric decay.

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

* `IsTopologicallyNilpotent.summable_norm_ltvState`: the norms of the states under stabilizing
  feedback form a summable sequence.
* `IsTopologicallyNilpotent.lqrCostInf_ne_top`: stabilizing feedback has finite cost.
* `Matrix.PosSemidef.exists_tendsto_riccatiMap_iterate_zero_iff`: the finite-cost criterion for
  convergence.
* `Matrix.PosSemidef.exists_tendsto_riccatiMap_iterate_zero`: stabilizability implies
  convergence.
* `TauCeti.isLeast_lqrCostInf`: the least infinite-horizon cost is `x₀ᵀ P x₀`.
* `TauCeti.lqrCostInf_eq_iff`: an input attains it exactly when it is the stationary feedback.

## References

* B. D. O. Anderson and J. B. Moore, *Optimal Filtering*, Prentice-Hall, 1979, §4.4,
  pp. 78–80. The stabilizing-feedback bound is dual to their use of a stable suboptimal
  filter to bound the optimal error covariance.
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

open scoped Matrix.Norms.Operator in
/-- Under stabilizing feedback, the norms of the states form a summable sequence. -/
theorem _root_.IsTopologicallyNilpotent.summable_norm_ltvState {𝕜 : Type*}
    [SeminormedCommRing 𝕜] [DecidableEq n] {A : Matrix n n 𝕜} {B : Matrix n m 𝕜}
    {F : Matrix m n 𝕜} {x₀ : n → 𝕜} {u : ℕ → m → 𝕜}
    (hF : IsTopologicallyNilpotent (A + B * F))
    (hu : ∀ k, u k = F *ᵥ ltvState (fun _ => A) (fun _ => B) x₀ u k) :
    Summable (fun k => ‖ltvState (fun _ => A) (fun _ => B) x₀ u k‖) := by
  have hx (k : ℕ) :
      ltvState (fun _ => A) (fun _ => B) x₀ u k = (A + B * F) ^ k *ᵥ x₀ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ltvState_succ, hu k, pow_succ', ← mulVec_mulVec, ← ih, add_mulVec, ← mulVec_mulVec]
  obtain ⟨r, hr, hr'⟩ := exists_between (isTopologicallyNilpotent_iff_gelfandRadius_lt_one.mp hF)
  obtain ⟨C, -, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (A + B * F) hr
  have hs := summable_geometric_of_lt_one ((gelfandRadius_nonneg _).trans hr.le) hr'
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ ((hs.mul_left C).mul_right ‖x₀‖)
  intro k
  rw [hx k]
  exact (linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _))

open scoped Matrix.Norms.Operator in
/-- Stabilizing feedback gives finite cost from every state, with no sign conditions on the
weights. -/
theorem _root_.IsTopologicallyNilpotent.lqrCostInf_ne_top [DecidableEq n] {F : Matrix m n ℝ}
    (hF : IsTopologicallyNilpotent (A + B * F))
    (hu : ∀ k, u k = F *ᵥ ltvState (fun _ => A) (fun _ => B) x₀ u k) :
    lqrCostInf A B Q R x₀ u ≠ ∞ := by
  let x := ltvState (fun _ => A) (fun _ => B) x₀ u
  let M := Q + Fᵀ * R * F
  have hx : Summable (fun k => ‖x k‖) := hF.summable_norm_ltvState hu
  have hs : Summable (fun k => x k ⬝ᵥ M *ᵥ x k) := by
    unfold dotProduct
    refine summable_sum (f := fun i k => x k i * (M *ᵥ x k) i) fun i _ => ?_
    have h₁ : Summable (fun k => ‖x k i‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_le_pi_norm _ _) hx
    have h₂ : Summable (fun k => ‖(M *ᵥ x k) i‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun _ => (norm_le_pi_norm _ _).trans (linfty_opNorm_mulVec _ _)) (hx.mul_left ‖M‖)
    exact h₁.mul_tendsto_const h₂.of_norm.tendsto_cofinite_zero
  rw [lqrCostInf_def]
  refine Summable.tsum_ofReal_ne_top (hs.congr fun k => ?_)
  unfold M
  rw [hu k, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec (x k) Fᵀ, ← mulVec_transpose, transpose_transpose]

variable [DecidableEq m]

/-- The optimal cost over `j` steps with zero terminal cost bounds every infinite-horizon
cost from below, even when the value iterates do not converge. -/
theorem _root_.Matrix.PosSemidef.ofReal_riccatiMap_iterate_zero_le_lqrCostInf
    (hQ : Q.PosSemidef) (hR : R.PosDef)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) (j : ℕ) :
    ENNReal.ofReal (x₀ ⬝ᵥ (riccatiMap Aᵀ Bᵀ Q R)^[j] 0 *ᵥ x₀) ≤ lqrCostInf A B Q R x₀ u := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (ofReal_lqrCost_le_lqrCostInf hQ hR.posSemidef j)
  have hM : ∀ k < j, (R + Bᵀ * valueMatrix (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) 0
      j (k + 1) * B).PosDef := fun _ hk =>
    posDef_add_transpose_mul_valueMatrix_mul (A := fun _ => A) (B := fun _ => B) (Q := fun _ => Q)
      (R := fun _ => R) PosSemidef.zero (fun _ _ => hQ) (fun _ _ => hR) hk
  have := (isLeast_lqCost isHermitian_zero (fun _ _ => hQ.isHermitian) hM x₀).2 ⟨u, rfl⟩
  rwa [valueMatrix_const, Nat.sub_zero] at this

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
  exact le_of_tendsto' hlim (hQ.ofReal_riccatiMap_iterate_zero_le_lqrCostInf hR x₀ u)

/-- If the iterates of the control Riccati map from `0` converge to `P`, then `P` is a positive
semidefinite solution of the algebraic Riccati equation and `R + Bᵀ P B` is positive definite. -/
private theorem dare_and_posDef_of_tendsto :
    P.PosSemidef ∧ riccatiMap Aᵀ Bᵀ Q R P = P ∧ (R + Bᵀ * P * B).PosDef := by
  obtain ⟨hP, hfix, -⟩ := dare_of_tendsto hQ hR h
  exact ⟨hP, hfix, by simpa [innovationCov_def, add_comm] using hP.posDef_innovationCov hR Bᵀ⟩

/-- If the iterates of the control Riccati map from `0` converge to `P`, the stationary feedback
`u k = K x k`, with `K = lqrGain A B R P`, costs at most `x₀ᵀ P x₀`. -/
private theorem lqrCostInf_le_of_forall_eq
    (hu : ∀ k, u k = lqrGain A B R P *ᵥ ltvState (fun _ => A) (fun _ => B) x₀ u k) :
    lqrCostInf A B Q R x₀ u ≤ ENNReal.ofReal (x₀ ⬝ᵥ P *ᵥ x₀) := by
  obtain ⟨hP, hfix, hM⟩ := dare_and_posDef_of_tendsto hQ hR h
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
  obtain ⟨hP, hfix, hM⟩ := dare_and_posDef_of_tendsto hQ hR h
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

/-- Value iteration from zero converges if and only if every initial state admits an input
of finite total cost. The input may depend on the state and need not come from feedback. -/
theorem _root_.Matrix.PosSemidef.exists_tendsto_riccatiMap_iterate_zero_iff
    (hQ : Q.PosSemidef) (hR : R.PosDef) :
    (∃ P, Tendsto (fun j => (riccatiMap Aᵀ Bᵀ Q R)^[j] 0) atTop (𝓝 P)) ↔
      ∀ x₀, ∃ u, lqrCostInf A B Q R x₀ u ≠ ∞ := by
  classical
  constructor
  · rintro ⟨P, h⟩ x
    obtain ⟨u, hu⟩ := (isLeast_lqrCostInf hQ hR h x).1
    exact ⟨u, hu ▸ ENNReal.ofReal_ne_top⟩
  intro h
  let V := fun j => (riccatiMap Aᵀ Bᵀ Q R)^[j] 0
  have hex (x : n → ℝ) : ∃ c, Tendsto (fun j => x ⬝ᵥ V j *ᵥ x) atTop (𝓝 c) := by
    have hm : Monotone (fun j => x ⬝ᵥ V j *ᵥ x) := by
      refine monotone_nat_of_le_succ fun j => ?_
      have hj : (V (j + 1) - V j).PosSemidef :=
        riccatiMap_iterate_zero_succ_sub_posSemidef hQ hR j
      simpa only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] using
        hj.dotProduct_mulVec_nonneg x
    obtain ⟨u, hu⟩ := h x
    refine ⟨_, tendsto_atTop_ciSup hm ⟨(lqrCostInf A B Q R x u).toReal, ?_⟩⟩
    rintro _ ⟨j, rfl⟩
    exact (ENNReal.ofReal_le_iff_le_toReal hu).mp
      (hQ.ofReal_riccatiMap_iterate_zero_le_lqrCostInf hR x u j)
  choose c hc using hex
  -- Polarization recovers the entry at (i, j) from three scalar limits.
  let e (i : n) : n → ℝ := Pi.single i 1
  refine ⟨Matrix.of fun i j => (c (e i + e j) - (c (e i) + c (e j))) / 2,
    Matrix.tendsto_iff_tendsto_apply.mpr fun i j => ?_⟩
  refine (((hc (e i + e j)).sub ((hc (e i)).add (hc (e j)))).div_const 2).congr'
    (Eventually.of_forall fun k => ?_)
  have hk : (V k).PosSemidef := PosSemidef.zero.riccatiMap_iterate hQ hR.posSemidef Aᵀ Bᵀ k
  dsimp only
  rw [hk.isHermitian.isSymm.add_dotProduct_mulVec_add, add_sub_cancel_left]
  simp only [e, mulVec_single_one, single_dotProduct, one_mul, col_apply, V]
  ring

/-- **Convergence of value iteration under stabilizability.** It suffices to have one
feedback gain for which the powers of the closed-loop state matrix tend to zero. -/
theorem _root_.Matrix.PosSemidef.exists_tendsto_riccatiMap_iterate_zero [DecidableEq n]
    (hQ : Q.PosSemidef) (hR : R.PosDef) {F : Matrix m n ℝ}
    (hF : IsTopologicallyNilpotent (A + B * F)) :
    ∃ P, Tendsto (fun j => (riccatiMap Aᵀ Bᵀ Q R)^[j] 0) atTop (𝓝 P) := by
  refine (hQ.exists_tendsto_riccatiMap_iterate_zero_iff hR).mpr fun x₀ => ?_
  obtain ⟨u, hu⟩ := exists_forall_eq_mulVec_ltvState (fun _ => A) (fun _ => B) (fun _ => F) x₀
  exact ⟨u, hF.lqrCostInf_ne_top hu⟩

end TauCeti
