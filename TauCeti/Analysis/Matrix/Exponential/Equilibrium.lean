/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Exponential.Metzler
import TauCeti.Algebra.Order.BigOperators.Sum.CommonLowerBound
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Topology.Order.Monotone.Convergence

/-!
# Convergence to equilibrium for a finite continuous-time Markov chain

Let `Q` be an irreducible Q-matrix on a finite state space and let `π` be a row vector with
`π ᵥ* Q = 0` and `∑ k, π k = 1`. As real time tends to infinity, each row of
`P(t) = exp (t • Q)` tends entrywise to `π` (`Matrix.IsQMatrix.tendsto_exp_smul_apply`).

Every `P(t)` fixes `π` (`Matrix.vecMul_exp_smul_eq_self_of_vecMul_eq_zero`). For `t ≥ 0`,
the ℓ¹ distance from a row of `P(t)` to `π` is nonincreasing by `TauCeti.sum_abs_sum_mul_le`.
Each column of `P(1)` has a strictly positive minimum by
`Matrix.IsIrreducibleGenerator.exp_smul_apply_pos`. Using these minima as common lower bounds
in the same estimate gives a contraction factor strictly less than one for each unit of time.
The limit of the distance must therefore vanish.

## References

* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, second edition, 2017,
  Theorem 20.1 and Remark 20.2, p. 282.
* F. P. Kelly, *Reversibility and Stochastic Networks*, 1979, Section 1.1, p. 3.
-/

public section

open Filter Finset NormedSpace Topology

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {Q : Matrix n n ℝ}

/-- **Convergence to equilibrium.** For an irreducible Q-matrix `Q` and a stationary row vector
`π` of sum one, the transition probability from `i` to `j` tends to `π j` as time tends to
infinity. Neither aperiodicity nor a sign condition on `π` is required. -/
theorem IsQMatrix.tendsto_exp_smul_apply (hQ : Q.IsQMatrix) (hirr : Q.IsIrreducibleGenerator)
    {π : n → ℝ} (hπ : ∑ k, π k = 1) (hπQ : π ᵥ* Q = 0) (i j : n) :
    Tendsto (fun t : ℝ ↦ exp (t • Q) i j) atTop (𝓝 (π j)) := by
  let rowDiff (s : ℝ) := exp (s • Q) i - π
  have rowDiff_apply (s : ℝ) (k : n) : rowDiff s k = exp (s • Q) i k - π k :=
    Pi.sub_apply _ _ _
  let d (s : ℝ) := ∑ k, |rowDiff s k|
  have hd (s : ℝ) : 0 ≤ d s := sum_nonneg fun _ _ ↦ abs_nonneg _
  -- The row difference has mass zero, so any common part of the rows of P(t) cancels.
  have step (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (δ : n → ℝ)
      (hδ : ∀ k l, δ l ≤ exp (t • Q) k l) :
      d (s + t) ≤ (1 - ∑ l, δ l) * d s := by
    have hz : ∑ k, rowDiff s k = 0 := by
      simp only [rowDiff_apply, sum_sub_distrib, hπ,
        sum_row_of_mem_rowStochastic (hQ.exp_smul_mem_rowStochastic hs), sub_self]
    have he : rowDiff (s + t) = rowDiff s ᵥ* exp (t • Q) := by
      simp only [rowDiff, sub_vecMul, vecMul_exp_smul_eq_self_of_vecMul_eq_zero hπQ,
        ← mul_apply_eq_vecMul]
      -- The operator norm makes the matrix algebra a Banach algebra for the addition law.
      exact congrArg (fun M : Matrix n n ℝ ↦ M i - π)
        (open scoped Matrix.Norms.Operator in exp_add_smul Q s t)
    simp only [d, he, vecMul_apply_eq_sum]
    exact TauCeti.sum_abs_sum_mul_le hz (fun k _ l _ ↦ hδ k l)
      (fun k _ ↦ sum_row_of_mem_rowStochastic (hQ.exp_smul_mem_rowStochastic ht) k) rfl
  have anti : AntitoneOn d (Set.Ici 0) := by
    intro s hs t _ hst
    have ht := hQ.exp_smul_mem_rowStochastic (sub_nonneg.mpr hst)
    simpa only [add_sub_cancel, sum_const_zero, sub_zero, one_mul] using
      step s (t - s) (Set.mem_Ici.mp hs) (sub_nonneg.mpr hst) (fun _ ↦ 0)
        (fun _ _ ↦ nonneg_of_mem_rowStochastic ht)
  obtain ⟨L, hL⟩ : ∃ L, Tendsto d atTop (𝓝 L) :=
    ⟨_, TauCeti.tendsto_atTop_ciInf_of_antitoneOn_Ici anti
      (bddBelow_def.mpr ⟨0, Set.forall_mem_image.mpr fun s _ ↦ hd s⟩)⟩
  -- Passing to the limit in the unit-time contraction gives L ≤ (1 - ∑ l, δ l) * L.
  have : Nonempty n := ⟨i⟩
  let δ (l : n) := ⨅ k, exp ((1 : ℝ) • Q) k l
  have hδ : 0 < ∑ l, δ l := sum_pos (fun l _ ↦ Finite.lt_ciInf_iff.mpr fun k ↦
    hirr.exp_smul_apply_pos hQ.isMetzler one_pos k l) univ_nonempty
  have hle : L ≤ (1 - ∑ l, δ l) * L :=
    le_of_tendsto_of_tendsto (hL.comp (tendsto_atTop_add_const_right _ 1 tendsto_id))
      (hL.const_mul _) ((eventually_ge_atTop 0).mono fun s hs ↦ by
        rw [Function.comp_apply, id_eq]
        exact step s 1 hs zero_le_one δ fun k _ ↦ Finite.ciInf_le _ k)
  have hzero : L = 0 := le_antisymm
    (not_lt.mp fun h ↦ (mul_lt_of_lt_one_left h (sub_lt_self _ hδ)).not_ge hle)
    (ge_of_tendsto hL (Eventually.of_forall hd))
  subst L
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) (fun s ↦ ?_) hL)
  simpa only [Real.dist_eq, d, rowDiff_apply] using
    single_le_sum (f := fun k ↦ |rowDiff s k|) (fun _ _ ↦ abs_nonneg _) (mem_univ j)

end Matrix
