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

/-!
# Convergence to equilibrium for a finite continuous-time Markov chain

Let `Q` be a Q-matrix on a finite state space and write `P(t) = exp (t • Q)`. Suppose some
state is reachable from every state. If a signed row `w` and a stationary row `π` (`π ᵥ* Q = 0`)
have the same total mass, then `w ᵥ* P(t)` tends to `π` as time tends to infinity
(`Matrix.IsQMatrix.tendsto_vecMul_exp_smul_of_exists_forall_leadsTo`).

The column of `P(1)` for the common state has a positive minimum `c`. For any row of sum zero,
this common mass cancels, so each unit of time contracts its ℓ¹ norm by a factor of at most
`1 - c` (`Matrix.IsQMatrix.sum_abs_vecMul_exp_smul_le_pow_mul`). Since `P(t)` fixes `π`, applying
the bound to `w - π` gives the same decay for the ℓ¹ distance from `w ᵥ* P(t)` to `π`.

If `Q` is irreducible, every state can reach `i`. Taking `w` to be the unit row at `i` and
`π` to have sum one gives entrywise convergence of row `i` of `P(t)` to `π`
(`Matrix.IsQMatrix.tendsto_exp_smul_apply`).

## References

* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, second edition, 2017,
  Theorem 20.1 and Remark 20.2, p. 282.
* F. P. Kelly, *Reversibility and Stochastic Networks*, 1979, Section 1.1, p. 3.
-/

public section

open Filter Finset NormedSpace Topology

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {Q : Matrix n n ℝ}

/-- Let `c` be a lower bound for column `l` of the time-one transition matrix of a Q-matrix
`Q`. For a signed row `v` of sum zero and a natural number `m`, the ℓ¹ norm of
`v ᵥ* exp (t • Q)` is at most `(1 - c) ^ m` times that of `v` at every real time `t ≥ m`. -/
theorem IsQMatrix.sum_abs_vecMul_exp_smul_le_pow_mul (hQ : Q.IsQMatrix)
    {v : n → ℝ} (hv : ∑ i, v i = 0) {l : n} {c : ℝ} (hc : ∀ i, c ≤ exp ((1 : ℝ) • Q) i l)
    {m : ℕ} {t : ℝ} (ht : (m : ℝ) ≤ t) :
    ∑ j, |(v ᵥ* exp (t • Q)) j| ≤ (1 - c) ^ m * ∑ i, |v i| := by
  induction m generalizing t with
  | zero =>
    rw [Nat.cast_zero] at ht
    have hP := hQ.exp_smul_mem_rowStochastic ht
    simpa only [pow_zero, one_mul, vecMul_apply_eq_sum, sub_zero] using
      TauCeti.sum_abs_sum_mul_le (β := fun i j ↦ exp (t • Q) i j) (δ := fun _ ↦ 0) hv
        (fun _ _ _ _ ↦ nonneg_of_mem_rowStochastic hP)
        (fun i _ ↦ sum_row_of_mem_rowStochastic hP i) (sum_const_zero (s := univ))
  | succ m ih =>
    rw [Nat.cast_succ, ← le_sub_iff_add_le] at ht
    have hs := hQ.exp_smul_mem_rowStochastic ((Nat.cast_nonneg m).trans ht)
    have hz : ∑ i, (v ᵥ* exp ((t - 1) • Q)) i = 0 := by
      simpa only [mulVec_transpose, hv] using sum_mulVec_of_mem_colStochastic (x := v)
        (transpose_mem_colStochastic_iff_mem_rowStochastic.mpr hs)
    have hP := hQ.exp_smul_mem_rowStochastic zero_le_one
    have hc' : 0 ≤ 1 - c := sub_nonneg.mpr ((hc l).trans (le_one_of_mem_rowStochastic hP))
    -- Split off the last unit of time using the exponential addition law.
    have he : exp (t • Q) = exp ((t - 1) • Q) * exp ((1 : ℝ) • Q) := by
      simpa only [linftyOpTopologicalSpace_eq, sub_add_cancel] using
        (open scoped Matrix.Norms.Operator in exp_add_smul Q (t - 1) 1)
    rw [he, ← vecMul_vecMul, pow_succ', mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih ht) hc')
    simp only [vecMul_apply_eq_sum _ (exp ((1 : ℝ) • Q))]
    -- The common part of the rows has mass c concentrated at l.
    refine TauCeti.sum_abs_sum_mul_le hz ?_ (fun i _ ↦ sum_row_of_mem_rowStochastic hP i)
      (Fintype.sum_ite_eq' l fun _ ↦ c)
    intro i _ j _
    split
    · subst j
      exact hc i
    · exact nonneg_of_mem_rowStochastic hP

/-- Suppose every state of a Q-matrix `Q` can reach a common state. If a signed row `w` and
a stationary row `π` have the same total mass, then `w ᵥ* exp (t • Q)` tends to `π` as
`t` tends to infinity. Neither row is assumed nonnegative. -/
theorem IsQMatrix.tendsto_vecMul_exp_smul_of_exists_forall_leadsTo (hQ : Q.IsQMatrix)
    (hc : ∃ l, ∀ k, Q.LeadsTo k l) {π w : n → ℝ}
    (hπQ : π ᵥ* Q = 0) (hmass : ∑ i, w i = ∑ k, π k) :
    Tendsto (fun t : ℝ ↦ w ᵥ* exp (t • Q)) atTop (𝓝 π) := by
  obtain ⟨l, hl⟩ := hc
  have : Nonempty n := ⟨l⟩
  obtain ⟨i, hi⟩ := Finite.exists_min fun k ↦ exp ((1 : ℝ) • Q) k l
  have hpos := (hQ.isMetzler.exp_smul_apply_pos_iff one_pos i l).mpr (hl i)
  have hP := hQ.exp_smul_mem_rowStochastic zero_le_one
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr (le_one_of_mem_rowStochastic hP)) (sub_lt_self 1 hpos)
  have hz : ∑ k, (w - π) k = 0 := by
    simp only [Pi.sub_apply, sum_sub_distrib, hmass, sub_self]
  have hlim := hpow.mul_const (∑ k, |(w - π) k|)
  rw [zero_mul] at hlim
  refine tendsto_pi_nhds.mpr fun j ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := (hlim.eventually_lt_const hε).exists
  refine ⟨m, fun t ht ↦ ?_⟩
  have h := (hQ.sum_abs_vecMul_exp_smul_le_pow_mul hz hi ht).trans_lt hm
  rw [sub_vecMul, vecMul_exp_smul_eq_self_of_vecMul_eq_zero hπQ] at h
  rw [Real.dist_eq, ← Pi.sub_apply]
  exact (single_le_sum (fun _ _ ↦ abs_nonneg _) (mem_univ j)).trans_lt h

/-- **Convergence to equilibrium.** For an irreducible Q-matrix `Q` and a stationary row vector
`π` of sum one, the transition probability from `i` to `j` tends to `π j` as time tends to
infinity. Neither aperiodicity nor a sign condition on `π` is required. -/
theorem IsQMatrix.tendsto_exp_smul_apply (hQ : Q.IsQMatrix) (hirr : Q.IsIrreducibleGenerator)
    {π : n → ℝ} (hπ : ∑ k, π k = 1) (hπQ : π ᵥ* Q = 0) (i j : n) :
    Tendsto (fun t : ℝ ↦ exp (t • Q) i j) atTop (𝓝 (π j)) := by
  have h := hQ.tendsto_vecMul_exp_smul_of_exists_forall_leadsTo (w := Pi.single i 1)
    ⟨i, fun k ↦ isIrreducibleGenerator_iff.mp hirr k i⟩ hπQ
    ((Fintype.sum_pi_single' i 1).trans hπ.symm)
  simpa only [single_one_vecMul, row_apply] using tendsto_pi_nhds.mp h j

end Matrix
