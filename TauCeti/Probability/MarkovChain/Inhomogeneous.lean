/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Composition.Inhomogeneous
public import TauCeti.Probability.MarkovChain.Mixing
import TauCeti.Analysis.SpecificLimits.Averaging

/-!
# Weak ergodicity of time-inhomogeneous Markov chains

A time-inhomogeneous Markov chain on a finite state space, with transition `P k` from time `k`
to time `k + 1`, is *weakly ergodic* (`TauCeti.IsWeaklyErgodic`) if it forgets its initial
state from every starting time: for every `m`, the Dobrushin coefficient of the transition
kernel `TauCeti.inhomProd P m n` from time `m` to time `m + n` tends to `0` as `n → ∞`. The
Dobrushin coefficient is the largest normalized total variation distance between two rows, so
this says that the laws at time `m + n` of two copies of the chain started at time `m` from any
two states become indistinguishable.

The coefficient of an interval is at most the product of the coefficients of consecutive
subintervals, and it is nonincreasing in the length of the interval. The **block criterion**
`TauCeti.isWeaklyErgodic_iff_exists_strictMono` characterizes weak ergodicity of a chain of
Markov kernels: it holds exactly when the time axis can be cut, at the times of a strictly
increasing sequence `k`, into consecutive blocks whose coefficients `δ_j` satisfy
`∑ j, (1 - δ_j) = ∞`. Weak ergodicity can thus be checked on blocks along which the chain
contracts, even when no single transition contracts.

## Main declarations

* `TauCeti.dobrushinCoeff_inhomProd_add_le`: submultiplicativity over consecutive intervals.
* `TauCeti.dobrushinCoeff_inhomProd_antitone`: the coefficient is nonincreasing in the length.
* `TauCeti.IsWeaklyErgodic`: weak ergodicity of a sequence of transition kernels.
* `TauCeti.isWeaklyErgodic_iff`: the unfolding lemma for `TauCeti.IsWeaklyErgodic`.
* `TauCeti.isWeaklyErgodic_const_iff`: a homogeneous chain is weakly ergodic exactly when its
  distance between starts tends to `0`.
* `TauCeti.isWeaklyErgodic_iff_exists_strictMono`: the block criterion.

## References

* D. Mitra, F. Romeo and A. Sangiovanni-Vincentelli, *Convergence and finite-time behavior of
  simulated annealing*, Adv. Appl. Probab. **18** (1986), 747–771, Definition 4.1 and
  Theorem 4.1.
* D. L. Isaacson and R. W. Madsen, *Markov Chains: Theory and Applications*, Wiley, 1976,
  Chapter V.
* E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer, 1981, §4.3.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Topology

namespace TauCeti

variable {S : Type*} [MeasurableSpace S]

/-- A sequence of transition kernels is *weakly ergodic* if, from every starting time `m`, the
Dobrushin coefficient of the transition kernel from time `m` to time `m + n` tends to `0` as
`n → ∞`. -/
def IsWeaklyErgodic (P : ℕ → Kernel S S) : Prop :=
  ∀ m, Tendsto (fun n ↦ (inhomProd P m n).dobrushinCoeff) atTop (𝓝 0)

/-- Unfolding lemma for `IsWeaklyErgodic`: the Dobrushin coefficients from every starting time
tend to `0`. -/
theorem isWeaklyErgodic_iff {P : ℕ → Kernel S S} :
    IsWeaklyErgodic P ↔ ∀ m, Tendsto (fun n ↦ (inhomProd P m n).dobrushinCoeff) atTop (𝓝 0) :=
  Iff.rfl

/-- A homogeneous chain is weakly ergodic exactly when its worst-case distance between starts
tends to `0`. -/
theorem isWeaklyErgodic_const_iff (κ : Kernel S S) :
    IsWeaklyErgodic (fun _ ↦ κ) ↔ Tendsto κ.tvBetweenStarts atTop (𝓝 0) := by
  simp only [IsWeaklyErgodic, inhomProd_const, ← Kernel.tvBetweenStarts_eq_dobrushinCoeff_pow,
    forall_const]

/-- A weakly ergodic chain admits a strictly increasing sequence of times `k` whose block
coefficients `δ_j` satisfy `∑ j, (1 - δ_j) = ∞`. -/
theorem IsWeaklyErgodic.exists_strictMono_not_summable {P : ℕ → Kernel S S}
    (hP : IsWeaklyErgodic P) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ¬Summable fun j ↦ 1 - (inhomProd P (k j) (k (j + 1) - k j)).dobrushinCoeff := by
  -- From every time `m`, some block of positive length has coefficient at most `1 / 2`.
  have hN (m : ℕ) : ∃ N, 0 < N ∧ (inhomProd P m N).dobrushinCoeff ≤ 1 / 2 := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hP m).eventually (eventually_le_nhds one_half_pos))
    exact ⟨N + 1, N.succ_pos, hN _ (Nat.le_succ N)⟩
  choose N hNpos hNle using hN
  let k : ℕ → ℕ := fun j ↦ Nat.rec 0 (fun _ a ↦ a + N a) j
  have hsucc (j : ℕ) : k (j + 1) = k j + N (k j) := (rfl)
  have hk : StrictMono k := strictMono_nat_of_lt_succ fun j ↦ by
    rw [hsucc]
    exact Nat.lt_add_of_pos_right (hNpos _)
  refine ⟨k, hk, fun hs ↦ ?_⟩
  have hterm (j : ℕ) : 1 / 2 ≤ 1 - (inhomProd P (k j) (k (j + 1) - k j)).dobrushinCoeff := by
    rw [hsucc, Nat.add_sub_cancel_left]
    linarith [hNle (k j)]
  have hzero := hs.tendsto_atTop_zero
  obtain ⟨j, hj⟩ := eventually_atTop.1 (hzero.eventually (eventually_lt_nhds one_half_pos))
  exact (hterm j).not_gt (hj j le_rfl)

variable [Finite S] [MeasurableSingletonClass S] {P : ℕ → Kernel S S} [∀ k, IsMarkovKernel (P k)]

/-- The coefficient of an interval is at most the product of the coefficients of two consecutive
subintervals. -/
theorem dobrushinCoeff_inhomProd_add_le (m n n' : ℕ) :
    (inhomProd P m (n + n')).dobrushinCoeff ≤
      (inhomProd P m n).dobrushinCoeff * (inhomProd P (m + n) n').dobrushinCoeff := by
  rw [inhomProd_add]
  exact Kernel.dobrushinCoeff_comp_le _ _

/-- Extending an interval of transitions does not increase its Dobrushin coefficient. -/
theorem dobrushinCoeff_inhomProd_antitone (m : ℕ) :
    Antitone fun n ↦ (inhomProd P m n).dobrushinCoeff :=
  antitone_nat_of_succ_le fun n ↦ (dobrushinCoeff_inhomProd_add_le m n 1).trans
    (mul_le_of_le_one_right Kernel.tvBetweenStarts_nonneg Kernel.tvBetweenStarts_le_one)

/-- For a monotone sequence of times `k`, the coefficient of the interval from `k J` to `k J'` is
at most the product of the coefficients of the blocks from `k j` to `k (j + 1)`, `J ≤ j < J'`. -/
theorem dobrushinCoeff_inhomProd_le_prod {k : ℕ → ℕ} (hk : Monotone k) {J J' : ℕ}
    (hJ : J ≤ J') :
    (inhomProd P (k J) (k J' - k J)).dobrushinCoeff ≤
      ∏ j ∈ Ico J J', (inhomProd P (k j) (k (j + 1) - k j)).dobrushinCoeff := by
  induction J', hJ using Nat.le_induction with
  | base => simpa using Kernel.tvBetweenStarts_le_one
  | succ J' hJJ' ih =>
    have hsplit : k (J' + 1) - k J = (k J' - k J) + (k (J' + 1) - k J') := by
      have := hk hJJ'
      have := hk (Nat.le_add_right J' 1)
      omega
    have hstart : k J + (k J' - k J) = k J' := by
      have := hk hJJ'
      omega
    rw [hsplit, prod_Ico_succ_top hJJ']
    refine (dobrushinCoeff_inhomProd_add_le _ _ _).trans ?_
    rw [hstart]
    exact mul_le_mul_of_nonneg_right ih Kernel.tvBetweenStarts_nonneg

/-- If the coefficients of the blocks cut out by a strictly increasing sequence of times `k`
satisfy `∑ j, (1 - δ_j) = ∞`, the chain is weakly ergodic. -/
theorem IsWeaklyErgodic.of_not_summable {k : ℕ → ℕ} (hk : StrictMono k)
    (hsum : ¬Summable fun j ↦ 1 - (inhomProd P (k j) (k (j + 1) - k j)).dobrushinCoeff) :
    IsWeaklyErgodic P := by
  intro m
  set δ : ℕ → ℝ := fun j ↦ (inhomProd P (k j) (k (j + 1) - k j)).dobrushinCoeff
  -- The products of the block coefficients from block `m` on tend to `0`.
  have hprod : Tendsto (fun t ↦ ∏ s ∈ range t, δ (m + s)) atTop (𝓝 0) := by
    have h := tendsto_prod_range_one_sub_of_not_summable (α := fun s ↦ 1 - δ (m + s))
      (.of_forall fun _ ↦ sub_nonneg.2 Kernel.tvBetweenStarts_le_one)
      (.of_forall fun _ ↦ sub_le_self _ Kernel.tvBetweenStarts_nonneg)
      (by simpa only [add_comm m] using (summable_nat_add_iff m).not.2 hsum)
    simpa only [sub_sub_cancel] using h
  -- The coefficient from time `m` to time `k (m + t)` is at most this product, since block `m`
  -- starts at time `k m ≥ m`; as the coefficients are antitone, this subsequence suffices.
  have hle (t : ℕ) :
      (inhomProd P m (k (m + t) - m)).dobrushinCoeff ≤ ∏ s ∈ range t, δ (m + s) := by
    have hm : m ≤ k m := hk.id_le m
    have hsplit : k (m + t) - m = (k m - m) + (k (m + t) - k m) := by
      have := hk.monotone (Nat.le_add_right m t)
      omega
    calc (inhomProd P m (k (m + t) - m)).dobrushinCoeff
        ≤ (inhomProd P (k m) (k (m + t) - k m)).dobrushinCoeff := by
          rw [hsplit]
          refine (dobrushinCoeff_inhomProd_add_le _ _ _).trans ?_
          rw [Nat.add_sub_cancel' hm]
          exact mul_le_of_le_one_left Kernel.tvBetweenStarts_nonneg Kernel.tvBetweenStarts_le_one
      _ ≤ ∏ j ∈ Ico m (m + t), δ j :=
          dobrushinCoeff_inhomProd_le_prod hk.monotone (Nat.le_add_right m t)
      _ = ∏ s ∈ range t, δ (m + s) := by rw [prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
  have hφ : Tendsto (fun t ↦ k (m + t) - m) atTop atTop :=
    tendsto_atTop_mono (fun t ↦ le_tsub_of_add_le_left (hk.id_le (m + t))) tendsto_id
  exact (tendsto_iff_tendsto_subseq_of_antitone (dobrushinCoeff_inhomProd_antitone m) hφ).2
    (squeeze_zero (fun _ ↦ Kernel.tvBetweenStarts_nonneg) hle hprod)

/-- **The block criterion.** A sequence of Markov kernels on a finite state space is weakly
ergodic if and only if, for some strictly increasing sequence of times `k`, the coefficients `δ_j`
of the blocks from `k j` to `k (j + 1)` satisfy `∑ j, (1 - δ_j) = ∞`
(Mitra–Romeo–Sangiovanni-Vincentelli, Theorem 4.1, after Seneta and Isaacson–Madsen). -/
theorem isWeaklyErgodic_iff_exists_strictMono :
    IsWeaklyErgodic P ↔ ∃ k : ℕ → ℕ, StrictMono k ∧
      ¬Summable fun j ↦ 1 - (inhomProd P (k j) (k (j + 1) - k j)).dobrushinCoeff :=
  ⟨IsWeaklyErgodic.exists_strictMono_not_summable, fun ⟨_, hk, hsum⟩ ↦
    IsWeaklyErgodic.of_not_summable hk hsum⟩

end TauCeti
