/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Convex.StdSimplex.ProbabilitySimplex
public import TauCeti.Probability.MDP.PolicyGradient.Value
import TauCeti.Analysis.MeanInequalities.LogSum

/-!
# The multiplicative-weights step of a finite discounted Markov decision process

For a discount `γ`, a step size `η` and a weight table `π`, the *multiplicative-weights step*
reweights each row of `π` by the exponential of the scaled advantage of `π` and normalizes it:

`π' s a = π s a * exp (η * A^π s a / (1 - γ)) / Z s`, where
`Z s = ∑ b, π s b * exp (η * A^π s b / (1 - γ))`.

## Main definitions

* `MDP.mwStep γ η π`: the multiplicative-weights step `π'`.

## Main statements

* `MDP.isChannel_mwStep`: the multiplicative-weights step of a policy is a policy.
* `MDP.log_sum_mul_exp_advantage_nonneg`: at a policy and for `γ < 1`, `0 ≤ log Z s` at every
  state `s` and for every step size `η`.
* `MDP.div_mul_log_le_policyValue_mwStep_sub_policyValue`: the **improvement lemma**: at a
  policy, for `γ < 1` and `0 ≤ η`, `(1 - γ) / η * log Z s ≤ V^{π'} s - V^π s` at every state `s`.
* `MDP.mul_objective_sub_objective_eq`: the **one-step identity**: for a weight table `π` with
  positive entries and a policy `σ`,
  `η (V^σ(ρ) - V^π(ρ)) = ∑ s, d^σ_ρ s (∑ a, σ s a (log π' s a - log π s a) + log Z s)`.
* `MDP.objective_sub_objective_iterate_mwStep_le`: the **convergence rate of the
  multiplicative-weights iterates** `π_t = (mwStep γ η)^[t] π` from a policy `π` with positive
  entries: for rewards in `[lo, hi]`, `0 < η`, `ρ ≥ 0`, every policy `σ` and `T ≠ 0`,
  `V^σ(ρ) - V^{π_T}(ρ) ≤ K / (η T) + (∑ s, ρ s) (hi - lo) / ((1 - γ) ^ 2 T)`, where `K` is the
  Kullback–Leibler divergence of `σ` from `π` averaged over `d^σ_ρ`.
* `MDP.objective_sub_objective_iterate_mwStep_uniform_le`: from the uniform policy, `K` is at
  most `(∑ s, ρ s) log |A|`; for rewards in `[0, 1]` and a probability vector `ρ` the bound is
  `log |A| / (η T) + 1 / ((1 - γ) ^ 2 T)`, independent of the number of states.

## References

* A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the theory of policy gradient methods:
  optimality, approximation, and distribution shift*, J. Mach. Learn. Res. **22** (2021), no. 98,
  Lemma 17 (the improvement lemma) and Theorem 16 with its proof (the rate, stated there for the
  natural policy gradient iterates, which are the multiplicative-weights iterates at the states
  reached from the initial distribution).
-/

public section

noncomputable section

open Finset
open scoped NNReal

namespace TauCeti.MDP

variable {S A : Type*} [Fintype A] [Fintype S] [DecidableEq S] (M : MDP S A)

/-- The multiplicative-weights step `π' s a = π s a * exp (η * A^π s a / (1 - γ)) / Z s` of a
weight table `π`, with the normalizer `Z s = ∑ b, π s b * exp (η * A^π s b / (1 - γ))`. -/
def mwStep (γ : ℝ≥0) (η : ℝ) (π : S → A → ℝ) : S → A → ℝ :=
  fun s ↦ normalizeWeights fun a ↦ π s a * Real.exp (η * M.advantage γ π s a / (1 - γ))

/-- A row of the multiplicative-weights step is the normalization of the reweighted row. -/
theorem mwStep_def (γ : ℝ≥0) (η : ℝ) (π : S → A → ℝ) (s : S) :
    M.mwStep γ η π s =
      normalizeWeights fun a ↦ π s a * Real.exp (η * M.advantage γ π s a / (1 - γ)) :=
  (rfl)

/-- The entries of the multiplicative-weights step. -/
@[simp]
theorem mwStep_apply (γ : ℝ≥0) (η : ℝ) (π : S → A → ℝ) (s : S) (a : A) :
    M.mwStep γ η π s a = π s a * Real.exp (η * M.advantage γ π s a / (1 - γ)) /
      ∑ b, π s b * Real.exp (η * M.advantage γ π s b / (1 - γ)) := by
  rw [mwStep_def, normalizeWeights_apply]

/-- The `q s`-mean of the scaled advantage `η * A^π s a / (1 - γ)` is `η / (1 - γ)` times the
`q s`-mean of the advantage. -/
private theorem sum_mul_mul_advantage_div (q π : S → A → ℝ) (γ : ℝ≥0) (η : ℝ) (s : S) :
    ∑ a, q s a * (η * M.advantage γ π s a / (1 - γ)) =
      η / (1 - γ) * ∑ a, q s a * M.advantage γ π s a := by
  rw [mul_sum]
  exact sum_congr rfl fun a _ ↦ by ring

variable {M} {γ : ℝ≥0} {π : S → A → ℝ}

/-- The multiplicative-weights step of a policy is a policy. -/
theorem isChannel_mwStep (hπ : IsChannel π) (γ : ℝ≥0) (η : ℝ) : IsChannel (M.mwStep γ η π) :=
  isChannel_iff_forall_mem_simplex.2 fun s ↦
    normalizeWeights_mem_simplex (fun a ↦ mul_nonneg (hπ.nonneg s a) (Real.exp_pos _).le)
      (sum_mul_exp_pos (hπ.nonneg s) (by rw [hπ.sum_eq_one]; exact one_ne_zero) _).ne'

/-- With the step size `0`, the multiplicative-weights step does not change a weight table whose
rows sum to `1`. -/
theorem mwStep_zero (hπ : ∀ s, ∑ a, π s a = 1) (γ : ℝ≥0) : M.mwStep γ 0 π = π := by
  ext s a
  simp [hπ s]

/-- At a policy and for `γ < 1`, the normalizer `Z s` of the multiplicative-weights step satisfies
`0 ≤ log Z s` for every step size `η`. -/
theorem log_sum_mul_exp_advantage_nonneg (hγ : γ < 1) (hπ : IsChannel π) (η : ℝ) (s : S) :
    0 ≤ Real.log (∑ a, π s a * Real.exp (η * M.advantage γ π s a / (1 - γ))) := by
  -- Jensen: `log Z s` is at least the `π s`-mean of the scaled advantage, which is `0`.
  have h := sum_mul_le_log_sum_mul_exp (hπ.mem_simplex s)
    fun a ↦ η * M.advantage γ π s a / (1 - γ)
  rwa [sum_mul_mul_advantage_div, sum_mul_advantage_eq_zero hγ hπ, mul_zero] at h

/-- At a policy, `log Z s` is at most `η / (1 - γ)` times the mean of the advantage of `π` under
the multiplicative-weights step. -/
theorem log_sum_mul_exp_advantage_le_mul_sum_mwStep_mul (hπ : IsChannel π) (η : ℝ) (s : S) :
    Real.log (∑ a, π s a * Real.exp (η * M.advantage γ π s a / (1 - γ))) ≤
      η / (1 - γ) * ∑ a, M.mwStep γ η π s a * M.advantage γ π s a := by
  -- The bound of `log Z` by the mean of the exponent under the Gibbs distribution.
  rw [← sum_mul_mul_advantage_div, mwStep_def]
  exact log_sum_mul_exp_le_sum_normalizeWeights_mul (hπ.mem_simplex s) _

/-- The **improvement lemma** of the multiplicative-weights step: at a policy, for `γ < 1` and a
step size `0 ≤ η`, the step improves the value at every state `s` by at least
`(1 - γ) / η * log Z s`, which is nonnegative by `MDP.log_sum_mul_exp_advantage_nonneg`. -/
theorem div_mul_log_le_policyValue_mwStep_sub_policyValue (hγ : γ < 1) {η : ℝ} (hη : 0 ≤ η)
    (hπ : IsChannel π) (s : S) :
    (1 - γ) / η * Real.log (∑ a, π s a * Real.exp (η * M.advantage γ π s a / (1 - γ))) ≤
      M.policyValue γ (M.mwStep γ η π) s - M.policyValue γ π s := by
  rcases hη.eq_or_lt with rfl | hη
  · simp [mwStep_zero hπ.sum_eq_one]
  have hγ' : (0 : ℝ) < 1 - γ := sub_pos.2 (by exact_mod_cast hγ)
  have hπ' := isChannel_mwStep (M := M) hπ γ η
  set π' := M.mwStep γ η π
  set g : S → ℝ := fun s' ↦ ∑ a, π' s' a * M.advantage γ π s' a
  -- At each state, the `π'`-mean `g` of the advantage is at least `(1 - γ) / η * log Z`.
  have hg (s' : S) :
      (1 - γ) / η * Real.log (∑ a, π s' a * Real.exp (η * M.advantage γ π s' a / (1 - γ))) ≤
        g s' :=
    calc _ ≤ (1 - γ) / η * (η / (1 - γ) * g s') := by
          gcongr
          exact log_sum_mul_exp_advantage_le_mul_sum_mwStep_mul hπ η s'
      _ = g s' := by field_simp
  have hg₀ (s' : S) : 0 ≤ g s' :=
    (mul_nonneg (div_nonneg hγ'.le hη.le) (log_sum_mul_exp_advantage_nonneg hγ hπ η s')).trans
      (hg s')
  -- The performance difference identity with the point mass at `s` as the weight vector.
  have hobj (π₀ : S → A → ℝ) : M.objective γ (Pi.single s 1) π₀ = M.policyValue γ π₀ s := by
    simp [objective_def, Pi.single_apply]
  have hpd := objective_sub_objective (M := M) hγ hπ' π (Pi.single s 1)
  rw [hobj, hobj] at hpd
  rw [hpd]
  -- The visitation vector `d` of the point mass is nonnegative and at least `1 - γ` at `s`.
  set d := M.visitation γ (Pi.single s 1) π'
  have hμ : (0 : S → ℝ) ≤ Pi.single s 1 := Pi.single_nonneg.2 zero_le_one
  have hd : 1 - (γ : ℝ) ≤ d s := by
    simpa using smul_le_visitation hγ hπ' hμ s
  have hd₀ := visitation_nonneg (M := M) hγ hπ' hμ
  calc _ ≤ g s := hg s
    _ = (1 - (γ : ℝ))⁻¹ * ((1 - γ) * g s) := by field_simp
    _ ≤ (1 - (γ : ℝ))⁻¹ * (d s * g s) := by gcongr; exact hg₀ s
    _ ≤ (1 - (γ : ℝ))⁻¹ * ∑ s', d s' * g s' := by
        gcongr
        exact single_le_sum (f := fun s' ↦ d s' * g s') (fun s' _ ↦ mul_nonneg (hd₀ s') (hg₀ s'))
          (mem_univ s)

/-! ### Positivity and the logarithm of the step -/

variable {π' : S → A → ℝ}

/-- On a row of positive entries, the multiplicative-weights step has positive entries. -/
theorem mwStep_pos {s : S} (hπ : ∀ a, 0 < π s a) (γ : ℝ≥0) (η : ℝ) (a : A) :
    0 < M.mwStep γ η π s a := by
  rw [mwStep_def]
  exact normalizeWeights_pos (fun b ↦ mul_pos (hπ b) (Real.exp_pos _)) a

/-- On a row of positive entries, the logarithm of the multiplicative-weights step is
`log π' s a = log π s a + η * A^π s a / (1 - γ) - log Z s`. -/
theorem log_mwStep_apply {s : S} (hπ : ∀ a, 0 < π s a) (γ : ℝ≥0) (η : ℝ) (a : A) :
    Real.log (M.mwStep γ η π s a) = Real.log (π s a) + η * M.advantage γ π s a / (1 - γ) -
      Real.log (∑ b, π s b * Real.exp (η * M.advantage γ π s b / (1 - γ))) := by
  rw [mwStep_apply, Real.log_div (mul_pos (hπ a) (Real.exp_pos _)).ne'
    (sum_pos (fun b _ ↦ mul_pos (hπ b) (Real.exp_pos _)) ⟨a, mem_univ a⟩).ne',
    Real.log_mul (hπ a).ne' (Real.exp_pos _).ne', Real.log_exp]

/-- At a policy and for `γ < 1` and a step size `0 ≤ η`, the multiplicative-weights step does not
decrease the value at any state. -/
theorem policyValue_le_policyValue_mwStep (hγ : γ < 1) {η : ℝ} (hη : 0 ≤ η) (hπ : IsChannel π)
    (s : S) : M.policyValue γ π s ≤ M.policyValue γ (M.mwStep γ η π) s := by
  have hγ' : (0 : ℝ) ≤ 1 - γ := sub_nonneg.2 (by exact_mod_cast hγ.le)
  have h := div_mul_log_le_policyValue_mwStep_sub_policyValue (M := M) hγ hη hπ s
  have h₀ := mul_nonneg (div_nonneg hγ' hη) (log_sum_mul_exp_advantage_nonneg (M := M) hγ hπ η s)
  linarith

/-- The **one-step identity** of the multiplicative-weights step `π⁺ = mwStep γ η π`: for `γ < 1`,
a weight table `π` with positive entries, a policy `π'`, a weight vector `ρ` and a step size `η`,
`η (V^{π'}(ρ) - V^π(ρ)) = ∑ s, d^{π'}_ρ s (∑ a, π' s a (log π⁺ s a - log π s a) + log Z s)`.
Summed over the iterates of the step, the logarithms telescope. -/
theorem mul_objective_sub_objective_eq (hγ : γ < 1) (hπ : ∀ s a, 0 < π s a)
    (hπ' : IsChannel π') (η : ℝ) (ρ : S → ℝ) :
    η * (M.objective γ ρ π' - M.objective γ ρ π) =
      ∑ s, M.visitation γ ρ π' s *
        (∑ a, π' s a * (Real.log (M.mwStep γ η π s a) - Real.log (π s a)) +
          Real.log (∑ a, π s a * Real.exp (η * M.advantage γ π s a / (1 - γ)))) := by
  rw [objective_sub_objective hγ hπ' π ρ, ← mul_assoc, mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  -- At each state, `log π⁺ - log π = η A^π / (1 - γ) - log Z`, and `π' s` sums to `1`.
  have h (a : A) : π' s a * (Real.log (M.mwStep γ η π s a) - Real.log (π s a)) =
      π' s a * (η * M.advantage γ π s a / (1 - γ)) -
        π' s a * Real.log (∑ b, π s b * Real.exp (η * M.advantage γ π s b / (1 - γ))) := by
    rw [log_mwStep_apply (hπ s)]
    ring
  simp only [h, sum_sub_distrib, ← sum_mul, hπ'.sum_eq_one, one_mul, sub_add_cancel,
    sum_mul_mul_advantage_div]
  ring

/-! ### The iterates of the multiplicative-weights step -/

/-- The iterates of the multiplicative-weights step from a policy are policies. -/
theorem isChannel_iterate_mwStep (hπ : IsChannel π) (γ : ℝ≥0) (η : ℝ) (t : ℕ) :
    IsChannel ((M.mwStep γ η)^[t] π) := by
  induction t with
  | zero => exact hπ
  | succ t ih => rw [Function.iterate_succ_apply']; exact isChannel_mwStep ih γ η

/-- On a row of positive entries, the iterates of the multiplicative-weights step have positive
entries. -/
theorem iterate_mwStep_pos {s : S} (hπ : ∀ a, 0 < π s a) (γ : ℝ≥0) (η : ℝ) (t : ℕ) (a : A) :
    0 < (M.mwStep γ η)^[t] π s a := by
  induction t generalizing a with
  | zero => exact hπ a
  | succ t ih => rw [Function.iterate_succ_apply']; exact mwStep_pos ih γ η a

/-- For `γ < 1` and a step size `0 ≤ η`, the value `V^{π_t}` of the iterates `π_t` of the
multiplicative-weights step from a policy is monotone in `t`. -/
theorem monotone_policyValue_iterate_mwStep (hγ : γ < 1) {η : ℝ} (hη : 0 ≤ η) (hπ : IsChannel π) :
    Monotone fun t ↦ M.policyValue γ ((M.mwStep γ η)^[t] π) := by
  refine monotone_nat_of_le_succ fun t s ↦ ?_
  simp only [Function.iterate_succ_apply']
  exact policyValue_le_policyValue_mwStep hγ hη (isChannel_iterate_mwStep (M := M) hπ γ η t) s

/-- For `γ < 1`, a step size `0 ≤ η` and a nonnegative weight vector `ρ`, the averaged value
`V^{π_t}(ρ)` of the iterates `π_t` of the multiplicative-weights step from a policy is monotone
in `t`. -/
theorem monotone_objective_iterate_mwStep (hγ : γ < 1) {η : ℝ} (hη : 0 ≤ η) (hπ : IsChannel π)
    {ρ : S → ℝ} (hρ : 0 ≤ ρ) : Monotone fun t ↦ M.objective γ ρ ((M.mwStep γ η)^[t] π) := by
  intro _ _ hts
  simp only [objective_def]
  exact sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
    (monotone_policyValue_iterate_mwStep (M := M) hγ hη hπ hts s) (hρ s)

/-- The telescoped form of the one-step identity: `η` times the sum over `t < T` of the gaps
`V^{π'}(ρ) - V^{π_t}(ρ)` is at most `∑ s, d^{π'}_ρ s (f T s - f 0 s)`, where
`f t s = ∑ a, π' s a * log π_t s a + η / (1 - γ) * V^{π_t} s`. -/
private theorem mul_sum_range_objective_sub_objective_iterate_le (hγ : γ < 1) {η : ℝ}
    (hη : 0 < η) (hπ : IsChannel π) (hpos : ∀ s a, 0 < π s a) (hπ' : IsChannel π')
    {ρ : S → ℝ} (hρ : 0 ≤ ρ) (T : ℕ) :
    η * ∑ t ∈ range T, (M.objective γ ρ π' - M.objective γ ρ ((M.mwStep γ η)^[t] π)) ≤
      ∑ s, M.visitation γ ρ π' s *
        ((∑ a, π' s a * Real.log ((M.mwStep γ η)^[T] π s a) +
            η / (1 - γ) * M.policyValue γ ((M.mwStep γ η)^[T] π) s) -
          (∑ a, π' s a * Real.log (π s a) + η / (1 - γ) * M.policyValue γ π s)) := by
  have hγ' : (0 : ℝ) < 1 - γ := sub_pos.2 (by exact_mod_cast hγ)
  set p : ℕ → S → A → ℝ := fun t ↦ (M.mwStep γ η)^[t] π
  set f : ℕ → S → ℝ := fun t s ↦
    ∑ a, π' s a * Real.log (p t s a) + η / (1 - γ) * M.policyValue γ (p t) s
  have hd := visitation_nonneg (M := M) hγ hπ' hρ
  -- One step: the one-step identity and the improvement lemma bound the gap at time `t`.
  have hstep (t : ℕ) : η * (M.objective γ ρ π' - M.objective γ ρ (p t)) ≤
      ∑ s, M.visitation γ ρ π' s * (f (t + 1) s - f t s) := by
    rw [mul_objective_sub_objective_eq hγ (fun s ↦ iterate_mwStep_pos (M := M) (hpos s) γ η t)
      hπ' η ρ]
    refine sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (hd s)
    have himp := div_mul_log_le_policyValue_mwStep_sub_policyValue (M := M) hγ hη.le
      (isChannel_iterate_mwStep (M := M) hπ γ η t) s
    have hp : p (t + 1) = M.mwStep γ η (p t) := Function.iterate_succ_apply' _ _ _
    have hZ : Real.log (∑ a, p t s a * Real.exp (η * M.advantage γ (p t) s a / (1 - γ))) ≤
        η / (1 - γ) * (M.policyValue γ (p (t + 1)) s - M.policyValue γ (p t) s) := by
      rw [hp]
      calc _ = η / (1 - γ) * ((1 - γ) / η * Real.log
            (∑ a, p t s a * Real.exp (η * M.advantage γ (p t) s a / (1 - γ)))) := by
            field_simp
        _ ≤ _ := by gcongr
    simp only [f]
    rw [hp] at hZ ⊢
    simp only [mul_sub, sum_sub_distrib] at hZ ⊢
    linarith
  calc _ = ∑ t ∈ range T, η * (M.objective γ ρ π' - M.objective γ ρ (p t)) := mul_sum _ _ _
    _ ≤ ∑ t ∈ range T, ∑ s, M.visitation γ ρ π' s * (f (t + 1) s - f t s) :=
        sum_le_sum fun t _ ↦ hstep t
    _ = ∑ s, M.visitation γ ρ π' s * (f T s - f 0 s) := by
        rw [sum_comm]
        exact sum_congr rfl fun s _ ↦ by rw [← mul_sum, sum_range_sub (fun t ↦ f t s)]

/-- At each state, the telescoped terms of the iterates `π_T` of the multiplicative-weights step
are at most the Kullback–Leibler divergence of `π' s` from `π s` plus
`η (hi - lo) / (1 - γ) ^ 2`. -/
private theorem potential_iterate_mwStep_sub_le (hγ : γ < 1) {η : ℝ} (hη : 0 < η) (hπ : IsChannel π)
    (hpos : ∀ s a, 0 < π s a) (hπ' : IsChannel π') {lo hi : ℝ}
    (hlo : ∀ s a, lo ≤ M.reward s a) (hhi : ∀ s a, M.reward s a ≤ hi) (T : ℕ) (s : S) :
    (∑ a, π' s a * Real.log ((M.mwStep γ η)^[T] π s a) +
          η / (1 - γ) * M.policyValue γ ((M.mwStep γ η)^[T] π) s) -
        (∑ a, π' s a * Real.log (π s a) + η / (1 - γ) * M.policyValue γ π s) ≤
      ∑ a, π' s a * Real.log (π' s a / π s a) + η * (hi - lo) / (1 - γ) ^ 2 := by
  have hγ' : (0 : ℝ) < 1 - γ := sub_pos.2 (by exact_mod_cast hγ)
  set p : ℕ → S → A → ℝ := fun t ↦ (M.mwStep γ η)^[t] π
  -- Gibbs' inequality `∑ a, π' s a * log (π' s a / π_T s a) ≥ 0` on the simplex.
  have hgibbs := neg_log_sum_le_sum_mul_log_div (w := p T s)
    (iterate_mwStep_pos (M := M) (hpos s) γ η T) (hπ'.mem_simplex s)
  rw [(isChannel_iterate_mwStep (M := M) hπ γ η T).sum_eq_one, Real.log_one, neg_zero] at hgibbs
  have hterm (a : A) : π' s a * Real.log (π' s a / p T s a) =
      π' s a * Real.log (π' s a / π s a) -
        (π' s a * Real.log (p T s a) - π' s a * Real.log (π s a)) := by
    rcases (hπ'.nonneg s a).eq_or_lt with h | h
    · simp [← h]
    rw [Real.log_div h.ne' (iterate_mwStep_pos (M := M) (hpos s) γ η T a).ne',
      Real.log_div h.ne' (hpos s a).ne']
    ring
  simp only [hterm, sum_sub_distrib] at hgibbs
  have hV : M.policyValue γ (p T) s - M.policyValue γ π s ≤ (hi - lo) / (1 - γ) := by
    have := policyValue_le_div (M := M) hγ (isChannel_iterate_mwStep (M := M) hπ γ η T) hhi s
    have := div_le_policyValue (M := M) hγ hπ hlo s
    rw [sub_div]
    linarith
  have hV' := mul_le_mul_of_nonneg_left hV (div_nonneg hη.le hγ'.le)
  calc _ = (∑ a, π' s a * Real.log (p T s a) - ∑ a, π' s a * Real.log (π s a)) +
        η / (1 - γ) * (M.policyValue γ (p T) s - M.policyValue γ π s) := by ring
    _ ≤ _ := by
      rw [show η * (hi - lo) / (1 - γ) ^ 2 = η / (1 - γ) * ((hi - lo) / (1 - γ)) by
        field_simp]
      linarith

/-- The **convergence rate of the multiplicative-weights iterates**: let `π_t` be the iterates
`(mwStep γ η)^[t] π` of the multiplicative-weights step from a policy `π` with positive entries.
For `γ < 1`, a step size `0 < η`, rewards in `[lo, hi]`, a policy `π'`, a nonnegative weight
vector `ρ` and `T ≠ 0`, the gap `V^{π'}(ρ) - V^{π_T}(ρ)` is at most
`K / (η T) + (∑ s, ρ s) (hi - lo) / ((1 - γ) ^ 2 T)`, where
`K = ∑ s, d^{π'}_ρ s ∑ a, π' s a log (π' s a / π s a)` averages the Kullback–Leibler
divergences of `π' s` from `π s` over the visitation vector of `π'`. -/
theorem objective_sub_objective_iterate_mwStep_le (hγ : γ < 1) {η : ℝ} (hη : 0 < η)
    (hπ : IsChannel π) (hpos : ∀ s a, 0 < π s a) (hπ' : IsChannel π') {ρ : S → ℝ} (hρ : 0 ≤ ρ)
    {lo hi : ℝ} (hlo : ∀ s a, lo ≤ M.reward s a) (hhi : ∀ s a, M.reward s a ≤ hi) {T : ℕ}
    (hT : T ≠ 0) :
    M.objective γ ρ π' - M.objective γ ρ ((M.mwStep γ η)^[T] π) ≤
      (∑ s, M.visitation γ ρ π' s * ∑ a, π' s a * Real.log (π' s a / π s a)) / (η * T) +
        (∑ s, ρ s) * (hi - lo) / ((1 - γ) ^ 2 * T) := by
  have hγ' : (0 : ℝ) < 1 - γ := sub_pos.2 (by exact_mod_cast hγ)
  have hT' : (0 : ℝ) < T := by exact_mod_cast Nat.pos_of_ne_zero hT
  set p : ℕ → S → A → ℝ := fun t ↦ (M.mwStep γ η)^[t] π
  set d := M.visitation γ ρ π'
  have hd := visitation_nonneg (M := M) hγ hπ' hρ
  -- Sum over the states, using that `d` has total mass `∑ s, ρ s`.
  have hsum := (mul_sum_range_objective_sub_objective_iterate_le (M := M) hγ hη hπ hpos hπ'
    hρ T).trans (sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
      (potential_iterate_mwStep_sub_le (M := M) hγ hη hπ hpos hπ' hlo hhi T s) (hd s))
  simp only [mul_add, sum_add_distrib, ← sum_mul, sum_visitation hγ hπ' ρ] at hsum
  -- The gap at time `T` is at most the gap at every earlier time.
  have hmono : (T : ℝ) * (M.objective γ ρ π' - M.objective γ ρ (p T)) ≤
      ∑ t ∈ range T, (M.objective γ ρ π' - M.objective γ ρ (p t)) := by
    have h := sum_le_sum fun t (ht : t ∈ range T) ↦ sub_le_sub_left
      (monotone_objective_iterate_mwStep (M := M) hγ hη.le hπ hρ (mem_range.1 ht).le)
      (M.objective γ ρ π')
    rwa [sum_const, card_range, nsmul_eq_mul] at h
  have key : (M.objective γ ρ π' - M.objective γ ρ (p T)) * (η * T) ≤
      (∑ s, d s * ∑ a, π' s a * Real.log (π' s a / π s a)) +
        (∑ s, ρ s) * (η * (hi - lo) / (1 - γ) ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hmono hη.le]
  rw [← le_div_iff₀ (mul_pos hη hT')] at key
  refine key.trans_eq ?_
  field_simp

/-- The **convergence rate of the multiplicative-weights iterates from the uniform policy**: let
`π_t` be the iterates of the multiplicative-weights step from the uniform policy
`π_0 s a = 1 / |A|`. For `γ < 1`, a step size `0 < η`, rewards in `[lo, hi]`, a policy `π'`, a
nonnegative weight vector `ρ` and `T ≠ 0`,
`V^{π'}(ρ) - V^{π_T}(ρ) ≤ (∑ s, ρ s) (log |A| / (η T) + (hi - lo) / ((1 - γ) ^ 2 T))`.
For rewards in `[0, 1]` and a probability vector `ρ` this is
`log |A| / (η T) + 1 / ((1 - γ) ^ 2 T)`, with no dependence on the number of states. -/
theorem objective_sub_objective_iterate_mwStep_uniform_le (hγ : γ < 1) {η : ℝ} (hη : 0 < η)
    (hπ' : IsChannel π') {ρ : S → ℝ} (hρ : 0 ≤ ρ) {lo hi : ℝ}
    (hlo : ∀ s a, lo ≤ M.reward s a) (hhi : ∀ s a, M.reward s a ≤ hi) {T : ℕ} (hT : T ≠ 0) :
    M.objective γ ρ π' -
        M.objective γ ρ ((M.mwStep γ η)^[T] fun _ _ ↦ (Fintype.card A : ℝ)⁻¹) ≤
      (∑ s, ρ s) * (Real.log (Fintype.card A) / (η * T) + (hi - lo) / ((1 - γ) ^ 2 * T)) := by
  cases isEmpty_or_nonempty S
  · simp [objective_def]
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have : Nonempty A := by
    by_contra h
    have := hπ'.sum_eq_one s₀
    simp [not_nonempty_iff.1 h] at this
  have hcard : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hpos : ∀ (s : S) (a : A), 0 < (fun _ _ ↦ (Fintype.card A : ℝ)⁻¹ : S → A → ℝ) s a :=
    fun _ _ ↦ inv_pos.2 hcard
  have hπ : IsChannel (fun _ _ ↦ (Fintype.card A : ℝ)⁻¹ : S → A → ℝ) :=
    isChannel_iff_forall_mem_simplex.2 fun _ ↦ const_inv_card_mem_simplex
  refine (objective_sub_objective_iterate_mwStep_le hγ hη hπ hpos hπ' hρ hlo hhi hT).trans ?_
  -- The divergence of a distribution from the uniform one is at most `log |A|`.
  have hKL (s : S) :
      ∑ a, π' s a * Real.log (π' s a / (Fintype.card A : ℝ)⁻¹) ≤
        Real.log (Fintype.card A) := by
    refine hπ'.sum_mul_le s fun a ↦ ?_
    rcases (hπ'.nonneg s a).eq_or_lt with h | h
    · simpa [← h] using Real.log_natCast_nonneg _
    refine Real.log_le_log (by positivity) ?_
    rw [div_inv_eq_mul]
    exact mul_le_of_le_one_left hcard.le
      (hπ'.sum_eq_one s ▸ single_le_sum (fun b _ ↦ hπ'.nonneg s b) (mem_univ a))
  have hd := visitation_nonneg (M := M) hγ hπ' hρ
  have hK := sum_le_sum fun s (_ : s ∈ univ) ↦ mul_le_mul_of_nonneg_left (hKL s) (hd s)
  rw [← sum_mul, sum_visitation hγ hπ' ρ] at hK
  have hT' : (0 : ℝ) < T := by exact_mod_cast Nat.pos_of_ne_zero hT
  calc _ ≤ (∑ s, ρ s) * Real.log (Fintype.card A) / (η * T) +
        (∑ s, ρ s) * (hi - lo) / ((1 - γ) ^ 2 * T) :=
        add_le_add_left (div_le_div_of_nonneg_right hK (mul_pos hη hT').le) _
    _ = _ := by ring

end TauCeti.MDP
