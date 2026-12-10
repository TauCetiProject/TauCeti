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

* `MDP.isPolicy_mwStep`: the multiplicative-weights step of a policy is a policy.
* `MDP.log_sum_mul_exp_advantage_nonneg`: at a policy and for `γ < 1`, `0 ≤ log Z s` at every
  state `s` and for every step size `η`.
* `MDP.div_mul_log_le_policyValue_mwStep_sub_policyValue`: the **improvement lemma**: at a
  policy, for `γ < 1` and `0 ≤ η`, `(1 - γ) / η * log Z s ≤ V^{π'} s - V^π s` at every state `s`.

## References

* A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the theory of policy gradient methods:
  optimality, approximation, and distribution shift*, J. Mach. Learn. Res. **22** (2021), no. 98,
  Lemma 17.
-/

public section

noncomputable section

open Finset
open scoped NNReal

namespace TauCeti.MDP

variable {S A : Type*} [Fintype A]

/-- Each row of a policy is a point of the probability simplex. -/
theorem IsPolicy.mem_simplex {π : S → A → ℝ} (hπ : IsPolicy π) (s : S) : π s ∈ simplex A :=
  mem_simplex_iff.2 ⟨hπ.nonneg s, hπ.sum_eq_one s⟩

variable [Fintype S] [DecidableEq S] (M : MDP S A)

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
theorem isPolicy_mwStep (hπ : IsPolicy π) (γ : ℝ≥0) (η : ℝ) : IsPolicy (M.mwStep γ η π) := by
  have h (s : S) : M.mwStep γ η π s ∈ simplex A :=
    normalizeWeights_mem_simplex (fun a ↦ mul_nonneg (hπ.nonneg s a) (Real.exp_pos _).le)
      (sum_mul_exp_pos (hπ.nonneg s) (by rw [hπ.sum_eq_one]; exact one_ne_zero) _).ne'
  exact ⟨fun s ↦ (mem_simplex_iff.1 (h s)).1, fun s ↦ (mem_simplex_iff.1 (h s)).2⟩

/-- With the step size `0`, the multiplicative-weights step does not change a weight table whose
rows sum to `1`. -/
theorem mwStep_zero (hπ : ∀ s, ∑ a, π s a = 1) (γ : ℝ≥0) : M.mwStep γ 0 π = π := by
  ext s a
  simp [hπ s]

/-- At a policy and for `γ < 1`, the normalizer `Z s` of the multiplicative-weights step satisfies
`0 ≤ log Z s` for every step size `η`. -/
theorem log_sum_mul_exp_advantage_nonneg (hγ : γ < 1) (hπ : IsPolicy π) (η : ℝ) (s : S) :
    0 ≤ Real.log (∑ a, π s a * Real.exp (η * M.advantage γ π s a / (1 - γ))) := by
  -- Jensen: `log Z s` is at least the `π s`-mean of the scaled advantage, which is `0`.
  have h := sum_mul_le_log_sum_mul_exp (hπ.mem_simplex s)
    fun a ↦ η * M.advantage γ π s a / (1 - γ)
  rwa [sum_mul_mul_advantage_div, sum_mul_advantage_eq_zero hγ hπ, mul_zero] at h

/-- At a policy, `log Z s` is at most `η / (1 - γ)` times the mean of the advantage of `π` under
the multiplicative-weights step. -/
theorem log_sum_mul_exp_advantage_le_mul_sum_mwStep_mul (hπ : IsPolicy π) (η : ℝ) (s : S) :
    Real.log (∑ a, π s a * Real.exp (η * M.advantage γ π s a / (1 - γ))) ≤
      η / (1 - γ) * ∑ a, M.mwStep γ η π s a * M.advantage γ π s a := by
  -- The bound of `log Z` by the mean of the exponent under the Gibbs distribution.
  rw [← sum_mul_mul_advantage_div, mwStep_def]
  exact log_sum_mul_exp_le_sum_normalizeWeights_mul (hπ.mem_simplex s) _

/-- The **improvement lemma** of the multiplicative-weights step: at a policy, for `γ < 1` and a
step size `0 ≤ η`, the step improves the value at every state `s` by at least
`(1 - γ) / η * log Z s`, which is nonnegative by `MDP.log_sum_mul_exp_advantage_nonneg`. -/
theorem div_mul_log_le_policyValue_mwStep_sub_policyValue (hγ : γ < 1) {η : ℝ} (hη : 0 ≤ η)
    (hπ : IsPolicy π) (s : S) :
    (1 - γ) / η * Real.log (∑ a, π s a * Real.exp (η * M.advantage γ π s a / (1 - γ))) ≤
      M.policyValue γ (M.mwStep γ η π) s - M.policyValue γ π s := by
  rcases hη.eq_or_lt with rfl | hη
  · simp [mwStep_zero hπ.sum_eq_one]
  have hγ' : (0 : ℝ) < 1 - γ := sub_pos.2 (by exact_mod_cast hγ)
  have hπ' := isPolicy_mwStep (M := M) hπ γ η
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

end TauCeti.MDP
