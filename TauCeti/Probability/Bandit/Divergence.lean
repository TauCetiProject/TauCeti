/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Probability.Bandit.Stochastic
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.BretagnolleHuber
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Kernel.IonescuTulcea.Maps

/-!
# The divergence decomposition for bandits

Let a policy `π` interact with two environments `ρ` and `ρ'` on the same arms. The relative
entropy of the two laws of the history through round `n` is the sum over the rounds `t ≤ n` of the
expected relative entropy of `ρ t` and `ρ' t` at the arm played in round `t`, the expectation being
under the first law (`TauCeti.Bandit.klDiv_map_frestrictLe_envLaw`). The policy contributes
nothing: both laws draw every arm from the same kernel of the policy, and the chain rule for
relative entropy removes it at every round.

For two stochastic bandits `ν` and `ν'` with finitely many arms this is the **divergence
decomposition** `TauCeti.Bandit.klDiv_map_restrict_banditLaw`: the relative entropy of the laws of
the first `n` rounds is `∑ a, E_ν[pullCount a n] * klDiv (ν a) (ν' a)`, in `ℝ≥0∞` and with no
finiteness hypothesis. Combined with the Bretagnolle–Huber inequality it gives the
**two-bandit inequality** `TauCeti.Bandit.half_exp_neg_le_measureReal_add_measureReal_compl`: no
event of the first `n` rounds can be unlikely under both bandits unless the decomposition is
large. These are the first step of the lower bounds for regret.

## References

* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  Lemma 15.1 for the divergence decomposition and Theorem 14.2 for the inequality.
* A. Garivier, P. Ménard and G. Stoltz, *Explore first, exploit next: the true shape of regret in
  bandit problems*, Math. Oper. Res. **44** (2019), 377–399, the equality in (8).
-/

public section

open Finset MeasureTheory InformationTheory Preorder ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Bandit

variable {ι : Type*} [MeasurableSpace ι]

section Env

variable [MeasurableSpace.CountablyGenerated ι] (ρ ρ' : ℕ → Kernel ι ℝ)
  [∀ t, IsMarkovKernel (ρ t)] [∀ t, IsMarkovKernel (ρ' t)] (π : Policy ι)

/-- **Divergence decomposition for the law of the interaction.** For one policy and two
environments `ρ` and `ρ'`, the relative entropy of the laws of the history through round `n` is
the sum over the rounds `t ≤ n` of the relative entropy of `ρ t` and `ρ' t` at the arm of round
`t`, averaged under the law of the interaction with `ρ`. -/
theorem klDiv_map_frestrictLe_envLaw (n : ℕ) :
    klDiv ((envLaw ρ π).map (frestrictLe n)) ((envLaw ρ' π).map (frestrictLe n)) =
      ∑ t ∈ range (n + 1), ∫⁻ ω, klDiv (ρ t (ω t).1) (ρ' t (ω t).1) ∂envLaw ρ π := by
  induction n with
  | zero =>
    -- The history through round `0` is the arm and reward of round `0`.
    have h₀ := MeasurableEquiv.piUnique_comp_frestrictLe_zero (X := fun _ ↦ ι × ℝ)
    rw [← Measure.klDiv_map_measurableEquiv _ _ (MeasurableEquiv.piUnique fun _ : Iic 0 ↦ ι × ℝ),
      Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
      h₀, envLaw_map_eval_zero, envLaw_map_eval_zero,
      klDiv_compProd_right, ← envLaw_map_arm_zero ρ π,
      lintegral_map (Kernel.measurable_klDiv _ _) (by fun_prop), sum_range_one]
  | succ n ih =>
    -- Split the history through round `n + 1` into the history through round `n`, the arm of
    -- round `n + 1` and its reward, and apply the chain rule to the reward and then to the arm.
    let e := (MeasurableEquiv.IicProdSucc (X := fun _ ↦ ι × ℝ) n).symm.trans
      MeasurableEquiv.prodAssoc.symm
    have he : ⇑e ∘ frestrictLe (n + 1) =
        fun ω : ℕ → ι × ℝ ↦ ((frestrictLe n ω, (ω (n + 1)).1), (ω (n + 1)).2) := by
      rw [MeasurableEquiv.coe_trans, Function.comp_assoc,
        MeasurableEquiv.IicProdSucc_symm_comp_frestrictLe]
      rfl
    rw [← Measure.klDiv_map_measurableEquiv _ _ e,
      Measure.map_map e.measurable (measurable_frestrictLe _),
      Measure.map_map e.measurable (measurable_frestrictLe _), he,
      envLaw_map_history_arm_reward_succ, envLaw_map_history_arm_reward_succ,
      klDiv_compProd_eq_add_lintegral, envLaw_map_history_arm_succ, envLaw_map_history_arm_succ,
      klDiv_compProd_eq_add_lintegral, ih]
    simp only [klDiv_self, lintegral_zero, add_zero, Kernel.prodMkLeft_apply]
    rw [← envLaw_map_history_arm_succ ρ π n, sum_range_succ _ (n + 1)]
    exact congrArg _ (lintegral_map ((Kernel.measurable_klDiv _ _).comp measurable_snd)
      (by fun_prop))

end Env

section Bandit

variable [Countable ι] [MeasurableSingletonClass ι] [DecidableEq ι] [Fintype ι]
  (ν ν' : ι → ProbabilityMeasure ℝ) (π : Policy ι)

omit [DecidableEq ι] [Fintype ι] in
/-- The relative entropy of the laws of the first `n` rounds under two stochastic bandits is the
sum over the rounds `t < n` of the expected relative entropy of the reward laws of the arm of
round `t`, under the first bandit. -/
private theorem klDiv_map_restrict_banditLaw_eq_sum_range (n : ℕ) :
    klDiv ((banditLaw ν π).map (Finset.restrict (range n)))
        ((banditLaw ν' π).map (Finset.restrict (range n))) =
      ∑ t ∈ range n, ∫⁻ ω, klDiv (ν (ω t).1 : Measure ℝ) (ν' (ω t).1) ∂banditLaw ν π := by
  cases n with
  | zero =>
    -- There is only one history of `0` rounds, so both laws are the same point mass.
    obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure (banditLaw ν π)
    have hc : (Finset.restrict (range 0) : (ℕ → ι × ℝ) → _) =
        fun _ ↦ Finset.restrict (range 0) ω₀ :=
      funext fun ω ↦ funext fun i ↦ absurd i.property (by simp)
    rw [hc, Measure.map_const, Measure.map_const, measure_univ, measure_univ, one_smul,
      klDiv_self, range_zero, sum_empty]
  | succ n =>
    -- The first `n + 1` rounds are the history through round `n`, read in another order.
    have hsub : range (n + 1) ⊆ Iic n := (Nat.range_succ_eq_Iic n).subset
    have hsup : Iic n ⊆ range (n + 1) := (Nat.range_succ_eq_Iic n).symm.subset
    -- `frestrictLe n` is by definition the restriction to `Iic n`.
    have hIic : (Finset.restrict (Iic n) : (ℕ → ι × ℝ) → _) = frestrictLe n := (rfl)
    have hle (P P' : Measure (ℕ → ι × ℝ)) [IsFiniteMeasure P] [IsFiniteMeasure P']
        {s t : Finset ℕ} (hst : s ⊆ t) :
        klDiv (P.map (Finset.restrict s)) (P'.map (Finset.restrict s)) ≤
          klDiv (P.map (Finset.restrict t)) (P'.map (Finset.restrict t)) := by
      rw [← Finset.restrict₂_comp_restrict hst,
        ← Measure.map_map (Finset.measurable_restrict₂ hst) (Finset.measurable_restrict t),
        ← Measure.map_map (Finset.measurable_restrict₂ hst) (Finset.measurable_restrict t)]
      exact klDiv_map_le _ _ (Finset.measurable_restrict₂ hst)
    rw [le_antisymm (hle _ _ hsub) (hle _ _ hsup), hIic, banditLaw_def, banditLaw_def,
      klDiv_map_frestrictLe_envLaw]
    simp only [rewardKernel_apply]

/-- **Divergence decomposition.** For two stochastic bandits `ν` and `ν'` on finitely many arms
and one policy `π`, the relative entropy of the laws of the first `n` rounds is the sum over the
arms `a` of the expected pull count of `a` under `ν` times the relative entropy of `ν a` and
`ν' a`. The identity holds in `ℝ≥0∞`, with `0 * ∞ = 0`: an arm that is almost surely never played
does not contribute, whatever its two reward laws. -/
theorem klDiv_map_restrict_banditLaw (n : ℕ) :
    klDiv ((banditLaw ν π).map (Finset.restrict (range n)))
        ((banditLaw ν' π).map (Finset.restrict (range n))) =
      ∑ a, (∫⁻ ω, (pullCount a n ω : ℝ≥0∞) ∂banditLaw ν π) * klDiv (ν a : Measure ℝ) (ν' a) := by
  have hg : Measurable fun a : ι ↦ klDiv (ν a : Measure ℝ) (ν' a) := measurable_of_countable _
  have hpt (ω : ℕ → ι × ℝ) : ∑ t ∈ range n, klDiv (ν (ω t).1 : Measure ℝ) (ν' (ω t).1) =
      ∑ a, (pullCount a n ω : ℝ≥0∞) * klDiv (ν a : Measure ℝ) (ν' a) := by
    simp_rw [pullCount_eq_sum, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul,
      ite_mul, one_mul, zero_mul]
    rw [sum_comm]
    simp
  rw [klDiv_map_restrict_banditLaw_eq_sum_range]
  calc ∑ t ∈ range n, ∫⁻ ω, klDiv (ν (ω t).1 : Measure ℝ) (ν' (ω t).1) ∂banditLaw ν π
      = ∫⁻ ω, ∑ t ∈ range n, klDiv (ν (ω t).1 : Measure ℝ) (ν' (ω t).1) ∂banditLaw ν π :=
        (lintegral_finsetSum _ fun t _ ↦ hg.comp (by fun_prop)).symm
    _ = ∫⁻ ω, ∑ a, (pullCount a n ω : ℝ≥0∞) * klDiv (ν a : Measure ℝ) (ν' a) ∂banditLaw ν π := by
        simp_rw [hpt]
    _ = ∑ a, ∫⁻ ω, (pullCount a n ω : ℝ≥0∞) * klDiv (ν a : Measure ℝ) (ν' a) ∂banditLaw ν π :=
        lintegral_finsetSum _ fun a _ ↦ (by fun_prop : Measurable _).mul_const _
    _ = _ := sum_congr rfl fun a _ ↦ lintegral_mul_const _ (by fun_prop)

/-- **The two-bandit inequality.** For two stochastic bandits `ν` and `ν'` on finitely many arms,
one policy `π` and a finite value `D` of the divergence decomposition of the first `n` rounds,
every event `A` of the first `n` rounds, the preimage of a measurable set `B` of histories, has
`exp (-D) / 2 ≤ P_ν A + P_ν' Aᶜ`. -/
theorem half_exp_neg_le_measureReal_add_measureReal_compl {n : ℕ}
    (hD : ∑ a, (∫⁻ ω, (pullCount a n ω : ℝ≥0∞) ∂banditLaw ν π) *
      klDiv (ν a : Measure ℝ) (ν' a) ≠ ∞)
    {B : Set ((i : range n) → ι × ℝ)} (hB : MeasurableSet B) :
    Real.exp (-(∑ a, (∫⁻ ω, (pullCount a n ω : ℝ≥0∞) ∂banditLaw ν π) *
        klDiv (ν a : Measure ℝ) (ν' a)).toReal) / 2 ≤
      (banditLaw ν π).real (Finset.restrict (range n) ⁻¹' B) +
        (banditLaw ν' π).real (Finset.restrict (range n) ⁻¹' B)ᶜ := by
  have hm := Finset.measurable_restrict (X := fun _ : ℕ ↦ ι × ℝ) (range n)
  rw [← klDiv_map_restrict_banditLaw] at hD ⊢
  have h := half_exp_neg_klDiv_le_measureReal_add_measureReal_compl hD B
  rwa [map_measureReal_apply hm hB, map_measureReal_apply hm hB.compl, Set.preimage_compl] at h

end Bandit

end TauCeti.Bandit
