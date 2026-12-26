/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Posterior
public import TauCeti.Probability.MarkovChain.ChainPath

/-!
# Time reversal by posterior kernels

Consider a Markov chain with finite initial law on a nonempty standard Borel space.
At step `n < T` of the reversed path, write `t = T - n`. The kernel `reversedKernel μ P T n`
is Mathlib's `ProbabilityTheory.posterior` of the transition from `t - 1` to `t` with the
law at `t - 1` as prior. The joint law of these two states determines the reverse transition
up to a null set for the law at `t` (`chainPath_map_pair_pred_eq_compProd_iff`). At a state `x`
of positive mass at time `t`, Bayes' formula evaluates it: writing `q` for the forward marginals,
the reverse transition from `x` gives `y` the mass `q (t - 1) {y} * P (t - 1) y {x} / q t {x}`
(`reversedKernel_apply_singleton_eq_div`).

The reverse Markov property `chainPath_map_reverseIndex` from
`TauCeti.Probability.MarkovChain.ChainPath` gives the path law started from the terminal
marginal with these transitions (`chainPath_map_reverseIndex_eq_chainPath_reversedKernel`).
Any Markov versions of the posteriors give the same law
(`chainPath_map_reverseIndex_of_ae_eq_posterior`). Here `R t` takes the chain from `t` to
`t - 1`, following the convention of `TauCeti.Probability.forwardPath_reverse` for the
Gaussian noising chain.

If the same Markov kernel `κ` preserves the initial law `π` at every step, all marginals
are `π`. The reversed chain starts from `π` and uses the same posterior `κ†π` at every step
(`ProbabilityTheory.Kernel.chainPath_map_reverseIndex_of_invariant`). Indeed, the joint law
`π ⊗ₘ κ†π` is the forward joint law with the coordinates swapped.

For the finite stationary irreducible case see D. A. Levin and Y. Peres, with contributions
by E. L. Wilmer, *Markov Chains and Mixing Times*, second edition, §1.6, equation (1.32)
and Proposition 1.23, p. 14.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  (μ : Measure E) [IsFiniteMeasure μ] (P : ℕ → Kernel E E)

section Finite

variable [∀ n, IsFiniteKernel (P n)]

/-- The posterior of the forward kernel at `T - n - 1` under the marginal at that time.
For a Markov chain and `n < T`, it draws the state at `T - n - 1` given the state at `T - n`.
For `n ≥ T` the index truncates to zero and the path law does not use the kernel. -/
noncomputable def reversedKernel (T n : ℕ) : Kernel E E :=
  (P (T - n - 1))†(chainMarginal μ P (T - n - 1))

/-- The reverse transition uses the forward marginal before the corresponding step as prior. -/
theorem reversedKernel_def (T n : ℕ) :
    reversedKernel μ P T n = (P (T - n - 1))†(chainMarginal μ P (T - n - 1)) := (rfl)

/-- The posterior is Markov even when the forward kernels are only finite. -/
instance (T n : ℕ) : IsMarkovKernel (reversedKernel μ P T n) := by
  rw [reversedKernel_def]
  infer_instance

/-- **Bayes' formula for the reversed chain.** For `n < T`, at a state `x` of positive mass at
forward time `T - n`, the reverse transition gives `y` the forward joint mass of `y` at time
`T - n - 1` and `x` at time `T - n`, divided by the mass of `x`. -/
theorem reversedKernel_apply_singleton_eq_div {T n : ℕ} (hn : n < T) {x : E}
    (hx : chainMarginal μ P (T - n) {x} ≠ 0) (y : E) :
    reversedKernel μ P T n x {y} =
      chainMarginal μ P (T - n - 1) {y} * P (T - n - 1) y {x} / chainMarginal μ P (T - n) {x} := by
  have h : T - n - 1 + 1 = T - n := by omega
  have hx' : (P (T - n - 1) ∘ₘ chainMarginal μ P (T - n - 1)) {x} ≠ 0 := by
    rwa [← chainMarginal_succ, h]
  rw [reversedKernel_def, posterior_apply_singleton_eq_div hx', ← chainMarginal_succ, h]

end Finite

variable [∀ n, IsMarkovKernel (P n)]

/-- For `1 ≤ t ≤ T`, a finite kernel gives the joint law at times `t` and `t - 1` from the
time-`t` marginal exactly when it agrees almost everywhere for that marginal with the
posterior of the transition out of time `t - 1`. -/
theorem chainPath_map_pair_pred_eq_compProd_iff {T t : ℕ} (ht : 1 ≤ t) (hT : t ≤ T)
    {R : Kernel E E} [IsFiniteKernel R] :
    (chainPath μ P T).map (fun x ↦ (pathEval t hT x, pathEval (t - 1) ((t.sub_le 1).trans hT) x)) =
      chainMarginal μ P t ⊗ₘ R ↔
    R =ᵐ[chainMarginal μ P t] (P (t - 1))†(chainMarginal μ P (t - 1)) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp only [Nat.add_sub_cancel, chainMarginal_succ]
  rw [← Kernel.compProd_eq_iff, compProd_posterior_eq_map_swap,
    ← chainPath_map_pair_succ_swap μ P hT, eq_comm]
  simp only [pathEval_apply, Nat.add_sub_cancel]

/-- Markov kernels `R t` indexed by forward time can run the chain backwards if, for
`1 ≤ t ≤ T`, each agrees with the posterior almost everywhere for the law at time `t`. -/
theorem chainPath_map_reverseIndex_of_ae_eq_posterior (R : ℕ → Kernel E E)
    [∀ t, IsMarkovKernel (R t)] {T : ℕ}
    (hR : ∀ t, 1 ≤ t → t ≤ T →
      R t =ᵐ[chainMarginal μ P t] (P (t - 1))†(chainMarginal μ P (t - 1))) :
    (chainPath μ P T).map (reverseIndex T) =
      chainPath (chainMarginal μ P T) (fun n ↦ R (T - n)) T := by
  refine (chainPath_map_reverseIndex μ P (fun t ↦ R (t + 1)) ?_).trans ?_
  · intro t ht
    have h := hR (t + 1) t.succ_pos ht
    rw [Nat.add_sub_cancel, chainMarginal_succ] at h
    rw [chainMarginal_succ, Measure.compProd_congr h, compProd_posterior_eq_map_swap]
  -- The two indices `T - 1 - n + 1` and `T - n` agree only for steps before the horizon.
  · exact chainPath_congr _ fun n hn ↦ congrArg R (by omega)

/-- **The reverse Markov property.** The path read backwards from time `T` is distributed
as the chain started from its terminal marginal with the posterior transitions. -/
theorem chainPath_map_reverseIndex_eq_chainPath_reversedKernel (T : ℕ) :
    (chainPath μ P T).map (reverseIndex T) =
      chainPath (chainMarginal μ P T) (reversedKernel μ P T) T := by
  rw [funext (reversedKernel_def μ P T)]
  exact chainPath_map_reverseIndex_of_ae_eq_posterior μ P
    (fun t ↦ (P (t - 1))†(chainMarginal μ P (t - 1))) (fun _ _ _ ↦ .rfl)

end TauCeti.Probability

open TauCeti.Probability

namespace ProbabilityTheory.Kernel

variable {E : Type*} [MeasurableSpace E]

/-- **Time reversal of a stationary Markov chain.** On a nonempty standard Borel space,
if a Markov kernel `κ` preserves a finite measure `π`, the path law from `π` read backwards
through any horizon is the path law from `π` with transition kernel `κ†π`. -/
theorem chainPath_map_reverseIndex_of_invariant [StandardBorelSpace E] [Nonempty E]
    (κ : Kernel E E) [IsMarkovKernel κ] (π : Measure E) [IsFiniteMeasure π]
    (hκ : κ.Invariant π) (T : ℕ) :
    (chainPath π (fun _ ↦ κ) T).map (reverseIndex T) = chainPath π (fun _ ↦ κ†π) T := by
  rw [chainPath_map_reverseIndex π _ (fun _ ↦ κ†π) fun _ _ ↦ ?_, hκ.chainMarginal_eq]
  simpa only [hκ.chainMarginal_eq] using hκ.compProd_posterior_eq_map_swap.symm

end ProbabilityTheory.Kernel
