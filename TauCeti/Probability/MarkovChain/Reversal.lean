/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.ChainPath
public import Mathlib.Probability.Kernel.Posterior

/-!
# Uniqueness of reverse transition kernels

For a finite initial law and time-dependent Markov kernels, `reversedKernel μ P T n` is the
posterior of the forward transition at time `T - n - 1` under its forward marginal. The chain
started at the terminal marginal with these kernels has the forward marginals in reverse order.

The two-time laws of the forward chain determine any proposed reverse kernels almost
everywhere for the corresponding marginals. Consequently they determine the entire law of
the chain built from those kernels, despite the freedom at states of zero marginal mass.
This is a uniqueness result for the candidate reversed chain; identifying it with the
time reversal of the forward path law requires the reverse Markov property.

The construction uses Mathlib's posterior kernels and their almost-everywhere uniqueness
`ProbabilityTheory.ae_eq_posterior_of_compProd_eq`.
-/

public section

open MeasureTheory ProbabilityTheory Finset

namespace TauCeti.Probability

variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  (μ : Measure E) [IsFiniteMeasure μ] (P : ℕ → Kernel E E) [∀ n, IsMarkovKernel (P n)]

/-- The reverse transition at horizon `T`, from forward time `T - n` to `T - n - 1`, is the
posterior under the law at the earlier forward time. Only `n < T` is used by the path law. -/
noncomputable def reversedKernel (T n : ℕ) : Kernel E E :=
  (P (T - n - 1))†(chainMarginal μ P (T - n - 1))

/-- The reverse kernels are the posteriors under the forward marginals. -/
theorem reversedKernel_def (T n : ℕ) :
    reversedKernel μ P T n = (P (T - n - 1))†(chainMarginal μ P (T - n - 1)) := (rfl)

instance (T n : ℕ) : IsMarkovKernel (reversedKernel μ P T n) := by
  rw [reversedKernel_def]
  infer_instance

/-- The chain started at the terminal marginal with the posterior transitions has the
forward marginals in reverse order, through the specified horizon. -/
@[simp]
theorem chainMarginal_reversedKernel {T n : ℕ} (hn : n ≤ T) :
    chainMarginal (chainMarginal μ P T) (reversedKernel μ P T) n =
      chainMarginal μ P (T - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [chainMarginal_succ, ih (by omega), reversedKernel_def]
    have htime : T - n = T - n - 1 + 1 := by omega
    have hnext : chainMarginal μ P (T - n) =
        P (T - n - 1) ∘ₘ chainMarginal μ P (T - n - 1) := by
      conv_lhs => rw [htime, chainMarginal_succ]
    rw [hnext, posterior_comp_self]
    simp only [Nat.sub_sub]

/-- If the joint law of the states at forward times `t` and `t - 1` factors through a finite
kernel `R`, then `R` is the posterior of the forward transition almost everywhere for the
time-`t` marginal. This determines reverse kernels up to null sets of that marginal. -/
theorem ae_eq_posterior_of_chainPath_map_pair_eq {T t : ℕ} (ht : 1 ≤ t) (htT : t ≤ T)
    {R : Kernel E E} [IsFiniteKernel R]
    (hR : (chainPath μ P T).map (fun x ↦
      (pathEval t htT x, pathEval (t - 1) (by omega) x)) = chainMarginal μ P t ⊗ₘ R) :
    R =ᵐ[chainMarginal μ P t] (P (t - 1))†(chainMarginal μ P (t - 1)) := by
  have hpair := congrArg (fun ν : Measure (E × E) ↦ ν.map Prod.swap)
    (chainPath_map_pair_succ μ P (T := T) (t := t - 1) (by omega))
  rw [Measure.map_map measurable_swap (by fun_prop)] at hpair
  have htime : t - 1 + 1 = t := by omega
  simp only [Function.comp_def, Prod.swap_prod_mk, pathEval_apply, htime] at hpair
  simp only [pathEval_apply] at hR
  rw [hR] at hpair
  have h := ae_eq_posterior_of_compProd_eq (κ := P (t - 1))
    (μ := chainMarginal μ P (t - 1)) (η := R) (by
      rw [← chainMarginal_succ, htime]
      exact hpair)
  rwa [← chainMarginal_succ, htime] at h

/-- Any Markov kernels with the reversed consecutive-state laws produce the same candidate
reversed chain law as the posterior kernels. Values on marginal null sets and transitions
after the horizon have no effect on that law. -/
theorem chainPath_eq_chainPath_reversedKernel {T : ℕ} (R : ℕ → Kernel E E)
    [∀ t, IsMarkovKernel (R t)]
    (hR : ∀ t (ht : 1 ≤ t) (htT : t ≤ T),
      (chainPath μ P T).map (fun x ↦
        (pathEval t htT x, pathEval (t - 1) (by omega) x)) = chainMarginal μ P t ⊗ₘ R t) :
    chainPath (chainMarginal μ P T) (fun n ↦ R (T - n)) T =
      chainPath (chainMarginal μ P T) (reversedKernel μ P T) T := by
  symm
  apply chainPath_congr
  intro n hn
  rw [chainMarginal_reversedKernel μ P (by omega), reversedKernel_def]
  exact (ae_eq_posterior_of_chainPath_map_pair_eq μ P (by omega) (by omega)
    (hR (T - n) (by omega) (by omega))).symm

end TauCeti.Probability
