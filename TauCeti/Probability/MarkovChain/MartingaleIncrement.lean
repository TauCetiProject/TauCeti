/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Matrix.Transition
public import TauCeti.Probability.Process.Markov.Chain
public import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.CentralLimitTheorem.Gordin.Basic
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.Martingale.Difference.Series

/-!
# Moments of the martingale increments of a finite Markov chain

Let `κ` be a Markov kernel on a finite state space with transition matrix `P`, and `g` a real
function of the state. Along the chain, from every finite initial measure, the increments
`g (X (j + 1)) - (P g) (X j)` are martingale differences
(`MeasureTheory.Measure.condExp_sub_transitionMatrix_mulVec_markovChainLaw`). So they have mean zero
and are orthogonal, and the second moment of the `j`-th one is the mean of `Var[g; κ x]` under the
law of `X j`. This file states these facts for the path law. They need no stationary law.

## Main results

* `TauCeti.Probability.memLp_comp_eval_eval`: a function of two coordinates of the path is in every
  `Lᵖ`, for every finite path measure.
* `ProbabilityTheory.Kernel.integral_sub_transitionMatrix_mulVec_markovChainLaw`: the increments
  have mean zero.
* `ProbabilityTheory.Kernel.integral_sum_sub_eq_of_poisson`: for a solution of the Poisson equation
  the mean of the centred sum after a burn-in is the mean of the boundary term.
* `ProbabilityTheory.Kernel.integral_sq_sum_sub_transitionMatrix_mulVec_markovChainLaw`: the second
  moment of the sum of the first `n` increments is the mean of `∑_{j < n} Var[g; κ (X j)]`.
* `ProbabilityTheory.Kernel.integral_sq_sum_add_sub_transitionMatrix_mulVec_markovChainLaw`: the
  second moment of the sum of the increments at the times `B, …, B + n - 1`, through the laws of the
  states at these times.

## References

* M. I. Gordin, The central limit theorem for stationary processes, *Soviet Mathematics Doklady*
  10 (1969), 1174–1176.
-/

public section

open Finset MeasureTheory TauCeti.Probability
open scoped ENNReal Matrix

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  (κ : Kernel S S) [IsMarkovKernel κ] (ν : Measure S) [IsFiniteMeasure ν]

omit [Fintype S] in
/-- For a process with values in a finite space, under any finite path measure, every function of
two coordinates of the path is in every `Lᵖ`. -/
theorem _root_.TauCeti.Probability.memLp_comp_eval_eval [Finite S] {μ : Measure (ℕ → S)}
    [IsFiniteMeasure μ] {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} (F : S × S → E) (i j : ℕ) :
    MemLp (fun ω : ℕ → S ↦ F (ω i, ω j)) p μ :=
  MemLp.comp_of_map (f := fun ω : ℕ → S ↦ (ω i, ω j)) (g := F) .of_discrete
    ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable

/-- The martingale increments `g (X (j + 1)) - (P g) (X j)` of a finite chain have mean zero. -/
theorem integral_sub_transitionMatrix_mulVec_markovChainLaw (g : S → ℝ) (j : ℕ) :
    ∫ ω, (g (ω (j + 1)) - (κ.transitionMatrix *ᵥ g) (ω j)) ∂markovChainLaw ν κ = 0 := by
  rw [← integral_condExp (Filtration.piLE.le j), integral_congr_ae
    (Measure.condExp_sub_transitionMatrix_mulVec_markovChainLaw κ ν g j)]
  simp

/-- **The mean of a centred sum along a chain.** If `g` solves the Poisson equation
`g - P g = f - m`, then the mean of `∑_{j < n} (f (X (B + j)) - m)` is the mean of the boundary term
`g (X B) - g (X (B + n))`, from every finite initial measure and after every burn-in `B`. -/
theorem integral_sum_sub_eq_of_poisson {f g : S → ℝ} {m : ℝ}
    (hg : ∀ x, g x - (κ.transitionMatrix *ᵥ g) x = f x - m) (B n : ℕ) :
    ∫ ω, ∑ j ∈ range n, (f (ω (B + j)) - m) ∂markovChainLaw ν κ =
      ∫ ω, (g (ω B) - g (ω (B + n))) ∂markovChainLaw ν κ := by
  have hi (F : S × S → ℝ) (i j : ℕ) :
      Integrable (fun ω : ℕ → S ↦ F (ω i, ω j)) (markovChainLaw ν κ) :=
    (memLp_comp_eval_eval F i j).integrable le_rfl
  have hM (j : ℕ) := hi (fun p ↦ g p.2 - (κ.transitionMatrix *ᵥ g) p.1) (B + j) (B + (j + 1))
  simp only [fun ω : ℕ → S ↦ κ.sum_range_sub_eq_of_poisson hg (fun j ↦ ω (B + j)) n]
  have h0 := (integral_finsetSum (range n) fun j _ ↦ hM j).trans (sum_eq_zero fun j _ ↦
    κ.integral_sub_transitionMatrix_mulVec_markovChainLaw ν g (B + j))
  refine (integral_add (integrable_finsetSum _ fun j _ ↦ hM j)
    (hi (fun p ↦ g p.1 - g p.2) B (B + n))).trans ?_
  exact (congrArg (· + _) h0).trans (zero_add _)

/-- **The second moment of the sum of the martingale increments of a chain.** The increments
`g (X (j + 1)) - (P g) (X j)` are orthogonal, and the second moment of the sum of the first `n` of
them is the mean of the summed variances of `g` under the rows `κ (X j)`. -/
theorem integral_sq_sum_sub_transitionMatrix_mulVec_markovChainLaw (g : S → ℝ) (n : ℕ) :
    ∫ ω, (∑ j ∈ range n, (g (ω (j + 1)) - (κ.transitionMatrix *ᵥ g) (ω j))) ^ 2
        ∂markovChainLaw ν κ =
      ∫ ω, ∑ j ∈ range n, Var[g; κ (ω j)] ∂markovChainLaw ν κ := by
  have hm (j : ℕ) : StronglyMeasurable[Filtration.piLE (j + 1)]
      fun ω : ℕ → S ↦ g (ω (j + 1)) - (κ.transitionMatrix *ᵥ g) (ω j) :=
    (((measurable_of_finite g).comp (Filtration.adapted_piLE (j + 1))).sub
      ((measurable_of_finite (κ.transitionMatrix *ᵥ g)).comp ((Filtration.adapted_piLE j).mono
        (Filtration.piLE.mono j.le_succ) le_rfl))).stronglyMeasurable
  rw [TauCeti.MeasureTheory.integral_sq_sum_range_of_condExp_eq_zero hm
    (fun j ↦ memLp_comp_eval_eval
      (fun p ↦ g p.2 - (κ.transitionMatrix *ᵥ g) p.1) j (j + 1))
    (Measure.condExp_sub_transitionMatrix_mulVec_markovChainLaw κ ν g) n,
    integral_finsetSum _ fun j _ ↦
      (memLp_comp_eval_eval (fun p ↦ Var[g; κ p.1]) j j).integrable le_rfl]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← integral_condExp (Filtration.piLE.le j), integral_congr_ae
    (Measure.condExp_sub_transitionMatrix_mulVec_sq_markovChainLaw κ ν g j)]

/-- The second moment of the sum of the martingale increments at the times `B, …, B + n - 1` is the
sum of the means of `Var[g; κ x]` under the laws of the states at these times. -/
theorem integral_sq_sum_add_sub_transitionMatrix_mulVec_markovChainLaw (g : S → ℝ) (B n : ℕ) :
    ∫ ω, (∑ j ∈ range n, (g (ω (B + (j + 1))) - (κ.transitionMatrix *ᵥ g) (ω (B + j)))) ^ 2
        ∂markovChainLaw ν κ =
      ∑ j ∈ range n, ∫ x, Var[g; κ x] ∂((κ ^ (B + j) : Kernel S S) ∘ₘ ν) := by
  -- Shift the path by `B`, so that the sum starts at time `0`.
  have hg (h : S → ℝ) (j : ℕ) : Measurable fun ω : ℕ → S ↦ h (ω j) :=
    (measurable_of_finite h).comp (measurable_pi_apply j)
  have hM : Measurable fun ω : ℕ → S ↦
      ∑ j ∈ range n, (g (ω (j + 1)) - (κ.transitionMatrix *ᵥ g) (ω j)) :=
    Finset.measurable_sum _ fun j _ ↦ (hg _ _).sub (hg _ _)
  have h := κ.integral_sq_sum_sub_transitionMatrix_mulVec_markovChainLaw
    ((κ ^ B : Kernel S S) ∘ₘ ν) g n
  rw [integral_finsetSum _ fun j _ ↦ (memLp_comp_eval_eval
      (fun p ↦ Var[g; κ p.1]) j j).integrable le_rfl,
    ← Measure.markovChainLaw_map_shift_iterate ν κ B,
    integral_map (measurable_shift_iterate B).aemeasurable
      (hM.pow_const 2).aestronglyMeasurable] at h
  simp only [shift_iterate_apply, add_comm _ B] at h
  rw [h, Measure.markovChainLaw_map_shift_iterate ν κ B]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← integral_map (φ := fun ω : ℕ → S ↦ ω j) (f := fun x ↦ Var[g; κ x])
      (measurable_pi_apply j).aemeasurable (measurable_of_finite _).aestronglyMeasurable,
    Measure.markovChainLaw_map_eval, Measure.comp_assoc, ← Kernel.pow_add, add_comm j B]

end ProbabilityTheory.Kernel
