/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Cylinder
public import TauCeti.Probability.MarkovChain.Examples.Cycle

/-!
# Examples: cylinder probabilities of the three-cycle

Worked values of the cylinder formula `MeasureTheory.Measure.markovChainLaw_setOf_forall_apply_eq`
for the deterministic cycle `0 → 1 → 2 → 0`, that is `TauCeti.Probability.cycleKernel 3`. For
nondecreasing times `t 0 ≤ … ≤ t k`, the formula computes the probability that the chain is at
`w 0, …, w k` at those times as the time-`t 0` weight of `w 0` times the product of the multi-step
weights `(κ ^ (t (i + 1) - t i)) (w i) {w (i + 1)}` over the gaps between consecutive listed times.

* Started at `0`, the chain is at `0`, `2` and `0` at the times `0 < 2 < 3` with probability one.
  The formula computes this probability as `1 · p₂(0, 2) · p₁(2, 0) = 1 · 1 · 1`.
* Multiplying instead the one-step weights `κ y {y'}` between consecutive listed times gives
  `κ 0 {2} · κ 2 {0} = 0`, not the probability `1`: over a gap of length `d` the weight must be the
  `d`-step weight.
* At these times the cylinder probabilities of all triples of states form the point mass at
  `(0, 2, 0)`. From an arbitrary initial measure `ν`, the cylinder of `(0, 2, 0)` has mass `ν {0}`.
* Every process on an arbitrary measure space whose path has the law of the three-cycle started at
  `0` is at `0`, `2` and `0` at the times `0`, `2` and `3` with probability one.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §1.1, Theorem 1.1.3.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace TauCeti.Examples.CylinderProbability

-- Started at `0`, the three-cycle is at `0`, `2` and `0` at the times `0`, `2` and `3` with
-- probability one.
example : markovChainLaw (Measure.dirac 0) (cycleKernel 3)
    {x | x 0 = 0 ∧ x 2 = 2 ∧ x 3 = 0} = 1 := by
  simp

-- The cylinder formula at the times `0 ≤ 2 ≤ 3` and the states `0, 2, 0`: the time-`0` weight of
-- `0`, times the two-step weight from `0` to `2`, times the one-step weight from `2` to `0`.
example : markovChainLaw (Measure.dirac 0) (cycleKernel 3)
    {x | ∀ i, x (![0, 2, 3] i) = ![0, 2, 0] i} =
      ((cycleKernel 3 ^ 0 : Kernel (Fin 3) (Fin 3)) ∘ₘ Measure.dirac 0) {0} *
        ((cycleKernel 3 ^ 2 : Kernel (Fin 3) (Fin 3)) 0 {2} *
          (cycleKernel 3 ^ 1 : Kernel (Fin 3) (Fin 3)) 2 {0}) := by
  rw [Measure.markovChainLaw_setOf_forall_apply_eq _ _ 2 (Fin.monotone_iff_le_succ.2 (by decide)),
    Fin.prod_univ_two]
  simp

-- Each factor of the formula is one, so the formula returns the probability one.
example : ((cycleKernel 3 ^ 0 : Kernel (Fin 3) (Fin 3)) ∘ₘ Measure.dirac 0) {0} = 1 ∧
    (cycleKernel 3 ^ 2 : Kernel (Fin 3) (Fin 3)) 0 {2} = 1 ∧
    (cycleKernel 3 ^ 1 : Kernel (Fin 3) (Fin 3)) 2 {0} = 1 := by
  rw [cycleKernel_pow_comp_dirac]
  simp

-- Multiplying the one-step weights between consecutive listed times gives zero instead.
example : cycleKernel 3 0 {2} * cycleKernel 3 2 {0} = 0 := by
  simp

-- So the one-step product differs from the probability of the cylinder.
example : markovChainLaw (Measure.dirac 0) (cycleKernel 3)
      {x | x 0 = 0 ∧ x 2 = 2 ∧ x 3 = 0} ≠
    (Measure.dirac 0 : Measure (Fin 3)) {0} * (cycleKernel 3 0 {2} * cycleKernel 3 2 {0}) := by
  simp

-- At the times `0, 2, 3`, the cylinder probabilities of all triples of states form the point mass
-- at `(0, 2, 0)`.
example (w : Fin 3 → Fin 3) :
    markovChainLaw (Measure.dirac 0) (cycleKernel 3) {x | ∀ i, x (![0, 2, 3] i) = w i} =
      if w = ![0, 2, 0] then 1 else 0 := by
  simp [Set.indicator_apply, funext_iff, Fin.forall_fin_succ, eq_comm]

-- From an arbitrary initial measure `ν`, the cylinder of `(0, 2, 0)` at the times `0, 2, 3` has
-- mass `ν {0}`, the time-`0` factor of the formula.
example (ν : Measure (Fin 3)) :
    markovChainLaw ν (cycleKernel 3) {x | x 0 = 0 ∧ x 2 = 2 ∧ x 3 = 0} = ν {0} := by
  rw [markovChainLaw_cycleKernel, Measure.map_apply (by fun_prop) (by measurability)]
  simp

-- Every process whose path has the law of the three-cycle started at `0` is at `0`, `2` and `0`
-- at the times `0`, `2` and `3` with probability one.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Fin 3}
    (h : HasLaw (fun ω n => X n ω) (markovChainLaw (Measure.dirac 0) (cycleKernel 3)) μ) :
    μ {ω | X 0 ω = 0 ∧ X 2 ω = 2 ∧ X 3 ω = 0} = 1 := by
  have ht : Monotone ![(0 : ℕ), 2, 3] := Fin.monotone_iff_le_succ.2 (by decide)
  have h' := h.measure_setOf_forall_eq_markovChainLaw _ _ 2 ht ![0, 2, 0]
  -- Fold the product back into the cylinder probability of the chain, which its path law gives.
  rw [← Measure.markovChainLaw_setOf_forall_apply_eq _ _ 2 ht] at h'
  simpa [Fin.forall_fin_succ] using h'

end TauCeti.Examples.CylinderProbability
