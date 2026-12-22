/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Examples.Cycle
import Mathlib.Tactic.FinCases

/-!
# Examples: two copies of the switching chain

The chain on `{0, 1} = Fin 2` that always switches is the finite cycle `cycleKernel 2`. These
examples work out its independent product with itself, `cycleKernel 2 ∥ₖ cycleKernel 2`.

* Two independent copies started at `0` and at `1` have not met by time `m`, for every `m`, with
  probability one. At every time their laws are at total variation distance `2`, so the coupling
  bound `tvDist ((κ ^ m) ∘ₘ δ₀) ((κ ^ m) ∘ₘ δ₁) ≤ 2 · P(τ > m)` of
  `ProbabilityTheory.Kernel.tvDist_pow_comp_le_parallelComp` is an equality `2 = 2 · 1`. Any two
  realizations started at `0` and at `1`, independent or not, almost surely never meet.
* Started from the product of the uniform invariant law with itself, the two copies start together
  with probability `1/2` and otherwise never meet.
* The switching chain is irreducible but has period `2`, and its product with itself is not
  irreducible: `(0, 1)` and `(1, 0)` only reach each other, and never reach the diagonal. So the
  aperiodicity hypothesis of `ProbabilityTheory.Kernel.IsAperiodic.isIrreducible_parallelComp`
  cannot be dropped.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §1.8.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace TauCeti.Examples.SwitchingChain

-- The chain always switches: from `0` it moves to `1`, and from `1` to `0`.
example : cycleKernel 2 0 = Measure.dirac 1 ∧ cycleKernel 2 1 = Measure.dirac 0 := by
  simp

/-! ### Two copies started at `0` and at `1` -/

-- Two independent copies started at `0` and at `1` have not met by time `m`, for every `m`.
example (m : ℕ) :
    (markovChainLaw ((Measure.dirac (0 : Fin 2)).prod (Measure.dirac 1))
      (cycleKernel 2 ∥ₖ cycleKernel 2)).real {ω | ∀ k ≤ m, (ω k).1 ≠ (ω k).2} = 1 := by
  simp [measureReal_def, Measure.dirac_prod_dirac]

-- At every time the two copies are at total variation distance `2`, the largest possible value.
example (m : ℕ) :
    tvDist ((cycleKernel 2 ^ m) ∘ₘ Measure.dirac 0) ((cycleKernel 2 ^ m) ∘ₘ Measure.dirac 1) =
      2 := by
  simp

-- The coupling bound `tvDist ≤ 2 · P(τ > m)` is attained at every time `m`.
example (m : ℕ) :
    tvDist ((cycleKernel 2 ^ m) ∘ₘ Measure.dirac 0) ((cycleKernel 2 ^ m) ∘ₘ Measure.dirac 1) =
      2 * (markovChainLaw ((Measure.dirac (0 : Fin 2)).prod (Measure.dirac 1))
        (cycleKernel 2 ∥ₖ cycleKernel 2)).real {ω | ∀ k ≤ m, (ω k).1 ≠ (ω k).2} := by
  simp [measureReal_def, Measure.dirac_prod_dirac]

-- Any two realizations started at `0` and at `1`, independent or not, almost surely never meet.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℕ → Fin 2}
    (hX : HasLaw X (markovChainLaw (Measure.dirac 0) (cycleKernel 2)) P)
    (hY : HasLaw Y (markovChainLaw (Measure.dirac 1) (cycleKernel 2)) P) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, X ω k ≠ Y ω k :=
  hX.ae_forall_ne_cycleKernel hY (by decide)

/-! ### Two copies started from the invariant law -/

-- Started from the product `π ⊗ π` of the uniform invariant law, the two copies start together
-- with probability `1/2`, and otherwise never meet.
example (m : ℕ) :
    (markovChainLaw ((uniformOn (Set.univ : Set (Fin 2))).prod (uniformOn Set.univ))
      (cycleKernel 2 ∥ₖ cycleKernel 2)).real {ω | ∀ k ≤ m, (ω k).1 ≠ (ω k).2} = 1 / 2 := by
  have hoff : {p : Fin 2 × Fin 2 | p.1 ≠ p.2} = {0} ×ˢ {1} ∪ {1} ×ˢ {0} := by
    ext p
    fin_cases p <;> simp
  rw [measureReal_def, markovChainLaw_cycleKernel_parallelComp_self_setOf_forall_ne, hoff,
    measure_union (by simp) (by measurability), Measure.prod_prod, Measure.prod_prod]
  simp [uniformOn_univ, ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel]

/-! ### The product chain is not irreducible -/

-- The states `(0, 1)` and `(1, 0)` only reach each other.
example : (cycleKernel 2 ∥ₖ cycleKernel 2).communicatingClass (0, 1) = {(0, 1), (1, 0)} := by
  ext q
  simp only [cycleKernel_parallelComp_self_communicatingClass, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  revert q
  decide

-- From `(0, 1)` the product chain never reaches the diagonal.
example : ¬ (cycleKernel 2 ∥ₖ cycleKernel 2).Reaches (0, 1) (0, 0) ∧
    ¬ (cycleKernel 2 ∥ₖ cycleKernel 2).Reaches (0, 1) (1, 1) := by
  simp

-- The switching chain is irreducible with period `2`, and its product with itself is not
-- irreducible.
example : Kernel.IsIrreducible Measure.count (cycleKernel 2) ∧ (cycleKernel 2).period 0 = 2 ∧
    ¬ Kernel.IsIrreducible Measure.count (cycleKernel 2 ∥ₖ cycleKernel 2) := by
  refine ⟨inferInstance, ?_⟩
  simp

end TauCeti.Examples.SwitchingChain
