/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Invariance
public import TauCeti.Probability.MarkovChain.Examples.Cycle
public import TauCeti.Probability.MarkovChain.RatioLimit

/-!
# Examples: time averages of Markov chains on two states

Worked cases of the ergodic theorem
`ProbabilityTheory.Kernel.Invariant.ae_tendsto_inv_smul_sum_range_markovChainLaw` for the
indicator `f` of the state `0` of `Fin 2`, whose mean under the uniform law is `1/2`.

* The chain that exchanges the two states, `cycleKernel 2`, is irreducible with the uniform law
  invariant. From every initial law the time averages of `f` tend to `1/2` almost surely, although
  the law at time `k`, started at `0`, is the point mass at `k mod 2` and does not converge: its
  total variation distance to the uniform law is `1` at every time.
* The identity kernel is not irreducible, and every law is invariant for it, the uniform one
  included. Started at `0`, the chain stays there, and the time averages of `f` tend to
  `f 0 = 1`, not to the uniform mean `1/2`. So irreducibility cannot be dropped from the ergodic
  theorem.

## References

* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, American
  Mathematical Society, 2017, Theorem C.1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology TauCeti TauCeti.Probability
open scoped Fin.NatCast

namespace TauCeti.Examples.ErgodicTheorem

/-! ### The exchange chain -/

-- From every initial law, the time averages of the indicator of `0` tend to `1/2` almost surely.
example (ν : Measure (Fin 2)) :
    ∀ᵐ ω ∂markovChainLaw ν (cycleKernel 2),
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ •
        ∑ k ∈ Finset.range n, ({0} : Set (Fin 2)).indicator (1 : Fin 2 → ℝ) (ω k))
        atTop (𝓝 (1 / 2)) := by
  have hmean : ∫ x, ({0} : Set (Fin 2)).indicator (1 : Fin 2 → ℝ) x
      ∂uniformOn (Set.univ : Set (Fin 2)) = 1 / 2 := by
    rw [integral_indicator_one (measurableSet_singleton 0)]
    simp [measureReal_def, uniformOn_univ]
  simpa only [hmean] using
    (cycleKernel_invariant_uniformOn 2).ae_tendsto_inv_smul_sum_range_markovChainLaw
      (f := ({0} : Set (Fin 2)).indicator (1 : Fin 2 → ℝ)) Integrable.of_finite ν

-- Started at `0`, the law at time `k` is the point mass at `k mod 2`.
example (k : ℕ) :
    (cycleKernel 2 ^ k) ∘ₘ Measure.dirac 0 = Measure.dirac (k : Fin 2) := by
  simp

-- Its total variation distance to the invariant uniform law is `1` at every time.
example (k : ℕ) :
    tvDist ((cycleKernel 2 ^ k) ∘ₘ Measure.dirac 0)
      (uniformOn (Set.univ : Set (Fin 2))) = 1 := by
  rw [cycleKernel_tvDist_uniformOn]
  norm_num

/-! ### The identity kernel -/

-- Every law is invariant for the identity kernel; the uniform law gives the indicator of `0`
-- the mean `1/2`.
example : (Kernel.id : Kernel (Fin 2) (Fin 2)).Invariant (uniformOn Set.univ) ∧
    ∫ x, ({0} : Set (Fin 2)).indicator (1 : Fin 2 → ℝ) x
      ∂uniformOn (Set.univ : Set (Fin 2)) = 1 / 2 := by
  refine ⟨Kernel.Invariant.id _, ?_⟩
  rw [integral_indicator_one (measurableSet_singleton 0)]
  simp [measureReal_def, uniformOn_univ]

-- Started at `0`, the time averages of the indicator of `0` tend to `1`, its value at the
-- starting state, and not to the uniform mean `1/2`.
example : ∀ᵐ ω ∂markovChainLaw (Measure.dirac (0 : Fin 2)) Kernel.id,
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ •
      ∑ k ∈ Finset.range n, ({0} : Set (Fin 2)).indicator (1 : Fin 2 → ℝ) (ω k))
      atTop (𝓝 1) := by
  have hid : (Kernel.id : Kernel (Fin 2) (Fin 2)) = Kernel.deterministic id measurable_id :=
    Kernel.ext fun a => by rw [Kernel.id_apply, Kernel.deterministic_apply, id_eq]
  simp only [hid, markovChainLaw_dirac_deterministic measurable_id, ae_dirac_eq, eventually_pure]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  simp [Nat.cast_ne_zero.mpr hn]

end TauCeti.Examples.ErgodicTheorem
