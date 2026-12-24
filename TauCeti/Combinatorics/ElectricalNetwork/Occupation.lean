/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.RandomWalk
public import TauCeti.Probability.MarkovChain.Occupation.Stopped

/-!
# Expected visits before a return on an electrical network

Consider a finite connected network with measurable singletons and positive total weight.
Let `T` be a stopping time such that almost surely, whenever `T` is finite, the walk is
back at its start at `T`. The expected number of visits to each vertex strictly before `T`
is its stationary mass times the mean of `T`, even when that mean is infinite.
On a loopless singleton the walk stays put but `stationaryMeasure` is zero.

See Levin and Peres, *Markov chains and mixing times*, second edition, Lemma 10.5
and Remark 10.6, equation (10.13).
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
  (N : ElectricalNetwork V)

/-- On a finite connected network with measurable singletons and positive total weight,
suppose that almost surely, whenever the stopping time `T` is finite, the walk is back
at its start `a` at `T`. The expected number of visits to `x` strictly before `T` is the
stationary mass of `x` times the mean of `T`. With `a` given, preconnectedness is
equivalent to connectedness. -/
theorem lintegral_encard_before_eq_stationaryMeasure_mul (hN : N.graph.Preconnected)
    (hpos : 0 < N.totalWeight) {a : V} {T : (ℕ → V) → WithTop ℕ}
    (hT : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => V)) T)
    (hret : ∀ᵐ ω ∂markovChainLaw (Measure.dirac a) N.walk, ∀ n : ℕ, T ω = n → ω n = a)
    (x : V) :
    ∫⁻ ω, ({n : ℕ | (n : WithTop ℕ) < T ω ∧ ω n = x}.encard : ℝ≥0∞)
        ∂markovChainLaw (Measure.dirac a) N.walk =
      N.stationaryMeasure {x} *
        ∫⁻ ω, ENat.toENNReal (T ω) ∂markovChainLaw (Measure.dirac a) N.walk := by
  have hirr := N.isIrreducible_walk hN
  have hprob := N.isProbabilityMeasure_stationaryMeasure hpos
  have hr : ∀ᵐ ω ∂markovChainLaw (Measure.dirac a) N.walk, ∀ n : ℕ, T ω = n → ω n = ω 0 := by
    filter_upwards [hret, markovChainLaw_dirac_ae_apply_zero N.walk a] with ω h h₀ n hn
    exact (h n hn).trans h₀.symm
  have h := N.walk.occupationMeasure_eq_lintegral_smul_of_returns N.invariant_walk hT hr
  simpa only [Measure.occupationMeasure_apply_eq_lintegral_encard
    (X := fun n (ω : ℕ → V) => ω n) (τ := T) (fun n => (measurable_pi_apply n).aemeasurable)
    (fun _ => (measurableSet_lt measurable_const hT.measurable').nullMeasurableSet)
    (measurableSet_singleton x), smul_apply, smul_eq_mul, Set.mem_singleton_iff,
    and_comm, mul_comm] using congrArg (fun μ : Measure V => μ {x}) h

end TauCeti.ElectricalNetwork
