/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Coupling.Basic
public import TauCeti.Probability.MarkovChain.Mixing
import TauCeti.MeasureTheory.Measure.TotalVariation.Coupling

/-!
# Mixing bounds from Markovian couplings

A Markovian coupling `η` of a kernel `κ` bounds the worst-case distances of `κ`. If, for every pair
of starting states `(x, y)`, the coordinates of the chain of `η` differ at time `t` with
probability at most `r`, then the worst-case distance between starts `κ.tvBetweenStarts t` is at
most `r`; for an invariant probability measure `π` on a finite space with measurable singletons,
so is the distance to stationarity `κ.tvToStationary π t`. For a coalescing coupling
(`ProbabilityTheory.Kernel.coalescingCoupling`) the probability of differing at time `t` is the
probability that the coupling time exceeds `t`.

A grand coupling runs the chains from all starting states on one probability space at once. Seen
at time `t`, it is a random self-map `X` of the state space whose value `X x` at each state has law
`(κ ^ t) x`. The distance between starts is then at most the probability that `X` is not
constant, that is, that the chains from some two states differ at time `t`. For a grand coupling
whose chains stay together once they meet, this is the probability that some two of them have not
met by time `t`. The forward and backward compositions of a random mapping representation are such
random maps, which is how this bound reaches coupling from the past.

## Main statements

* `ProbabilityTheory.Kernel.tvBetweenStarts_le_of_isMarkovCoupling`: the bound on the distance
  between starts.
* `ProbabilityTheory.Kernel.tvToStationary_le_of_isMarkovCoupling`: the bound on the distance to
  stationarity.
* `ProbabilityTheory.Kernel.tvBetweenStarts_le_measureReal_exists_apply_ne`: the bound on the
  distance between starts by a grand coupling.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Theorem 5.4 and Corollary 5.5.
-/

public section

open MeasureTheory

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α] {κ : Kernel α α} {η : Kernel (α × α) (α × α)}
  {π : Measure α} {t : ℕ} {r : ℝ}

/-- **Coupling bound on the distance between starts.** If `η` is a Markovian coupling of `κ` and,
from every pair of states, its coordinates differ at time `t` with probability at most `r`, then
the worst-case distance between the `t`-step laws of `κ` is at most `r`. -/
theorem tvBetweenStarts_le_of_isMarkovCoupling [Nonempty α] (hη : κ.IsMarkovCoupling η)
    (h : ∀ x y, ((η ^ t) (x, y)).real {z | z.1 ≠ z.2} ≤ r) : κ.tvBetweenStarts t ≤ r := by
  obtain ⟨x⟩ := ‹Nonempty α›
  rw [tvBetweenStarts_def]
  exact Real.iSup_le (fun z => (tvDist_pow_apply_div_two_le_of_isMarkovCoupling hη t z.1 z.2).trans
    (h z.1 z.2)) (measureReal_nonneg.trans (h x x))

/-- **Coupling bound on the distance to stationarity.** Let `π` be an invariant probability
measure of a kernel `κ` on a finite space with measurable singletons. If `η` is a Markovian
coupling of `κ` and, from every pair of states, its coordinates differ at time `t` with
probability at most `r`, then the distance to stationarity at time `t` is at most `r`.

The kernel `κ` is then a Markov kernel: a Markovian coupling forces all rows of `κ` to have the
same mass, and an invariant probability measure forces that mass to be `1`. -/
theorem tvToStationary_le_of_isMarkovCoupling [Finite α] [MeasurableSingletonClass α]
    [IsProbabilityMeasure π] (hπ : κ.Invariant π) (hη : κ.IsMarkovCoupling η)
    (h : ∀ x y, ((η ^ t) (x, y)).real {z | z.1 ≠ z.2} ≤ r) : κ.tvToStationary π t ≤ r := by
  have : Nonempty α := nonempty_of_isProbabilityMeasure π
  -- Every row has the mass of the row at a fixed state `x₀`, and invariance makes it `1`.
  have : IsMarkovKernel κ := by
    obtain ⟨x₀⟩ := ‹Nonempty α›
    have hrow (y : α) : κ y Set.univ = κ x₀ Set.univ := (hη.isCoupling (y, x₀)).measure_univ_eq
    have hmass : π.bind κ Set.univ = π Set.univ := by rw [hπ.def]
    rw [Measure.bind_apply .univ κ.aemeasurable, lintegral_congr hrow,
      MeasureTheory.lintegral_const, measure_univ (μ := π), mul_one] at hmass
    exact ⟨fun y => ⟨(hrow y).trans hmass⟩⟩
  exact (tvToStationary_le_tvBetweenStarts κ hπ).trans
    (tvBetweenStarts_le_of_isMarkovCoupling hη h)

/-- **Grand coupling bound on the distance between starts.** Let `X` be a random self-map of `α`
whose value at each state `x` has law `(κ ^ t) x`, for instance the chains of `κ` started from all
states, driven by common randomness and observed at time `t`. Then the worst-case distance between
the `t`-step laws of `κ` is at most the mass of the event that `X` is not constant (its probability
when `P` is a probability measure). For an infinite measure `P` the left side is `0`. -/
theorem tvBetweenStarts_le_measureReal_exists_apply_ne {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → α → α}
    (hX : ∀ x, AEMeasurable (fun ω => X ω x) P) (hlaw : ∀ x, P.map (fun ω => X ω x) = (κ ^ t) x) :
    κ.tvBetweenStarts t ≤ P.real {ω | ∃ x y, X ω x ≠ X ω y} := by
  rw [tvBetweenStarts_def]
  refine Real.iSup_le (fun z => ?_) measureReal_nonneg
  rw [← hlaw z.1, ← hlaw z.2]
  by_cases hP : IsFiniteMeasure P
  · have hsub : {ω | X ω z.1 ≠ X ω z.2} ⊆ {ω | ∃ x y, X ω x ≠ X ω y} :=
      fun ω hω => ⟨z.1, z.2, hω⟩
    linarith [TauCeti.tvDist_map_le_two_mul_measureReal_ne (hX z.1) (hX z.2),
      measureReal_mono (μ := P) hsub]
  · rw [tvDist_of_not_isFiniteMeasure_left
      fun h => hP ((Measure.isFiniteMeasure_map_iff (hX z.1)).mp h), zero_div]
    exact measureReal_nonneg

end ProbabilityTheory.Kernel
