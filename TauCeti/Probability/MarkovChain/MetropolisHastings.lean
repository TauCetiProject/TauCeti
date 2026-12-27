/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.AsymptoticVariance
public import TauCeti.Statistics.Bayes.MetropolisHastings

/-!
# Optimality of the Metropolis acceptance

Let `π` be a probability on a finite state space and `q` a proposal matrix. Many Markov chains
reversible with respect to `π` propose a move from `x` to `y` with probability `q x y` and accept
it with some probability. The Metropolis acceptance is `min 1 (π y q y x / (π x q x y))` if the flux
`π x q x y` of the proposal from `x` to `y` is not zero, and `1` if it is zero
(`TauCeti.metropolisAcceptance`). Barker's acceptance is `π y q y x / (π x q x y + π y q y x)`, and
`0` if both fluxes are zero, as Lean divides by zero. Among the chains with `1 - P + Π` invertible,
for instance the irreducible ones, the Metropolis–Hastings chain has the smallest asymptotic
variance, for every observable. Here `P` is the transition matrix and `Π` the matrix with all rows
`π`. If `1 - P + Π` is singular, `ProbabilityTheory.Kernel.asymptoticVariance` is a junk value and
the inequality can fail.

Indeed, let `κ` be reversible with respect to `π` with `κ x {y} ≤ q x y` for `x ≠ y`. By detailed
balance `π x κ x {y} = π y κ y {x}` is at most `min (π x q x y) (π y q y x)`, which is the flux from
`x` to `y` of the Metropolis–Hastings chain. So the latter moves at least as often as `κ` from `x`
to `y` (`ProbabilityTheory.Kernel.IsReversible.real_singleton_le_metropolisHastingsKernel`), and
Peskun's theorem (`ProbabilityTheory.Kernel.asymptoticVariance_le_of_offDiag_le`) applies.

## Main results

* `ProbabilityTheory.Kernel.IsReversible.asymptoticVariance_metropolisHastingsKernel_le`: the
  asymptotic variances of the Metropolis–Hastings kernel are at most those of `κ`, if `1 - P + Π`
  is invertible for `κ`.
* `TauCeti.asymptoticVariance_metropolisHastingsKernel_le_acceptRejectKernel`: the Metropolis
  acceptance is optimal among all acceptances that give a chain reversible with respect to `π`
  with `1 - P + Π` invertible.

## References

* D. Aldous and J. A. Fill, *Reversible Markov chains and random walks on graphs*, Chapter 11,
  Section 11.4.1, Lemma 11.1.
* P. H. Peskun, Optimum Monte-Carlo sampling using Markov chains, *Biometrika* 60 (1973),
  607–612.
-/

public section

open MeasureTheory TauCeti

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π] {q : Matrix S S ℝ}

/-- **Optimality of the Metropolis acceptance.** Let `κ` be reversible with respect to the
probability `π`, with `1 - P + Π` invertible (for instance `κ` irreducible). If `κ` moves off the
diagonal at most as often as the proposal `q`, whose diagonal entries are nonnegative and whose rows
sum to at most `1`, then the Metropolis–Hastings kernel for `π` and `q` has at most the asymptotic
variance of `κ`, for every function `f`. -/
theorem IsReversible.asymptoticVariance_metropolisHastingsKernel_le (hκ : κ.IsReversible π)
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix))
    (hq : ∀ x, 0 ≤ q x x) (hq₁ : ∀ x, ∑ y, q x y ≤ 1)
    (h : ∀ x y, x ≠ y → (κ x).real {y} ≤ q x y) (f : S → ℝ) :
    (metropolisHastingsKernel (fun x ↦ π.real {x}) q).asymptoticVariance π f ≤
      κ.asymptoticVariance π f := by
  have hq' (x y : S) : 0 ≤ q x y := by
    rcases eq_or_ne x y with rfl | hxy
    exacts [hq x, measureReal_nonneg.trans (h x y hxy)]
  have := isMarkovKernel_metropolisHastingsKernel (π := fun x ↦ π.real {x})
    (fun _ ↦ measureReal_nonneg) hq' hq₁
  exact asymptoticVariance_le_of_offDiag_le
    (π.isReversible_metropolisHastingsKernel_measureReal hq').invariant hκ hA
    (fun x y hxy ↦ hκ.real_singleton_le_metropolisHastingsKernel hxy (h x y hxy) (h y x hxy.symm)) f

/-- **Optimality of the Metropolis acceptance**, for an irreducible kernel `κ`. -/
theorem IsReversible.asymptoticVariance_metropolisHastingsKernel_le_of_isIrreducible
    [IsIrreducible Measure.count κ] (hκ : κ.IsReversible π)
    (hq : ∀ x, 0 ≤ q x x) (hq₁ : ∀ x, ∑ y, q x y ≤ 1)
    (h : ∀ x y, x ≠ y → (κ x).real {y} ≤ q x y) (f : S → ℝ) :
    (metropolisHastingsKernel (fun x ↦ π.real {x}) q).asymptoticVariance π f ≤
      κ.asymptoticVariance π f :=
  hκ.asymptoticVariance_metropolisHastingsKernel_le
    (isUnit_one_sub_transitionMatrix_add_stationaryMatrix π) hq hq₁ h f

end ProbabilityTheory.Kernel

namespace TauCeti

open ProbabilityTheory

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **The Metropolis acceptance is optimal** among all acceptances `a` for the proposal `q` whose
accept–reject kernel is reversible with respect to `π`, with `1 - P + Π` invertible (for instance
irreducible): it has the smallest asymptotic variance, for every function `f`. -/
theorem asymptoticVariance_metropolisHastingsKernel_le_acceptRejectKernel {π : Measure S}
    [IsProbabilityMeasure π] {q : Matrix S S ℝ} {a : S → S → ℝ} (hq : ∀ x y, 0 ≤ q x y)
    (hq₁ : ∀ x, ∑ y, q x y ≤ 1) (ha₀ : ∀ x y, 0 ≤ a x y) (ha₁ : ∀ x y, a x y ≤ 1)
    (hrev : (acceptRejectKernel q a).IsReversible π)
    (hA : IsUnit (1 - (acceptRejectKernel q a).transitionMatrix + π.stationaryMatrix))
    (f : S → ℝ) :
    (metropolisHastingsKernel (fun x ↦ π.real {x}) q).asymptoticVariance π f ≤
      (acceptRejectKernel q a).asymptoticVariance π f := by
  have := isMarkovKernel_acceptRejectKernel hq hq₁ ha₀ ha₁
  refine hrev.asymptoticVariance_metropolisHastingsKernel_le hA (fun x ↦ hq x x) hq₁
    (fun x y hxy ↦ ?_) f
  rw [acceptRejectKernel_real_singleton (hq x) (hq₁ x) (ha₀ x) (ha₁ x),
    acceptRejectMatrix_apply_of_ne _ _ hxy]
  exact mul_le_of_le_one_right (hq x y) (ha₁ x y)

end TauCeti
