/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Quasirandom.Convergence
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.HomDensity

/-!
# Binomial random graphs are almost surely quasirandom

For any sequence of random graphs with marginal laws `G(n, p)`, almost surely every positive
DISC tolerance holds for all sufficiently large `n`. The sequence may have arbitrary dependence
across sizes. The conclusion holds simultaneously for all positive real tolerances, including
at the endpoint densities `p = 0` and `p = 1`.

Almost-sure convergence of the edge and 4-cycle densities, obtained from summable marginal
tails and Borel--Cantelli, gives the conclusion through C4 implies CODEG implies DISC.

## References

* Y. Zhao, *Graph Theory and Additive Combinatorics: Exploring Structure and Randomness*,
  Cambridge University Press, 2023, Corollary 3.1.9, p. 94, and Theorem 3.1.1, pp. 96–97.
-/

public section

open Filter MeasureTheory ProbabilityTheory SimpleGraph TauCeti.DenseGraphLimits
open scoped Topology unitInterval

namespace TauCeti

open Classical in
/-- **Binomial random graphs are almost surely quasirandom.** For any coupling of graphs with
laws `G(n, p)`, almost surely DISC holds eventually for every positive tolerance. No independence
between different sizes is required. -/
theorem ae_eventually_isDisc_of_hasLaw_binomialRandom
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : I}
    {Gs : (n : ℕ) → Ω → SimpleGraph (Fin n)}
    (hGs : ∀ n, HasLaw (Gs n) (binomialRandom (Fin n) p) P) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n in atTop, (Gs n ω).IsDisc p ε := by
  have hc₂ : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
  have hc₄ : (cycleGraph 4).edgeFinset.card = 4 := by decide
  have h₂ := ae_tendsto_homDensityFin_of_hasLaw_binomialRandom hGs (⊤ : SimpleGraph (Fin 2))
  have h₄ := ae_tendsto_homDensityFin_of_hasLaw_binomialRandom hGs (cycleGraph 4)
  simp only [hc₂, pow_one] at h₂
  simp only [hc₄] at h₄
  filter_upwards [h₂, h₄] with ω hω₂ hω₄
  exact eventually_isDisc_of_tendsto_homDensityFin (fun n ↦ Gs n ω) hω₂ hω₄

end TauCeti
