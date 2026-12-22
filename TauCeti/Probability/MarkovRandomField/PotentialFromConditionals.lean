/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovRandomField.CanonicalPotential
public import TauCeti.Probability.MarkovRandomField.FullConditional
import TauCeti.Data.Finset.Update

/-!
# Canonical potentials through full conditionals

The potential of a set containing `i` is a signed sum of logarithms of ratios of full
conditionals at `i`. For each `B ⊆ A ∖ {i}`, the density must be positive at both `x^B` and
`x^{B ∪ {i}}`, where `x^B` agrees with `x` on `B` and with the reference configuration off `B`.
Their shared fibre at `i` must have a nonzero finite normalizer. This is the identity
underlying Besag (1974), (3.3), p. 197,
adapted from B. Braams's `lean-MSSS`, `MSSS/Lattice/MarkovField.lean`
(<https://github.com/bjbraams/lean-MSSS>).
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {S : Type*} [DecidableEq S] {E : S → Type*} [∀ i, MeasurableSpace (E i)]

/-- The canonical potential through the full conditionals at one site `i ∈ A`, assuming for
each `B ⊆ A ∖ {i}` positive density at both `x^B` and `x^{B ∪ {i}}` and a nonzero finite
normalizer on their shared fibre at `i`:
`V_A(x) = ∑_{B ⊆ A ∖ {i}} (-1)^{|A ∖ {i}| - |B|} log (π_i(x_i ∣ x^B) / π_i(a_i ∣ x^B))`. -/
theorem canonicalPotential_eq_sum_log_fullConditional_div_fullConditional (ρ : ∀ i, Measure (E i))
    {π : (∀ i, E i) → ℝ≥0} (a : ∀ i, E i) {A : Finset S} {i : S} (hi : i ∈ A)
    (x : ∀ i, E i)
    (hπ : ∀ B ⊆ A.erase i, π (B.piecewise x a) ≠ 0 ∧ π ((insert i B).piecewise x a) ≠ 0)
    (hZ : ∀ B ⊆ A.erase i, siteNormalizer ρ π i (B.piecewise x a) ≠ 0 ∧
      siteNormalizer ρ π i (B.piecewise x a) ≠ ∞) :
    canonicalPotential π a A x = ∑ B ∈ (A.erase i).powerset,
      (-1) ^ ((A.erase i).card - B.card) *
        Real.log ((fullConditional ρ π i (B.piecewise x a) (x i) /
          fullConditional ρ π i (B.piecewise x a) (a i)).toReal) := by
  rw [canonicalPotential_eq_sum_log_sub_log π a hi]
  refine sum_congr rfl fun B hB ↦ ?_
  have hBA := mem_powerset.1 hB
  have hiB : i ∉ B := fun h ↦ notMem_erase i A (hBA h)
  have hy : π (Function.update (B.piecewise x a) i (x i)) ≠ 0 := by
    rw [← B.piecewise_insert x a i]
    exact (hπ B hBA).2
  have hz : π (Function.update (B.piecewise x a) i (a i)) ≠ 0 := by
    rw [B.update_piecewise_self_of_notMem x a hiB]
    exact (hπ B hBA).1
  rw [log_fullConditional_div_fullConditional (hZ B hBA).1 (hZ B hBA).2 hy hz]

end TauCeti
