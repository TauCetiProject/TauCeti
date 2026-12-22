/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import TauCeti.Probability.MarkovRandomField.FullConditional

/-!
# The pointwise Markov property of a density

`TauCeti.IsMarkovRandomField` says that full conditionals depend on a configuration only
through neighbouring sites, wherever both normalizers are nonzero and finite. No finiteness
of the site or state types, positivity, or normalization is imposed by the definition.

This is the local Markov property of Besag, Spatial interaction and the statistical analysis
of lattice systems (1974), §3, p. 196, and Gaetan–Guyon, Spatial Statistics and Modeling
(2010), Definition 2.2, p. 65. The definition and logarithmic comparison are adapted from
B. Braams's `lean-MSSS`, `MSSS/Lattice/MarkovField.lean`
(<https://github.com/bjbraams/lean-MSSS>).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {S : Type*} [DecidableEq S] {E : S → Type*} [∀ i, MeasurableSpace (E i)]

/-- `π` is a **Markov random field** for the graph `G`: the full conditional at every site `i`
depends on the other coordinates only through the neighbours of `i`, wherever the normalizers are
nonzero and finite. -/
def IsMarkovRandomField (ρ : ∀ i, Measure (E i)) (G : SimpleGraph S) (π : (∀ i, E i) → ℝ≥0) :
    Prop :=
  ∀ i x x', (∀ j, G.Adj i j → x j = x' j) →
    siteNormalizer ρ π i x ≠ 0 → siteNormalizer ρ π i x ≠ ∞ →
    siteNormalizer ρ π i x' ≠ 0 → siteNormalizer ρ π i x' ≠ ∞ →
    fullConditional ρ π i x = fullConditional ρ π i x'

variable {ρ : ∀ i, Measure (E i)} {G H : SimpleGraph S} {π : (∀ i, E i) → ℝ≥0}

/-- The Markov property as equality of full conditionals on neighbour-agreeing configurations
whose two normalizers are nonzero and finite. -/
theorem isMarkovRandomField_iff :
    IsMarkovRandomField ρ G π ↔ ∀ i x x', (∀ j, G.Adj i j → x j = x' j) →
      siteNormalizer ρ π i x ≠ 0 → siteNormalizer ρ π i x ≠ ∞ →
      siteNormalizer ρ π i x' ≠ 0 → siteNormalizer ρ π i x' ≠ ∞ →
      fullConditional ρ π i x = fullConditional ρ π i x' :=
  Iff.rfl

/-- A Markov random field for `G` is one for every larger graph. -/
theorem IsMarkovRandomField.mono (h : IsMarkovRandomField ρ G π) (hGH : G ≤ H) :
    IsMarkovRandomField ρ H π :=
  fun i x x' hx ↦ h i x x' fun j hj ↦ hx j ((SimpleGraph.le_iff_adj.1 hGH) i j hj)

/-- Every density is a Markov random field for the complete graph: configurations agreeing off
`i` have the same full conditional at `i`. -/
@[simp]
theorem isMarkovRandomField_top : IsMarkovRandomField ρ ⊤ π := by
  intro i x x' hx _ _ _ _
  have hx' : x' = Function.update x i (x' i) :=
    Function.eq_update_iff.2 ⟨rfl, fun j hj ↦ (hx j ((SimpleGraph.top_adj i j).2 hj.symm)).symm⟩
  rw [hx', fullConditional_update]

/-- Multiplication of a density by a nonzero constant preserves the Markov property. -/
@[simp]
theorem isMarkovRandomField_smul_iff {c : ℝ≥0} (hc : c ≠ 0) :
    IsMarkovRandomField ρ G (c • π) ↔ IsMarkovRandomField ρ G π := by
  simp only [isMarkovRandomField_iff, siteNormalizer_smul, fullConditional_smul hc,
    ne_eq, mul_eq_zero, ENNReal.coe_eq_zero, hc, false_or,
    ENNReal.mul_eq_top, ENNReal.coe_ne_top, false_and, or_false, not_false_eq_true,
    true_and]

/-- **One-site Markov exchange.** For a Markov random field with nonzero finite normalizers
on the two fibres at site `i`, if `u` and `x` agree at the neighbours of `i`, then
`π(u with u_i := a) π(x) = π(x with x_i := a) π(u with u_i := x_i)`. -/
theorem IsMarkovRandomField.apply_update_mul_apply (hG : IsMarkovRandomField ρ G π)
    {i : S} {u x : ∀ i, E i} (h : ∀ j, G.Adj i j → u j = x j)
    (hZu : siteNormalizer ρ π i u ≠ 0 ∧ siteNormalizer ρ π i u ≠ ∞)
    (hZx : siteNormalizer ρ π i x ≠ 0 ∧ siteNormalizer ρ π i x ≠ ∞) (a : E i) :
    π (Function.update u i a) * π x =
      π (Function.update x i a) * π (Function.update u i (x i)) := by
  have hfc : fullConditional ρ π i x =
      fullConditional ρ (fun w ↦ π (Function.update u i (w i))) i x := by
    rw [← isMarkovRandomField_iff.1 hG i u x h hZu.1 hZu.2 hZx.1 hZx.2]
    exact fullConditional_congr fun y ↦ by simp
  simpa using mul_eq_mul_of_fullConditional_eq hZx.1 hZx.2 hfc a

/-- On two fibres with proper normalizers, where the density is positive at the two compared
points of the first fibre, the difference of logarithms at site `i` depends only on the
neighbours of `i`. -/
theorem IsMarkovRandomField.log_sub_log_eq (hG : IsMarkovRandomField ρ G π) {i : S}
    {x x' : ∀ i, E i} (hx : ∀ j, G.Adj i j → x j = x' j)
    (hZ : siteNormalizer ρ π i x ≠ 0 ∧ siteNormalizer ρ π i x ≠ ∞)
    (hZ' : siteNormalizer ρ π i x' ≠ 0 ∧ siteNormalizer ρ π i x' ≠ ∞) {y z : E i}
    (hy : π (Function.update x i y) ≠ 0) (hz : π (Function.update x i z) ≠ 0) :
    Real.log (π (Function.update x i y)) - Real.log (π (Function.update x i z)) =
      Real.log (π (Function.update x' i y)) - Real.log (π (Function.update x' i z)) := by
  have hc := hG i x x' hx hZ.1 hZ.2 hZ'.1 hZ'.2
  rw [← log_fullConditional_div_fullConditional hZ.1 hZ.2 hy hz,
    ← log_fullConditional_div_fullConditional hZ'.1 hZ'.2
      (apply_update_ne_zero_of_fullConditional_eq hZ.2 hc hy)
      (apply_update_ne_zero_of_fullConditional_eq hZ.2 hc hz), hc]

end TauCeti
