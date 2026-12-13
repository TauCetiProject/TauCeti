/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Hypergraph.Polyad.Coarsening
public import TauCeti.Combinatorics.Hypergraph.Triadic.Basic
import TauCeti.Combinatorics.Hypergraph.Polyad.Coarsening.TopRegular

/-!
# Coarse top-regularity from good fine children

Given a fine lower skeleton `T` whose vertex partition refines that of a coarse triadic complex `C`
(`T.vertexPart ≤ C.skeleton.vertexPart`), a pair-color projection `f` such that projecting the fine
color of every ordered distinct pair recovers its coarse color
(`∀ p, C.skeleton.pairColors.color p = f (T.pairColors.color p)`), with coarse parent projection
`Q.coarsen hV f`, and a coarse target `a : Polyad3 C.skeleton → κ → ℝ`, suppose `0 < δ`, `0 ≤ τ`,
`2 * (τ + θ) ≤ δ ^ 2`, for every subpolyad `S'` of every good fine child `Q` of a coarse polyad `P`
in `Keep`, the count-scaled discrepancy
`|(H.relDensityOn c S'.support : ℝ) - a P c| * #S'.support` (the absolute density difference from
`a P c` multiplied by `#S'.support`) is at most `τ * #Q.support`, and the remaining fine children of
`P` carry at most a `θ`-fraction of `#P.support`. Then
`TauCeti.Colored3Graph.isTopRegularOverPolyad_of_good_children` yields `(δ, 1)`-top-regularity
over `P`. When `C` is a polyad decomposition, `0 < θ`, `0 ≤ ε'`, and global mass bounds `repMass`
on `¬Keep` coarse polyads and `badMass` on `¬Good` fine children under `Keep` satisfy
`repMass + badMass / θ ≤ ε' * (|V|)₃` whenever `0 < (|V|)₃`, averaging via Markov charging yields
`H.TopRegularOverMostPolyads C δ ε' 1`
(`TauCeti.Colored3Graph.topRegularOverMostPolyads_of_good_children`).

## Main results

* `TauCeti.Colored3Graph.topRegularOverMostPolyads_of_good_children`: `(δ, 1)`-top-regularity
  over most polyads of a polyad decomposition `C` from good fine children against coarse real
  targets and coarse/bad-child mass budgets.
-/

public section

open Finset

namespace TauCeti

namespace Colored3Graph

variable {κ V : Type*} [Fintype V] [DecidableEq V] [DecidableEq κ]

open Classical in
/-- Over a polyad decomposition `C`, when the fine vertex partition `T.vertexPart` refines
`C.skeleton.vertexPart` and projecting the fine color of every ordered distinct pair via `f`
recovers its coarse color (`∀ p, C.skeleton.pairColors.color p = f (T.pairColors.color p)`), let
`a : Polyad3 C.skeleton → κ → ℝ` be any coarse density target. If `0 < δ`, `0 ≤ τ`, `0 < θ`,
`0 ≤ ε'`, `2 * (τ + θ) ≤ δ ^ 2`, the count-scaled discrepancy
`|(H.relDensityOn c S'.support : ℝ) - a P c| * #S'.support` (the absolute density difference from
`a P c` scaled by `#S'.support`) is at most `τ * #Q.support` on subpolyads `S'` of `Good` fine
children `Q` of `Keep` coarse polyads `P`, non-kept coarse mass is at most `repMass`, `Keep`-parent
`¬Good` child mass is at most `badMass`, and `repMass + badMass / θ ≤ ε' * (|V|)₃` whenever
`0 < (|V|)₃`, then `H.TopRegularOverMostPolyads C δ ε' 1`. -/
theorem topRegularOverMostPolyads_of_good_children
    {H : Colored3Graph κ V} {C : TriadicComplex3 V} {κ₂' : Type*} [Fintype κ₂']
    {T : PairSkeleton3 κ₂' V}
    (hC : C.IsPolyadDecomposition)
    (hV : T.vertexPart ≤ C.skeleton.vertexPart)
    (f : κ₂' → Fin C.pairColorCount)
    (hf : ∀ p, C.skeleton.pairColors.color p = f (T.pairColors.color p))
    (Keep : Polyad3 C.skeleton → Prop) (Good : Polyad3 T → Prop)
    (a : Polyad3 C.skeleton → κ → ℝ)
    {τ θ δ ε' : ℝ} (hδ : 0 < δ) (hτ0 : 0 ≤ τ) (hθ : 0 < θ) (hε' : 0 ≤ ε')
    (htol : 2 * (τ + θ) ≤ δ ^ 2)
    (hgood : ∀ (P : Polyad3 C.skeleton) (Q : Polyad3 T),
      Keep P → Q.coarsen hV f = P → Good Q →
      ∀ (c : κ) (S' : Subpolyad3 Q),
        |((H.relDensityOn c S'.support : ℝ) - a P c) * #S'.support| ≤ τ * #Q.support)
    {repMass badMass : ℝ}
    (hrep : ∑ P : Polyad3 C.skeleton with ¬Keep P, (#P.support : ℝ) ≤ repMass)
    (hbad : ∑ Q : Polyad3 T with Keep (Q.coarsen hV f) ∧ ¬Good Q,
        (#Q.support : ℝ) ≤ badMass)
    (hbudget : 0 < (Fintype.card V).descFactorial 3 →
      repMass + badMass / θ ≤ ε' * (Fintype.card V).descFactorial 3) :
    H.TopRegularOverMostPolyads C δ ε' 1 := by
  let badChild (P : Polyad3 C.skeleton) : ℝ :=
    ∑ Q : Polyad3 T with Q.coarsen hV f = P ∧ ¬Good Q, (#Q.support : ℝ)
  let charge (P : Polyad3 C.skeleton) : ℝ :=
    (if ¬Keep P then (#P.support : ℝ) else 0) + (if Keep P then badChild P / θ else 0)
  refine topRegularOverMostPolyads_of_sum_charge_univ_le hC charge (fun P ↦ by positivity) hε'
    (fun hdesc ↦ ?_) (fun P hP ↦ ?_)
  · have hfib : ∑ P : Polyad3 C.skeleton with Keep P, badChild P =
        ∑ Q : Polyad3 T with Keep (Q.coarsen hV f) ∧ ¬Good Q, (#Q.support : ℝ) := by
      have h := Finset.sum_fiberwise_eq_sum_filter
        (univ.filter fun Q : Polyad3 T ↦ ¬Good Q)
        (univ.filter Keep) (fun Q ↦ Q.coarsen hV f) (fun Q ↦ (#Q.support : ℝ))
      simpa only [badChild, filter_filter, mem_filter, mem_univ, true_and, and_comm] using h
    calc ∑ P, charge P
        = (∑ P : Polyad3 C.skeleton with ¬Keep P, (#P.support : ℝ)) +
            (∑ P : Polyad3 C.skeleton with Keep P, badChild P) / θ := by
          simp only [charge]
          rw [sum_add_distrib, ← sum_filter, ← sum_filter, ← sum_div]
      _ = (∑ P : Polyad3 C.skeleton with ¬Keep P, (#P.support : ℝ)) +
            (∑ Q : Polyad3 T with Keep (Q.coarsen hV f) ∧ ¬Good Q,
              (#Q.support : ℝ)) / θ := by rw [hfib]
      _ ≤ repMass + badMass / θ := add_le_add hrep (div_le_div_of_nonneg_right hbad hθ.le)
      _ ≤ ε' * (Fintype.card V).descFactorial 3 := hbudget hdesc
  · by_cases hK : Keep P
    · simp only [charge, hK, not_true_eq_false, ↓reduceIte, zero_add]
      rw [le_div_iff₀ hθ, mul_comm]
      by_contra! hlt
      dsimp only [badChild] at hlt
      exact hP (isTopRegularOverPolyad_of_good_children H hV f hf hδ hτ0 htol
        (fun Q hQP hGQ ↦ hgood P Q hK hQP hGQ) (by convert hlt.le))
    · simp only [charge, hK, not_false_eq_true, ↓reduceIte, add_zero, le_refl]

end Colored3Graph

end TauCeti
