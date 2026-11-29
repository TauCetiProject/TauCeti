/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Hypergraph.Polyad.Coarsening
public import TauCeti.Combinatorics.Hypergraph.Triadic.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Coarse top-regularity from good fine children

Given a fine complex `D` whose vertex partition refines that of a coarse triadic complex `C`
(`D.skeleton.vertexPart ≤ C.skeleton.vertexPart`), a pair-color projection `f` such that projecting
the fine color of every ordered distinct pair recovers its coarse color
(`∀ p, C.skeleton.pairColors.color p = f (D.skeleton.pairColors.color p)`), with coarse parent
projection `Q.coarsen hV f`, and a coarse density target `a : Polyad3 C.skeleton → κ → ℝ` valued
in `[0, 1]`, suppose `0 < δ`, `0 ≤ τ`, `2 * (τ + θ) ≤ δ ^ 2`, for every subpolyad `S'` of every
good fine child `Q` of a coarse polyad `P` in `Keep`, the count-scaled discrepancy
`|(H.relDensityOn c S'.support : ℝ) - a P c| * #S'.support` (the absolute density difference from
`a P c` multiplied by `#S'.support`) is at most `τ * #Q.support`, and the remaining fine children of
`P` carry at most a `θ`-fraction of `#P.support`. Then `H` is `(δ, 1)`-top-regular over `P`. When
`C` is a polyad decomposition, `0 < θ`, `0 ≤ ε'`, and global mass bounds `repMass` on `¬Keep`
coarse polyads and `badMass` on `¬Good` fine children under `Keep` satisfy
`repMass + badMass / θ ≤ ε' * (|V|)₃` whenever `0 < (|V|)₃`, averaging via Markov charging
yields `H.TopRegularOverMostPolyads C δ ε' 1`
(`TauCeti.Colored3Graph.topRegularOverMostPolyads_of_good_children`).

## Main results

* `TauCeti.Colored3Graph.topRegularOverMostPolyads_of_good_children`: `(δ, 1)`-top-regularity
  over most polyads of a polyad decomposition `C` from good fine children against `[0, 1]`-valued
  coarse target densities and coarse/bad-child mass budgets.
-/

public section

open Finset

namespace TauCeti

namespace Colored3Graph

variable {κ V : Type*} [Fintype V] [DecidableEq V] [DecidableEq κ]

open Classical in
/-- Aggregating subpolyad discrepancy of `H` against `[0, 1]`-valued target densities `a c` across
good fine children of `P` (under `D.skeleton.vertexPart ≤ C.skeleton.vertexPart` and
`∀ p, C.skeleton.pairColors.color p = f (D.skeleton.pairColors.color p)`), charging bad fine
children trivially by `#Q.support`, for `0 ≤ τ`. -/
private theorem abs_relDensityOn_sub_coarse_mul_card_le_of_good_children
    (H : Colored3Graph κ V) {C D : TriadicComplex3 V}
    (hV : D.skeleton.vertexPart ≤ C.skeleton.vertexPart)
    (f : Fin D.pairColorCount → Fin C.pairColorCount)
    (hf : ∀ p, C.skeleton.pairColors.color p = f (D.skeleton.pairColors.color p))
    {P : Polyad3 C.skeleton} {Good : Polyad3 D.skeleton → Prop} {a : κ → ℝ}
    (ha₀ : ∀ c, 0 ≤ a c) (ha₁ : ∀ c, a c ≤ 1) {τ θ : ℝ} (hτ0 : 0 ≤ τ)
    (hgood : ∀ Q : Polyad3 D.skeleton, Q.coarsen hV f = P → Good Q →
      ∀ (c : κ) (S' : Subpolyad3 Q),
        |((H.relDensityOn c S'.support : ℝ) - a c) * #S'.support| ≤ τ * #Q.support)
    (hbad : ∑ Q : Polyad3 D.skeleton with Q.coarsen hV f = P ∧ ¬Good Q,
        (#Q.support : ℝ) ≤ θ * #P.support)
    (c : κ) (U : Subpolyad3 P) :
    |((H.relDensityOn c U.support : ℝ) - a c) * #U.support| ≤ (τ + θ) * #P.support := by
  have hsumP : ∑ Q : Polyad3 D.skeleton with Q.coarsen hV f = P, (#Q.support : ℝ) =
      #P.support := by
    have h := Polyad3.sum_card_support_coarsen hV f hf P
    rw [← Finset.filter_congr_decidable] at h
    exact_mod_cast h
  have hagg := H.abs_relDensityOn_sub_mul_card_le_sum_coarsen hV f hf U.support_subset c (a c)
  rw [← Finset.filter_congr_decidable] at hagg
  calc |((H.relDensityOn c U.support : ℝ) - a c) * #U.support|
      ≤ ∑ Q : Polyad3 D.skeleton with Q.coarsen hV f = P,
          |((H.relDensityOn c (U.support ∩ Q.support) : ℝ) - a c) *
            #(U.support ∩ Q.support)| := hagg
    _ ≤ ∑ Q : Polyad3 D.skeleton with Q.coarsen hV f = P,
          (τ * #Q.support + if ¬Good Q then (#Q.support : ℝ) else 0) := by
        refine sum_le_sum fun Q hQ ↦ ?_
        by_cases hG : Good Q
        · simp only [hG, not_true_eq_false, ↓reduceIte, add_zero]
          simpa only [Subpolyad3.support_restrict] using
            hgood Q (mem_filter.1 hQ).2 hG c (U.restrict Q)
        · simp only [hG, not_false_eq_true, ↓reduceIte]
          have habs : |(H.relDensityOn c (U.support ∩ Q.support) : ℝ) - a c| ≤ 1 :=
            abs_sub_le_of_nonneg_of_le (mod_cast H.relDensityOn_nonneg _ _)
              (mod_cast H.relDensityOn_le_one _ _) (ha₀ c) (ha₁ c)
          have hcard : (#(U.support ∩ Q.support) : ℝ) ≤ #Q.support := by
            exact_mod_cast card_le_card inter_subset_right
          rw [abs_mul, Nat.abs_cast]
          have h1 := mul_le_mul habs hcard (Nat.cast_nonneg _) zero_le_one
          linarith [mul_nonneg hτ0 (Nat.cast_nonneg (α := ℝ) #Q.support)]
    _ = τ * #P.support +
          ∑ Q : Polyad3 D.skeleton with Q.coarsen hV f = P ∧ ¬Good Q, (#Q.support : ℝ) := by
        rw [sum_add_distrib, ← mul_sum, hsumP, ← sum_filter, filter_filter]
    _ ≤ (τ + θ) * #P.support := by linarith

open Classical in
/-- Rank-one coarse top regularity over `P` from good fine children (when the fine vertex
partition refines the coarse one and projecting the fine color of every ordered distinct pair via
`f` recovers its coarse color) whose count-scaled subpolyad discrepancy (the absolute density
difference from a `[0, 1]`-valued target `a c` scaled by `#S'.support`) is at most `τ * #Q.support`
and whose bad-child mass is at most `θ * #P.support`, when `0 < δ`, `0 ≤ τ`, and
`2 * (τ + θ) ≤ δ²`. -/
private theorem isTopRegularOverPolyad_of_good_children
    (H : Colored3Graph κ V) {C D : TriadicComplex3 V}
    (hV : D.skeleton.vertexPart ≤ C.skeleton.vertexPart)
    (f : Fin D.pairColorCount → Fin C.pairColorCount)
    (hf : ∀ p, C.skeleton.pairColors.color p = f (D.skeleton.pairColors.color p))
    {P : Polyad3 C.skeleton} {Good : Polyad3 D.skeleton → Prop} {a : κ → ℝ}
    (ha₀ : ∀ c, 0 ≤ a c) (ha₁ : ∀ c, a c ≤ 1) {τ θ δ : ℝ}
    (hδ : 0 < δ) (hτ0 : 0 ≤ τ) (htol : 2 * (τ + θ) ≤ δ ^ 2)
    (hgood : ∀ Q : Polyad3 D.skeleton, Q.coarsen hV f = P → Good Q →
      ∀ (c : κ) (S' : Subpolyad3 Q),
        |((H.relDensityOn c S'.support : ℝ) - a c) * #S'.support| ≤ τ * #Q.support)
    (hbad : ∑ Q : Polyad3 D.skeleton with Q.coarsen hV f = P ∧ ¬Good Q,
        (#Q.support : ℝ) ≤ θ * #P.support) :
    H.IsTopRegularOverPolyad P δ 1 := by
  have hsub := abs_relDensityOn_sub_coarse_mul_card_le_of_good_children H hV f hf ha₀ ha₁ hτ0 hgood
    hbad
  refine H.isTopRegularOverPolyad_of_abs_relDensityOn_sub_mul_card_le hδ htol fun _ _ c U _ ↦ ?_
  rw [Subpolyad3.unionSupport_unique]
  set U₀ := U default
  have hUP : (#U₀.support : ℝ) ≤ #P.support := by exact_mod_cast card_le_card U₀.support_subset
  have hU_dev := hsub c U₀
  have hP_dev := hsub c (Subpolyad3.ofSubcells P P.c₀ P.c₁ P.c₂)
  rw [Subpolyad3.support_ofSubcells_cells, ← H.relativeDensity_def] at hP_dev
  rw [abs_mul, Nat.abs_cast] at hU_dev hP_dev
  have hbase : |(H.relativeDensity c P : ℝ) - a c| * #U₀.support ≤
      (τ + θ) * #P.support :=
    (mul_le_mul_of_nonneg_left hUP (abs_nonneg _)).trans hP_dev
  have hsplit : |(H.relDensityOn c U₀.support : ℝ) - H.relativeDensity c P| ≤
      |(H.relDensityOn c U₀.support : ℝ) - a c| + |(H.relativeDensity c P : ℝ) - a c| := by
    rw [abs_sub_comm (H.relativeDensity c P : ℝ)]; exact abs_sub_le _ _ _
  have hmul := mul_le_mul_of_nonneg_right hsplit (Nat.cast_nonneg (α := ℝ) #U₀.support)
  rw [add_mul] at hmul
  linarith

open Classical in
/-- Over a polyad decomposition `C`, when the fine vertex partition `D.skeleton.vertexPart`
refines `C.skeleton.vertexPart` and projecting the fine color of every ordered distinct pair via
`f` recovers its coarse color
(`∀ p, C.skeleton.pairColors.color p = f (D.skeleton.pairColors.color p)`),
let `a : Polyad3 C.skeleton → κ → ℝ` be a `[0, 1]`-valued coarse density target
(`∀ P c, 0 ≤ a P c` and `∀ P c, a P c ≤ 1`). If `0 < δ`, `0 ≤ τ`, `0 < θ`, `0 ≤ ε'`,
`2 * (τ + θ) ≤ δ ^ 2`, the count-scaled discrepancy
`|(H.relDensityOn c S'.support : ℝ) - a P c| * #S'.support` (the absolute density difference from
`a P c` scaled by `#S'.support`) is at most `τ * #Q.support` on subpolyads `S'` of `Good` fine
children `Q` of `Keep` coarse polyads `P`, non-kept coarse mass is at most `repMass`, `Keep`-parent
`¬Good` child mass is at most `badMass`, and `repMass + badMass / θ ≤ ε' * (|V|)₃` whenever
`0 < (|V|)₃`, then `H.TopRegularOverMostPolyads C δ ε' 1`. -/
theorem topRegularOverMostPolyads_of_good_children
    {H : Colored3Graph κ V} {C D : TriadicComplex3 V}
    (hC : C.IsPolyadDecomposition)
    (hV : D.skeleton.vertexPart ≤ C.skeleton.vertexPart)
    (f : Fin D.pairColorCount → Fin C.pairColorCount)
    (hf : ∀ p, C.skeleton.pairColors.color p = f (D.skeleton.pairColors.color p))
    (Keep : Polyad3 C.skeleton → Prop) (Good : Polyad3 D.skeleton → Prop)
    (a : Polyad3 C.skeleton → κ → ℝ) (ha₀ : ∀ P c, 0 ≤ a P c) (ha₁ : ∀ P c, a P c ≤ 1)
    {τ θ δ ε' : ℝ} (hδ : 0 < δ) (hτ0 : 0 ≤ τ) (hθ : 0 < θ) (hε' : 0 ≤ ε')
    (htol : 2 * (τ + θ) ≤ δ ^ 2)
    (hgood : ∀ (P : Polyad3 C.skeleton) (Q : Polyad3 D.skeleton),
      Keep P → Q.coarsen hV f = P → Good Q →
      ∀ (c : κ) (S' : Subpolyad3 Q),
        |((H.relDensityOn c S'.support : ℝ) - a P c) * #S'.support| ≤ τ * #Q.support)
    {repMass badMass : ℝ}
    (hrep : ∑ P : Polyad3 C.skeleton with ¬Keep P, (#P.support : ℝ) ≤ repMass)
    (hbad : ∑ Q : Polyad3 D.skeleton with Keep (Q.coarsen hV f) ∧ ¬Good Q,
        (#Q.support : ℝ) ≤ badMass)
    (hbudget : 0 < (Fintype.card V).descFactorial 3 →
      repMass + badMass / θ ≤ ε' * (Fintype.card V).descFactorial 3) :
    H.TopRegularOverMostPolyads C δ ε' 1 := by
  let badChild (P : Polyad3 C.skeleton) : ℝ :=
    ∑ Q : Polyad3 D.skeleton with Q.coarsen hV f = P ∧ ¬Good Q, (#Q.support : ℝ)
  let charge (P : Polyad3 C.skeleton) : ℝ :=
    (if ¬Keep P then (#P.support : ℝ) else 0) + (if Keep P then badChild P / θ else 0)
  refine topRegularOverMostPolyads_of_sum_charge_univ_le hC charge (fun P ↦ by positivity) hε'
    (fun hdesc ↦ ?_) (fun P hP ↦ ?_)
  · have hfib : ∑ P : Polyad3 C.skeleton with Keep P, badChild P =
        ∑ Q : Polyad3 D.skeleton with Keep (Q.coarsen hV f) ∧ ¬Good Q, (#Q.support : ℝ) := by
      have h := Finset.sum_fiberwise_eq_sum_filter
        (univ.filter fun Q : Polyad3 D.skeleton ↦ ¬Good Q)
        (univ.filter Keep) (fun Q ↦ Q.coarsen hV f) (fun Q ↦ (#Q.support : ℝ))
      simpa only [badChild, filter_filter, mem_filter, mem_univ, true_and, and_comm] using h
    calc ∑ P, charge P
        = (∑ P : Polyad3 C.skeleton with ¬Keep P, (#P.support : ℝ)) +
            (∑ P : Polyad3 C.skeleton with Keep P, badChild P) / θ := by
          simp only [charge]
          rw [sum_add_distrib, ← sum_filter, ← sum_filter, ← sum_div]
      _ = (∑ P : Polyad3 C.skeleton with ¬Keep P, (#P.support : ℝ)) +
            (∑ Q : Polyad3 D.skeleton with Keep (Q.coarsen hV f) ∧ ¬Good Q,
              (#Q.support : ℝ)) / θ := by rw [hfib]
      _ ≤ repMass + badMass / θ := add_le_add hrep (div_le_div_of_nonneg_right hbad hθ.le)
      _ ≤ ε' * (Fintype.card V).descFactorial 3 := hbudget hdesc
  · by_cases hK : Keep P
    · simp only [charge, hK, not_true_eq_false, ↓reduceIte, zero_add]
      rw [le_div_iff₀ hθ, mul_comm]
      by_contra! hlt
      exact hP (isTopRegularOverPolyad_of_good_children H hV f hf (ha₀ P) (ha₁ P) hδ hτ0 htol
        (fun Q hQP hGQ ↦ hgood P Q hK hQP hGQ) hlt.le)
    · simp only [charge, hK, not_false_eq_true, ↓reduceIte, add_zero, le_refl]

end Colored3Graph

end TauCeti
