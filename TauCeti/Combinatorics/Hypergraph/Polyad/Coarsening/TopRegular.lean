/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Hypergraph.Polyad.Coarsening.Density
public import TauCeti.Combinatorics.Hypergraph.Polyad.TopRegular
import Mathlib.Tactic.Linarith
import Mathlib.Topology.UnitInterval

/-!
# Coarse top-regularity over a polyad from good fine children

Given a fine lower skeleton `T` whose vertex partition refines that of a coarse lower skeleton `S`
(`T.vertexPart ≤ S.vertexPart`) and a pair-color projection `f` recovering `S.pairColors.color`
(`∀ p, S.pairColors.color p = f (T.pairColors.color p)`), every fine polyad `Q` over `T` has coarse
parent `Q.coarsen hV f` over `S`.

For a coarse polyad `P : Polyad3 S`, if every subpolyad `S'` of every `Good` fine child `Q` of `P`
has count-scaled discrepancy
`|(H.relDensityOn c S'.support : ℝ) - a c| * #S'.support ≤ τ * #Q.support`
from a target `a : κ → ℝ`, and the remaining `¬Good` fine children of `P` carry at most a
`θ`-fraction of `#P.support`, then:

* when `a` takes values in `[0, 1]`, the count-scaled discrepancy on every subpolyad `U` of `P` is
  at most `(τ + θ) * #P.support`
  (`TauCeti.Colored3Graph.abs_relDensityOn_sub_coarse_mul_card_le_of_good_children`);
* for any real target `a : κ → ℝ` (clamped into `[0, 1]`), if `0 < δ`, `0 ≤ τ`, and
  `2 * (τ + θ) ≤ δ ^ 2`, then `H` is `(δ, 1)`-top-regular over `P`
  (`TauCeti.Colored3Graph.isTopRegularOverPolyad_of_good_children`).
-/

public section

open Finset

namespace TauCeti

namespace Colored3Graph

variable {κ κ₂ κ₂' V : Type*} [Fintype V] [DecidableEq V] [DecidableEq κ]
  {S : PairSkeleton3 κ₂ V} {T : PairSkeleton3 κ₂' V}

open Classical in
/-- Aggregating subpolyad discrepancy of `H` against `[0, 1]`-valued target densities `a c` across
good fine children of `P` (under `T.vertexPart ≤ S.vertexPart` and
`∀ p, S.pairColors.color p = f (T.pairColors.color p)`), charging bad fine children trivially by
`#Q.support`, for `0 ≤ τ`. -/
theorem abs_relDensityOn_sub_coarse_mul_card_le_of_good_children [Fintype κ₂']
    (H : Colored3Graph κ V) (hV : T.vertexPart ≤ S.vertexPart) (f : κ₂' → κ₂)
    (hf : ∀ p, S.pairColors.color p = f (T.pairColors.color p))
    {P : Polyad3 S} {Good : Polyad3 T → Prop} {a : κ → ℝ}
    (ha₀ : ∀ c, 0 ≤ a c) (ha₁ : ∀ c, a c ≤ 1) {τ θ : ℝ} (hτ0 : 0 ≤ τ)
    (hgood : ∀ Q : Polyad3 T, Q.coarsen hV f = P → Good Q →
      ∀ (c : κ) (S' : Subpolyad3 Q),
        |((H.relDensityOn c S'.support : ℝ) - a c) * #S'.support| ≤ τ * #Q.support)
    (hbad : ∑ Q : Polyad3 T with Q.coarsen hV f = P ∧ ¬Good Q,
        (#Q.support : ℝ) ≤ θ * #P.support)
    (c : κ) (U : Subpolyad3 P) :
    |((H.relDensityOn c U.support : ℝ) - a c) * #U.support| ≤ (τ + θ) * #P.support := by
  have hsumP : ∑ Q : Polyad3 T with Q.coarsen hV f = P, (#Q.support : ℝ) = #P.support := by
    have h := Polyad3.sum_card_support_coarsen hV f hf P
    rw [← Finset.filter_congr_decidable] at h
    exact_mod_cast h
  have hagg := H.abs_relDensityOn_sub_mul_card_le_sum_coarsen hV f hf U.support_subset c (a c)
  rw [← Finset.filter_congr_decidable] at hagg
  calc |((H.relDensityOn c U.support : ℝ) - a c) * #U.support|
      ≤ ∑ Q : Polyad3 T with Q.coarsen hV f = P,
          |((H.relDensityOn c (U.support ∩ Q.support) : ℝ) - a c) *
            #(U.support ∩ Q.support)| := hagg
    _ ≤ ∑ Q : Polyad3 T with Q.coarsen hV f = P,
          (τ * #Q.support + if ¬Good Q then (#Q.support : ℝ) else 0) := by
        refine sum_le_sum fun Q hQ ↦ ?_
        by_cases hG : Good Q
        · simp only [hG, not_true_eq_false, ↓reduceIte, add_zero]
          simpa only [Subpolyad3.support_restrict] using
            hgood Q (mem_filter.1 hQ).2 hG c (U.restrict Q)
        · simp only [hG, not_false_eq_true, ↓reduceIte]
          have habs : |(H.relDensityOn c (U.support ∩ Q.support) : ℝ) - a c| ≤ 1 :=
            H.abs_relDensityOn_sub_le_one c (U.support ∩ Q.support) (ha₀ c) (ha₁ c)
          have hcard : (#(U.support ∩ Q.support) : ℝ) ≤ #Q.support := by
            exact_mod_cast card_le_card inter_subset_right
          rw [abs_mul, Nat.abs_cast]
          have h1 := mul_le_mul habs hcard (Nat.cast_nonneg _) zero_le_one
          linarith [mul_nonneg hτ0 (Nat.cast_nonneg (α := ℝ) #Q.support)]
    _ = τ * #P.support +
          ∑ Q : Polyad3 T with Q.coarsen hV f = P ∧ ¬Good Q, (#Q.support : ℝ) := by
        rw [sum_add_distrib, ← mul_sum, hsumP, ← sum_filter, filter_filter]
    _ ≤ (τ + θ) * #P.support := by linarith

open Classical in
/-- Rank-one coarse top regularity over `P` from good fine children (when the fine vertex
partition refines the coarse one and projecting the fine color of every ordered distinct pair via
`f` recovers its coarse color) whose count-scaled subpolyad discrepancy (the absolute density
difference from an arbitrary real target `a c` scaled by `#S'.support`) is at most `τ * #Q.support`
and whose bad-child mass is at most `θ * #P.support`, when `0 < δ`, `0 ≤ τ`, and
`2 * (τ + θ) ≤ δ²`. -/
theorem isTopRegularOverPolyad_of_good_children [Fintype κ₂']
    (H : Colored3Graph κ V) (hV : T.vertexPart ≤ S.vertexPart) (f : κ₂' → κ₂)
    (hf : ∀ p, S.pairColors.color p = f (T.pairColors.color p))
    {P : Polyad3 S} {Good : Polyad3 T → Prop} {a : κ → ℝ} {τ θ δ : ℝ}
    (hδ : 0 < δ) (hτ0 : 0 ≤ τ) (htol : 2 * (τ + θ) ≤ δ ^ 2)
    (hgood : ∀ Q : Polyad3 T, Q.coarsen hV f = P → Good Q →
      ∀ (c : κ) (S' : Subpolyad3 Q),
        |((H.relDensityOn c S'.support : ℝ) - a c) * #S'.support| ≤ τ * #Q.support)
    (hbad : ∑ Q : Polyad3 T with Q.coarsen hV f = P ∧ ¬Good Q,
        (#Q.support : ℝ) ≤ θ * #P.support) :
    H.IsTopRegularOverPolyad P δ 1 := by
  let a' : κ → ℝ := fun c ↦ (Set.projIcc 0 1 zero_le_one (a c) : ℝ)
  have hgood' : ∀ Q : Polyad3 T, Q.coarsen hV f = P → Good Q →
      ∀ (c : κ) (S' : Subpolyad3 Q),
        |((H.relDensityOn c S'.support : ℝ) - a' c) * #S'.support| ≤ τ * #Q.support := by
    intro Q hQP hGQ c S'
    have hmem : (H.relDensityOn c S'.support : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mod_cast H.relDensityOn_nonneg _ _, mod_cast H.relDensityOn_le_one _ _⟩
    have hproj : |(H.relDensityOn c S'.support : ℝ) - a' c| ≤
        |(H.relDensityOn c S'.support : ℝ) - a c| := by
      simpa only [a', Set.projIcc_of_mem zero_le_one hmem] using
        Set.abs_projIcc_sub_projIcc zero_le_one (c := (H.relDensityOn c S'.support : ℝ)) (d := a c)
    calc |((H.relDensityOn c S'.support : ℝ) - a' c) * #S'.support|
        = |(H.relDensityOn c S'.support : ℝ) - a' c| * #S'.support := by
          rw [abs_mul, Nat.abs_cast]
      _ ≤ |(H.relDensityOn c S'.support : ℝ) - a c| * #S'.support :=
          mul_le_mul_of_nonneg_right hproj (Nat.cast_nonneg _)
      _ = |((H.relDensityOn c S'.support : ℝ) - a c) * #S'.support| := by
          rw [abs_mul, Nat.abs_cast]
      _ ≤ τ * #Q.support := hgood Q hQP hGQ c S'
  have hsub := abs_relDensityOn_sub_coarse_mul_card_le_of_good_children H hV f hf
    (fun c ↦ (Set.projIcc 0 1 zero_le_one (a c)).property.1)
    (fun c ↦ (Set.projIcc 0 1 zero_le_one (a c)).property.2) hτ0 hgood' hbad
  refine H.isTopRegularOverPolyad_of_abs_relDensityOn_sub_mul_card_le hδ htol fun _ _ c U _ ↦ ?_
  rw [Subpolyad3.unionSupport_unique]
  set U₀ := U default
  have hUP : (#U₀.support : ℝ) ≤ #P.support := by exact_mod_cast card_le_card U₀.support_subset
  have hU_dev := hsub c U₀
  have hP_dev := hsub c (Subpolyad3.ofSubcells P P.c₀ P.c₁ P.c₂)
  rw [Subpolyad3.support_ofSubcells_cells, ← H.relativeDensity_def] at hP_dev
  rw [abs_mul, Nat.abs_cast] at hU_dev hP_dev
  have hbase : |(H.relativeDensity c P : ℝ) - a' c| * #U₀.support ≤ (τ + θ) * #P.support :=
    (mul_le_mul_of_nonneg_left hUP (abs_nonneg _)).trans hP_dev
  have hsplit : |(H.relDensityOn c U₀.support : ℝ) - H.relativeDensity c P| ≤
      |(H.relDensityOn c U₀.support : ℝ) - a' c| + |(H.relativeDensity c P : ℝ) - a' c| := by
    rw [abs_sub_comm (H.relativeDensity c P : ℝ)]; exact abs_sub_le _ _ _
  have hmul := mul_le_mul_of_nonneg_right hsplit (Nat.cast_nonneg (α := ℝ) #U₀.support)
  rw [add_mul] at hmul
  linarith

end Colored3Graph

end TauCeti
