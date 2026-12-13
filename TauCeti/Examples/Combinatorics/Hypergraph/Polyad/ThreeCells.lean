/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Hypergraph.PairColor.Const
public import TauCeti.Combinatorics.Hypergraph.Polyad.TopRegular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Regression examples: one polyad on three cells of two vertices

Take `V = {0, …, 5}` with the vertex cells `{0, 1}`, `{2, 3}`, `{4, 5}` and one pair color. The
polyad on the three cells, in this order, supports the `8` injective triples with one entry in
each cell.

* Color a triple red when it contains `0`, here `true` in `Bool`. Over the polyad, red and its
  complement both have relative density `1 / 2`. The vertex restriction to `{0}`, `{2, 3}`,
  `{4, 5}` carries half of the support and has relative density `1` of red. So the coloring is
  `(δ, r)`-top-regular over the polyad, for any rank `r ≥ 1`, exactly when `1 / 2 ≤ δ`.
* The subpolyad keeping the pairs `(0, 2)`, `(0, 3)`, `(1, 2)` on roles zero and one, and all pairs
  on the other two roles, supports `6` triples, `4` of them red, so the relative density of red on
  it is `2 / 3`. It is not a vertex restriction: a vertex box containing `(0, 3, 4)` and
  `(1, 2, 4)` also contains `(1, 3, 4)`.
* With palette `{red, blue, green}`, here `0`, `1`, `2` in `Fin 3`, color a triple blue when it
  contains `0` and green otherwise. Red has relative density `0` on every set of triples, so a test
  of red alone accepts this coloring. Blue has relative density `1` on the vertex restriction
  above, against `1 / 2` over the polyad, so the coloring is not `(δ, 1)`-top-regular for
  `δ < 1 / 2`: each top color is tested separately.
-/

public section

namespace TauCeti.Examples.ThreeCellPolyad

open Finset Colored3Graph

/-- The injective triples of `Fin 6`. -/
abbrev Triple := {x : Fin 3 → Fin 6 // Function.Injective x}

/-- A ratio of counts is `p / q` when the cross products agree; this reduces each density below to
a count that `decide` evaluates. -/
private theorem natCast_div_eq {a b : ℕ} (p q : ℕ) (hb : b ≠ 0) (hq : q ≠ 0) (h : a * q = p * b) :
    (a / b : ℚ) = p / q := by
  rw [div_eq_div_iff (Nat.cast_ne_zero.2 hb) (Nat.cast_ne_zero.2 hq)]
  exact_mod_cast h

/-- The three entries of an injective triple are distinct. -/
private theorem val_ne (x : Triple) :
    x.val 0 ≠ x.val 1 ∧ x.val 0 ≠ x.val 2 ∧ x.val 1 ≠ x.val 2 :=
  ⟨x.property.ne (by decide), x.property.ne (by decide), x.property.ne (by decide)⟩

/-- The partition of `Fin 6` into `{0, 1}`, `{2, 3}` and `{4, 5}`. -/
def cells : Finpartition (univ : Finset (Fin 6)) where
  parts := {{0, 1}, {2, 3}, {4, 5}}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    simp [Set.PairwiseDisjoint, Set.Pairwise, Function.onFun]
  sup_parts := by decide
  bot_notMem := by decide

/-- The three cells with one pair color. -/
def skeleton : PairSkeleton3 Unit (Fin 6) := ⟨cells, .const ()⟩

/-- The polyad on the cells `{0, 1}`, `{2, 3}`, `{4, 5}`, in this order. -/
def polyad : Polyad3 skeleton where
  c₀ := {0, 1}
  c₁ := {2, 3}
  c₂ := {4, 5}
  hc₀ := by simp [skeleton, cells]
  hc₁ := by simp [skeleton, cells]
  hc₂ := by simp [skeleton, cells]
  color₀₁ := ()
  color₀₂ := ()
  color₁₂ := ()

/-- The polyad supports the injective triples with one entry in each cell, in order. -/
theorem support_polyad : polyad.support =
    ({x : Triple | x.val 0 ∈ ({0, 1} : Finset (Fin 6)) ∧ x.val 1 ∈ ({2, 3} : Finset (Fin 6)) ∧
      x.val 2 ∈ ({4, 5} : Finset (Fin 6))} : Finset Triple) := by
  ext x
  obtain ⟨h₀₁, h₀₂, h₁₂⟩ := val_ne x
  simp [polyad, skeleton, h₀₁, h₀₂, h₁₂]

/-- The polyad supports `8` triples. -/
theorem card_support_polyad : #polyad.support = 8 := by
  rw [support_polyad]
  decide

/-- The vertex restriction of `polyad` to `{0}`, `{2, 3}`, `{4, 5}`. -/
noncomputable def box : Subpolyad3 polyad := Subpolyad3.ofSubcells polyad {0} {2, 3} {4, 5}

/-- The vertex restriction `box` keeps the triples of `polyad` starting at `0`. -/
theorem support_box : box.support =
    ({x : Triple | x.val 0 = 0 ∧ x.val 1 ∈ ({2, 3} : Finset (Fin 6)) ∧
      x.val 2 ∈ ({4, 5} : Finset (Fin 6))} : Finset Triple) := by
  ext x
  simp only [box, Subpolyad3.mem_ofSubcells_support, support_polyad, mem_filter, mem_univ,
    true_and, mem_singleton]
  grind

/-- The vertex restriction `box` carries half of the support of `polyad`. -/
theorem card_support_box : #box.support = 4 := by
  rw [support_box]
  decide

/-- A coloring is not `(δ, 1)`-top-regular over `polyad` for `δ < 1 / 2` when some color has
relative density `1 / 2` over `polyad` but `1` on the vertex restriction `box`. -/
private theorem not_isTopRegularOverPolyad_of_box {κ : Type*} [DecidableEq κ]
    (H : Colored3Graph κ (Fin 6)) (c : κ) (hP : H.relativeDensity c polyad = 1 / 2)
    (hbox : H.relDensityOn c box.support = 1) {δ : ℝ} (hδ : δ < 1 / 2) :
    ¬H.IsTopRegularOverPolyad polyad δ 1 := by
  intro h
  have := isTopRegularOverPolyad_one_iff.1 h c box
    (by rw [card_support_polyad, card_support_box]; push_cast; linarith)
  rw [hbox, hP] at this
  norm_num [abs_of_pos] at this
  linarith

/-! ### Red when containing `0` -/

/-- Color a triple red, here `true`, when it contains `0`. -/
def containsZero : Colored3Graph Bool (Fin 6) := ⟨fun s ↦ decide (0 ∈ (s : Finset (Fin 6)))⟩

/-- Both colors of `containsZero` have relative density `1 / 2` over `polyad`. -/
theorem relativeDensity_containsZero (c : Bool) :
    containsZero.relativeDensity c polyad = 1 / 2 := by
  rw [relativeDensity_def, relDensityOn_def, support_polyad]
  refine (natCast_div_eq 1 2 (by decide) (by decide) ?_).trans (by norm_num)
  cases c <;> decide

/-- Every triple of the vertex restriction `box` is red. -/
theorem relDensityOn_containsZero_box : containsZero.relDensityOn true box.support = 1 := by
  rw [relDensityOn_def, support_box]
  exact (natCast_div_eq 1 1 (by decide) (by decide) (by decide)).trans (by norm_num)

/-- **The threshold of top regularity over one polyad.** The coloring red when containing `0` is
`(δ, r)`-top-regular over `polyad`, at any rank `r ≥ 1`, exactly when `1 / 2 ≤ δ`. -/
theorem isTopRegularOverPolyad_containsZero_iff {δ : ℝ} {r : ℕ} (hr : 1 ≤ r) :
    containsZero.IsTopRegularOverPolyad polyad δ r ↔ 1 / 2 ≤ δ := by
  refine ⟨fun h ↦ ?_, fun hδ ↦ isTopRegularOverPolyad_iff.2 fun c Q _ ↦ ?_⟩
  · -- The vertex restriction `box` deviates by `1 / 2` in red.
    by_contra! hδ
    exact not_isTopRegularOverPolyad_of_box containsZero true (relativeDensity_containsZero true)
      relDensityOn_containsZero_box hδ (h.of_rank_le hr)
  · -- Every relative density lies in `[0, 1]`, within `1 / 2` of the parent density `1 / 2`.
    have h₀ : (0 : ℝ) ≤ containsZero.relDensityOn c (Subpolyad3.unionSupport Q) :=
      mod_cast containsZero.relDensityOn_nonneg c _
    have h₁ : (containsZero.relDensityOn c (Subpolyad3.unionSupport Q) : ℝ) ≤ 1 :=
      mod_cast containsZero.relDensityOn_le_one c _
    rw [relativeDensity_containsZero, abs_le]
    push_cast
    constructor <;> linarith

/-! ### A subpolyad that is not a vertex restriction -/

/-- The subpolyad of `polyad` keeping the pairs `(0, 2)`, `(0, 3)`, `(1, 2)` on roles zero and
one, and all pairs on the other two roles. -/
noncomputable def pruned : Subpolyad3 polyad where
  pair₀₁ := polyad.pairSupport₀₁.filter fun p ↦ p.val = (0, 2) ∨ p.val = (0, 3) ∨ p.val = (1, 2)
  pair₀₂ := polyad.pairSupport₀₂
  pair₁₂ := polyad.pairSupport₁₂
  pair₀₁_sub := filter_subset _ _
  pair₀₂_sub := Subset.rfl
  pair₁₂_sub := Subset.rfl

/-- The subpolyad `pruned` supports the triples whose first two entries are `(0, 2)`, `(0, 3)` or
`(1, 2)` and whose last entry is in `{4, 5}`. -/
theorem support_pruned : pruned.support =
    ({x : Triple | ((x.val 0 = 0 ∧ x.val 1 = 2) ∨ (x.val 0 = 0 ∧ x.val 1 = 3) ∨
      (x.val 0 = 1 ∧ x.val 1 = 2)) ∧ x.val 2 ∈ ({4, 5} : Finset (Fin 6))} : Finset Triple) := by
  ext x
  simp [pruned, polyad, skeleton, coe_coordPair, Polyad3.mem_pairSupport₀₁,
    Polyad3.mem_pairSupport₀₂, Polyad3.mem_pairSupport₁₂]
  grind

/-- The subpolyad `pruned` supports `6` triples. -/
theorem card_support_pruned : #pruned.support = 6 := by
  rw [support_pruned]
  decide

/-- Four of the six triples of `pruned` are red, so red has relative density `2 / 3` on it. -/
theorem relDensityOn_containsZero_pruned :
    containsZero.relDensityOn true pruned.support = 2 / 3 := by
  rw [support_pruned, relDensityOn_def]
  exact (natCast_div_eq 2 3 (by decide) (by decide) (by decide)).trans (by norm_num)

/-- The subpolyad `pruned` is not a vertex restriction of `polyad`: no choice of subsets of the
three cells has its support. -/
theorem support_pruned_ne_support_ofSubcells (a₀ a₁ a₂ : Finset (Fin 6)) :
    pruned.support ≠ (Subpolyad3.ofSubcells polyad a₀ a₁ a₂).support := by
  intro h
  have hmem (x : Triple) : x ∈ pruned.support ↔
      x ∈ polyad.support ∧ x.val 0 ∈ a₀ ∧ x.val 1 ∈ a₁ ∧ x.val 2 ∈ a₂ := by
    rw [h, Subpolyad3.mem_ofSubcells_support]
  -- A vertex box containing `(0, 3, 4)` and `(1, 2, 4)` contains `(1, 3, 4)`.
  have h034 := (hmem ⟨![0, 3, 4], by decide⟩).1 (by rw [support_pruned]; decide)
  have h124 := (hmem ⟨![1, 2, 4], by decide⟩).1 (by rw [support_pruned]; decide)
  have h134 : (⟨![1, 3, 4], by decide⟩ : Triple) ∉ pruned.support := by
    rw [support_pruned]
    decide
  exact h134 ((hmem _).2 ⟨by rw [support_polyad]; decide, h124.2.1, h034.2.2.1, h034.2.2.2⟩)

/-! ### Each top color is tested separately -/

/-- With palette `{red, blue, green}` as `0, 1, 2`, color a triple blue when it contains `0` and
green otherwise. -/
def blueGreen : Colored3Graph (Fin 3) (Fin 6) :=
  ⟨fun s ↦ if 0 ∈ (s : Finset (Fin 6)) then 1 else 2⟩

/-- No triple is red, so red has relative density `0` on every set of triples: over `polyad`, on
every subpolyad and on every union of subpolyads. -/
theorem relDensityOn_blueGreen_zero (U : Finset Triple) : blueGreen.relDensityOn 0 U = 0 := by
  rw [relDensityOn_def, filter_false_of_mem fun x _ ↦ ?_, card_empty, Nat.cast_zero, zero_div]
  simp only [blueGreen]
  split_ifs <;> decide

/-- Blue deviates by `1 / 2` on the vertex restriction `box`, so `blueGreen` is not
`(δ, 1)`-top-regular over `polyad` for `δ < 1 / 2`. -/
theorem not_isTopRegularOverPolyad_blueGreen {δ : ℝ} (hδ : δ < 1 / 2) :
    ¬blueGreen.IsTopRegularOverPolyad polyad δ 1 := by
  refine not_isTopRegularOverPolyad_of_box blueGreen 1 ?_ ?_ hδ
  · rw [relativeDensity_def, relDensityOn_def, support_polyad]
    exact (natCast_div_eq 1 2 (by decide) (by decide) (by decide)).trans (by norm_num)
  · rw [relDensityOn_def, support_box]
    exact (natCast_div_eq 1 1 (by decide) (by decide) (by decide)).trans (by norm_num)

end TauCeti.Examples.ThreeCellPolyad
