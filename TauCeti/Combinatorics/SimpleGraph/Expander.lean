/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
public import TauCeti.Combinatorics.SimpleGraph.Isoperimetric
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field

/-!
# Expander families

For a finite graph with adjacency eigenvalues `θ₁ ≥ θ₂ ≥ ⋯ ≥ θₙ`, this file defines the second
eigenvalue `θ₂` and the nontrivial spectral radius `ρ = max_{i ≥ 2} |θᵢ|`, both with the value
`0` on graphs with too few vertices, and the expander families of degree `k`: sequences of
connected `k`-regular graphs whose orders tend to infinity and whose isoperimetric constants are
bounded below by one positive constant.

## Main definitions

* `SimpleGraph.secondAdjEigenvalue`: `θ₂` for `n ≥ 2`, and `0` otherwise.
* `SimpleGraph.nontrivialSpectralRadius`: `max_{i ≥ 2} |θᵢ|`, and `0` for `n ≤ 1`.
* `SimpleGraph.IsExpanderFamily`: expander families of degree `k`.

## Main results

* `SimpleGraph.secondAdjEigenvalue_eq`: for `n ≥ 2`, `secondAdjEigenvalue G = θ₂`.
* `SimpleGraph.secondAdjEigenvalue_le_largestEigenvalue`,
  `SimpleGraph.adjEigenvalues_le_secondAdjEigenvalue`: `θᵢ ≤ θ₂ ≤ θ₁` for `i ≥ 2`.
* `SimpleGraph.abs_adjEigenvalues_le_nontrivialSpectralRadius`,
  `SimpleGraph.abs_secondAdjEigenvalue_le_nontrivialSpectralRadius`: `|θᵢ| ≤ ρ` for `i ≥ 2`, and
  `|secondAdjEigenvalue G| ≤ ρ` on every graph.
* `SimpleGraph.nontrivialSpectralRadius_eq_max`: for `n ≥ 1`, `ρ = max (|θ₂|, |θₙ|)`.
* `SimpleGraph.IsExpanderFamily.not_tendsto_isoperimetricConstant_nhds_zero`: the isoperimetric
  constants of an expander family do not tend to `0`.
* `SimpleGraph.not_isExpanderFamily_cycleGraph`: the cycles `C_{m+3}` are not an expander family.

The three definitions and `SimpleGraph.secondAdjEigenvalue_eq` are adapted from the file
`ASGT/ExpanderGraphs/Expansion.lean` of the project lean-ASGT
(https://github.com/bjbraams/lean-ASGT).

## References

* G. Davidoff, P. Sarnak and A. Valette, *Elementary Number Theory, Group Theory and Ramanujan
  Graphs*, London Math. Soc. Student Texts 55, Cambridge University Press (2003),
  Definition 1.2.2 and Theorem 1.2.3, p. 13.
-/

public section

open Filter Topology

namespace SimpleGraph

section Spectral

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The second-largest adjacency eigenvalue `θ₂`, at index `1` of the nonincreasing list of
adjacency eigenvalues, and `0` on fewer than two vertices. -/
noncomputable def secondAdjEigenvalue : ℝ :=
  if h : 2 ≤ Fintype.card V then G.adjEigenvalues ⟨1, h⟩ else 0

/-- The nontrivial spectral radius `ρ = max_{i ≥ 2} |θᵢ|`: the largest absolute value of an
adjacency eigenvalue other than the first, and `0` on at most one vertex. -/
noncomputable def nontrivialSpectralRadius : ℝ :=
  ⨆ i : {i : Fin (Fintype.card V) // (i : ℕ) ≠ 0}, |G.adjEigenvalues i|

theorem secondAdjEigenvalue_def :
    G.secondAdjEigenvalue =
      if h : 2 ≤ Fintype.card V then G.adjEigenvalues ⟨1, h⟩ else 0 := (rfl)

theorem nontrivialSpectralRadius_def :
    G.nontrivialSpectralRadius =
      ⨆ i : {i : Fin (Fintype.card V) // (i : ℕ) ≠ 0}, |G.adjEigenvalues i| := (rfl)

/-- On at least two vertices, `secondAdjEigenvalue G` is the adjacency eigenvalue at index `1`,
that is, `θ₂`. -/
theorem secondAdjEigenvalue_eq (h : 2 ≤ Fintype.card V) :
    G.secondAdjEigenvalue = G.adjEigenvalues ⟨1, h⟩ :=
  dite_eq_left h

/-- On fewer than two vertices, `secondAdjEigenvalue G` is `0`. -/
theorem secondAdjEigenvalue_of_card_lt_two (h : Fintype.card V < 2) :
    G.secondAdjEigenvalue = 0 :=
  dite_eq_right (by omega)

/-- Every adjacency eigenvalue after the first is at most `θ₂`. -/
theorem adjEigenvalues_le_secondAdjEigenvalue {i : Fin (Fintype.card V)} (hi : (i : ℕ) ≠ 0) :
    G.adjEigenvalues i ≤ G.secondAdjEigenvalue := by
  have h : 2 ≤ Fintype.card V := by omega
  rw [G.secondAdjEigenvalue_eq h]
  exact G.adjEigenvalues_antitone (Fin.mk_le_mk.2 (by omega))

/-- The second eigenvalue is at most the largest one. -/
theorem secondAdjEigenvalue_le_largestEigenvalue [Nonempty V] :
    G.secondAdjEigenvalue ≤ G.largestEigenvalue := by
  by_cases h : 2 ≤ Fintype.card V
  · rw [G.secondAdjEigenvalue_eq h]
    exact G.adjEigenvalues_le_largestEigenvalue _
  · rw [G.secondAdjEigenvalue_of_card_lt_two (by omega)]
    exact G.largestEigenvalue_nonneg

/-- The nontrivial spectral radius is nonnegative. -/
theorem nontrivialSpectralRadius_nonneg : 0 ≤ G.nontrivialSpectralRadius :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- On at most one vertex there is no eigenvalue after the first, and the nontrivial spectral
radius is `0`. -/
theorem nontrivialSpectralRadius_of_card_le_one (h : Fintype.card V ≤ 1) :
    G.nontrivialSpectralRadius = 0 := by
  have : IsEmpty {i : Fin (Fintype.card V) // (i : ℕ) ≠ 0} := ⟨fun i ↦ i.property (by omega)⟩
  exact Real.iSup_of_isEmpty _

/-- Every adjacency eigenvalue after the first has absolute value at most `ρ`. -/
theorem abs_adjEigenvalues_le_nontrivialSpectralRadius {i : Fin (Fintype.card V)}
    (hi : (i : ℕ) ≠ 0) : |G.adjEigenvalues i| ≤ G.nontrivialSpectralRadius :=
  Finite.le_ciSup_of_le (f := fun i : {i : Fin (Fintype.card V) // (i : ℕ) ≠ 0} ↦
    |G.adjEigenvalues i|) ⟨i, hi⟩ le_rfl

/-- `|secondAdjEigenvalue G| ≤ ρ` on every graph; on fewer than two vertices both sides are
`0`. -/
theorem abs_secondAdjEigenvalue_le_nontrivialSpectralRadius :
    |G.secondAdjEigenvalue| ≤ G.nontrivialSpectralRadius := by
  by_cases h : 2 ≤ Fintype.card V
  · rw [G.secondAdjEigenvalue_eq h]
    exact G.abs_adjEigenvalues_le_nontrivialSpectralRadius one_ne_zero
  · rw [G.secondAdjEigenvalue_of_card_lt_two (by omega), abs_zero]
    exact G.nontrivialSpectralRadius_nonneg

/-- `ρ ≤ c` exactly when every adjacency eigenvalue after the first has absolute value at most
`c`, for `c ≥ 0`. -/
theorem nontrivialSpectralRadius_le_iff {c : ℝ} (hc : 0 ≤ c) :
    G.nontrivialSpectralRadius ≤ c ↔
      ∀ i : Fin (Fintype.card V), (i : ℕ) ≠ 0 → |G.adjEigenvalues i| ≤ c := by
  refine ⟨fun h i hi ↦ (G.abs_adjEigenvalues_le_nontrivialSpectralRadius hi).trans h,
    fun h ↦ ?_⟩
  rcases isEmpty_or_nonempty {i : Fin (Fintype.card V) // (i : ℕ) ≠ 0} with hI | hI
  · rw [nontrivialSpectralRadius_def, Real.iSup_of_isEmpty]
    exact hc
  · exact ciSup_le fun i ↦ h i i.property

/-- `ρ = max (|θ₂|, |θₙ|)` on a nonempty vertex type: the eigenvalues after the first lie
between `θₙ` and `θ₂`. On one vertex all three values are `0`. -/
theorem nontrivialSpectralRadius_eq_max [Nonempty V] :
    G.nontrivialSpectralRadius = max |G.secondAdjEigenvalue| |G.smallestEigenvalue| := by
  by_cases h : 2 ≤ Fintype.card V
  · refine le_antisymm ((G.nontrivialSpectralRadius_le_iff (le_max_of_le_left (abs_nonneg _))).2
      fun i hi ↦ (abs_le_max_abs_abs (G.smallestEigenvalue_le_adjEigenvalues i)
        (G.adjEigenvalues_le_secondAdjEigenvalue hi)).trans_eq (max_comm _ _)) (max_le ?_ ?_)
    · exact G.abs_secondAdjEigenvalue_le_nontrivialSpectralRadius
    · rw [smallestEigenvalue_def]
      exact G.abs_adjEigenvalues_le_nontrivialSpectralRadius (by simp only; omega)
  · have : Subsingleton (Fin (Fintype.card V)) := Fin.subsingleton_iff_le_one.2 (by omega)
    have h0 := G.sum_adjEigenvalues
    rw [Fintype.sum_subsingleton _ ⟨Fintype.card V - 1, by simp [Fintype.card_pos]⟩] at h0
    rw [G.nontrivialSpectralRadius_of_card_le_one (by omega),
      G.secondAdjEigenvalue_of_card_lt_two (by omega), smallestEigenvalue_def, h0]
    simp

end Spectral

/-- An expander family of degree `k`: a sequence of connected `k`-regular graphs whose orders
tend to infinity and whose isoperimetric constants are bounded below by one positive constant on
the members with at least two vertices (on smaller members the isoperimetric constant is the
value `0` of an empty infimum). -/
structure IsExpanderFamily (k : ℕ) {V : ℕ → Type*} [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    (X : ∀ m, SimpleGraph (V m)) [∀ m, DecidableRel (X m).Adj] : Prop where
  connected : ∀ m, (X m).Connected
  regular : ∀ m, (X m).IsRegularOfDegree k
  tendsto_card : Tendsto (fun m ↦ Fintype.card (V m)) atTop atTop
  exists_pos_le : ∃ ε > 0, ∀ m, 2 ≤ Fintype.card (V m) → ε ≤ (X m).isoperimetricConstant

variable {k : ℕ} {V : ℕ → Type*} [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
  {X : ∀ m, SimpleGraph (V m)} [∀ m, DecidableRel (X m).Adj]

/-- The isoperimetric constants of an expander family do not tend to `0`. -/
theorem IsExpanderFamily.not_tendsto_isoperimetricConstant_nhds_zero (hX : IsExpanderFamily k X) :
    ¬Tendsto (fun m ↦ (X m).isoperimetricConstant) atTop (𝓝 0) := by
  intro h
  obtain ⟨ε, hε, hle⟩ := hX.exists_pos_le
  obtain ⟨m, hm, hm2⟩ := ((h.eventually (gt_mem_nhds hε)).and
    (hX.tendsto_card.eventually (eventually_ge_atTop 2))).exists
  exact (hle m hm2).not_gt hm

/-- **The cycles are not an expander family**: the isoperimetric constant `2 / ⌊n / 2⌋` of the
cycle `Cₙ` tends to `0`. -/
theorem not_isExpanderFamily_cycleGraph : ¬IsExpanderFamily 2 fun m ↦ cycleGraph (m + 3) := by
  refine fun hX ↦ hX.not_tendsto_isoperimetricConstant_nhds_zero ?_
  simp only [isoperimetricConstant_cycleGraph (Nat.le_add_left 3 _)]
  refine tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ?_)
  exact tendsto_atTop_atTop.2 fun b ↦ ⟨2 * b, fun m hm ↦ by omega⟩

end SimpleGraph
