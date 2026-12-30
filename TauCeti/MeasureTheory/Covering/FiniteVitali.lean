/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# The Vitali selection for finite families of balls

From any finite family of sets `s i` with weights `w i` in a linear order, greedy selection picks a
pairwise disjoint subfamily indexed by `J ⊆ I` such that every `i ∈ I` has a representative `j ∈ J`
with `w i ≤ w j` and either `i = j` or `(s i ∩ s j).Nonempty`
(`TauCeti.exists_disjoint_subfamily_of_finset`).

For open balls weighted by their radii, a discarded ball `B(c, r)` meets the chosen ball `B(c', r')`
and has `r ≤ r'`, so it lies in `B(c', 3 r')`
(`TauCeti.exists_disjoint_subfamily_covering_enlargement_ball_finset`).

Mathlib's `Vitali.exists_disjoint_subfamily_covering_enlargement_ball` treats arbitrary families
of balls with bounded radii, where a largest radius need not exist; it only gives the
enlargement factor `τ` for every `τ > 3`. For a finite family the factor `3` itself is attained.
This exact constant gives the factor `3ⁿ` in the weak-type estimates for the uncentred maximal
function on an `n`-dimensional space.

## References

* E. Stein, *Harmonic Analysis*, Chapter I, §3.1.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Lemma 2.3.1.
-/

public section

namespace TauCeti

open Metric Set

/-- **Weighted greedy disjoint selection.** From any finite family of sets `s i` with weights
`w i` in a linear order, one can choose a pairwise disjoint subfamily indexed by `J ⊆ I` such that
every `i ∈ I` has a representative `j ∈ J` with `w i ≤ w j` and either `i = j` or
`(s i ∩ s j).Nonempty`. -/
theorem exists_disjoint_subfamily_of_finset {ι α β : Type*} [LinearOrder β]
    (I : Finset ι) (s : ι → Set α) (w : ι → β) :
    ∃ J ⊆ I, (J : Set ι).PairwiseDisjoint s ∧
      ∀ i ∈ I, ∃ j ∈ J, w i ≤ w j ∧ (i = j ∨ (s i ∩ s j).Nonempty) := by
  classical
  induction I using Finset.strongInduction with
  | H I ih =>
    rcases I.eq_empty_or_nonempty with rfl | hI
    · exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    -- Choose an index of largest weight and recurse on the sets disjoint from it.
    obtain ⟨i₀, hi₀, hmax⟩ := I.exists_max_image w hI
    set I' := (I.erase i₀).filter fun i => Disjoint (s i) (s i₀)
    have hI'I : I' ⊆ I := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
    obtain ⟨J', hJ'I', hJ'd, hJ'c⟩ :=
      ih I' (Finset.ssubset_of_subset_of_ssubset (Finset.filter_subset _ _)
        (Finset.erase_ssubset hi₀))
    refine ⟨insert i₀ J', Finset.insert_subset hi₀ (hJ'I'.trans hI'I), ?_, fun i hi => ?_⟩
    · rw [Finset.coe_insert]
      exact hJ'd.insert fun j hj _ => (Finset.mem_filter.1 (hJ'I' hj)).2.symm
    by_cases hi' : i ∈ I'
    · obtain ⟨j, hj, hrep⟩ := hJ'c i hi'
      exact ⟨j, Finset.mem_insert_of_mem hj, hrep⟩
    refine ⟨i₀, Finset.mem_insert_self _ _, hmax i hi, ?_⟩
    by_cases h : i = i₀
    · exact Or.inl h
    · right
      rw [← not_disjoint_iff_nonempty_inter]
      intro hdisj
      exact hi' (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨h, hi⟩, hdisj⟩)

variable {α ι : Type*} [PseudoMetricSpace α]

/-- **Vitali selection for a finite family of balls.** Every finite family of open balls
`B(c i, r i)`, `i ∈ I`, has a pairwise disjoint subfamily indexed by `J ⊆ I` such that every ball
of the family lies in the threefold enlargement `B(c j, 3 r j)` of a ball of the subfamily.
No hypothesis on the radii is needed: a ball of nonpositive radius is empty. -/
theorem exists_disjoint_subfamily_covering_enlargement_ball_finset (I : Finset ι) (c : ι → α)
    (r : ι → ℝ) :
    ∃ J ⊆ I, (J : Set ι).PairwiseDisjoint (fun i => ball (c i) (r i)) ∧
      ∀ i ∈ I, ∃ j ∈ J, ball (c i) (r i) ⊆ ball (c j) (3 * r j) := by
  obtain ⟨J, hJI, hJd, hJc⟩ :=
    exists_disjoint_subfamily_of_finset I (fun i => ball (c i) (r i)) r
  refine ⟨J, hJI, hJd, fun i hi => ?_⟩
  obtain ⟨j, hj, hr, hcase⟩ := hJc i hi
  refine ⟨j, hj, fun y hy => ?_⟩
  obtain ⟨z, hzi, hzj⟩ : (ball (c i) (r i) ∩ ball (c j) (r j)).Nonempty :=
    hcase.elim (fun h => h ▸ ⟨y, hy, hy⟩) id
  rw [mem_ball] at hy hzi hzj ⊢
  linarith [dist_triangle y (c i) (c j), dist_triangle (c i) z (c j), dist_comm (c i) z]

end TauCeti
