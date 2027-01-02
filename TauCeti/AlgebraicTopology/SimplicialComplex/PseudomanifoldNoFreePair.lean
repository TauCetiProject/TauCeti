/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.DominatedVertex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
import Mathlib.Data.Finset.Grade

/-!
# A pure complex satisfying the ridge condition has no free pair

The lower face of a free pair is a ridge in a pure complex, and its only facet coface is the upper
face. The ridge condition requires two such cofaces. This prevents both elementary collapse and
removal of an incident dominated vertex by elementary collapses.

The positive-dimensional simplex boundary is the sphere case of this obstruction. The separate
vertex-exchange proof in `Collapse/SimplexBoundary.lean` also handles simplex boundaries with
too few vertices for this specialization. The dunce hat and Bing's house each have three triangles
through the edge `{0, 1}`, so their separate no-free-pair theorems cover cases outside the ridge
condition.

In dimension zero, a pure complex has no face with two vertices. The noncollapsibility corollary
keeps the cardinality hypothesis of the general no-free-pair criterion.

For the polyhedral definitions of elementary collapse and collapsibility, see Rourke–Sanderson,
*Introduction to Piecewise-Linear Topology* (1972), Chapter 3, p. 39.
-/

public section

open Finset

namespace PreAbstractSimplicialComplex

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- Purity and the ridge condition forbid a free pair. -/
theorem IsPseudomanifoldOfDim.not_isFreePair (hK : IsPseudomanifoldOfDim K d)
    (hPure : IsPure K d) (σ τ : Finset ι) : ¬ IsFreePair K σ τ := by
  intro h
  have hτ : τ.card = d + 1 :=
    hPure.card_eq_of_maximal ⟨h.upper_mem, fun _ hω hτω => (h.upper_maximal hω hτω).le⟩
  have hσ : σ.card = d := by
    classical
    obtain ⟨a, ha, hins⟩ := Finset.covBy_iff_exists_insert.mp h.covBy
    rw [← hins, Finset.card_insert_of_notMem ha] at hτ
    omega
  have hcofaces : {ω | ω ∈ K ∧ σ ⊆ ω ∧ ω.card = d + 1} = ({τ} : Set (Finset ι)) := by
    ext ω
    constructor
    · rintro ⟨hω, hσω, hωcard⟩
      rcases h.eq_lower_or_eq_upper hω hσω with rfl | rfl
      · omega
      · exact Set.mem_singleton _
    · rintro rfl
      exact ⟨h.upper_mem, h.lower_ssubset_upper.subset, hτ⟩
  have htwo := isPseudomanifoldOfDim_iff.mp hK (.inr h.lower_mem) hσ
  simp [hcofaces] at htwo

/-- A pure complex satisfying the ridge condition and containing a face with at least two
vertices is not collapsible. -/
theorem IsPseudomanifoldOfDim.not_collapsible (hK : IsPseudomanifoldOfDim K d)
    (hPure : IsPure K d) {σ : Finset ι} (hσ : σ ∈ K) (hcard : 1 < σ.card) :
    ¬ Collapsible K :=
  not_collapsible_of_forall_not_isFreePair (hK.not_isFreePair hPure) hσ hcard

/-- No elementary collapse starts from a pure complex satisfying the ridge condition. -/
theorem IsPseudomanifoldOfDim.not_exists_elementaryCollapsesTo
    (hK : IsPseudomanifoldOfDim K d) (hPure : IsPure K d) :
    ¬ ∃ L, K.ElementaryCollapsesTo L := by
  rintro ⟨L, hL⟩
  obtain ⟨σ, τ, hfree, -⟩ := hL.exists_pair
  exact hK.not_isFreePair hPure σ τ hfree

/-- In a pure complex satisfying the ridge condition, a vertex incident to a positive finite
number of faces cannot be dominated by a different vertex. -/
theorem IsPseudomanifoldOfDim.not_dominated_vertex [DecidableEq ι]
    (hK : IsPseudomanifoldOfDim K d) (hPure : IsPure K d) {v w : ι} (hwv : w ≠ v)
    (hfin : {σ : Finset ι | σ ∈ K ∧ v ∈ σ}.Finite) (hincident : ∃ σ ∈ K, v ∈ σ) :
    ¬ ∀ σ ∈ K, v ∈ σ → insert w σ ∈ K := by
  intro hdom
  have hcollapse := collapsesTo_deletion_vertex_of_dominated hwv hfin hdom
  rcases hcollapse.eq_or_exists_head with heq | ⟨L, hL, -⟩
  · obtain ⟨σ, hσ, hvσ⟩ := hincident
    have hdel : σ ∈ deletion K {v} := heq ▸ hσ
    exact (mem_deletion.mp hdel).2 (Finset.singleton_subset_iff.mpr hvσ)
  · exact hK.not_exists_elementaryCollapsesTo hPure ⟨L, hL⟩

/-- An edge of the filled triangle is free. The triangle is pure but does not satisfy the ridge
condition. -/
example : IsPure (simplex (univ : Finset (Fin 3))) 2 ∧
    IsFreePair (simplex (univ : Finset (Fin 3))) {0, 1} univ := by
  refine ⟨isPure_simplex (by decide), ?_⟩
  have hcard : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have htop : (univ : Finset (Fin 3)).card = 3 := by decide
  have hsub : ({0, 1} : Finset (Fin 3)) ⊆ univ := subset_univ _
  refine ⟨mem_simplex.mpr ⟨by decide, hsub⟩, self_mem_simplex.mpr (by decide), ?_, ?_⟩
  · refine lt_of_le_of_ne hsub fun heq => ?_
    rw [heq] at hcard
    omega
  · intro ω _ hσω
    rcases eq_or_lt_of_le hσω with h | h
    · exact Or.inl h.symm
    · have hlt := card_lt_card h
      exact Or.inr (eq_of_subset_of_card_le (subset_univ _) (by omega))

end PreAbstractSimplicialComplex
