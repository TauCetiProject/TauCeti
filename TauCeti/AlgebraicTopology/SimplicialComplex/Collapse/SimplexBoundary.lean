/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.ElementaryCollapse
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic
import Mathlib.Data.Finset.Grade

/-!
# Free pairs in a simplex boundary

The boundary of a simplex has no free pair (`not_isFreePair_simplexBoundary`), so no
elementary collapse starts from it. Together with `not_collapsible_of_forall_not_isFreePair`,
this shows that a simplex boundary containing a face with at least two vertices is not
collapsible.

A boundary face with a proper coface has at least two distinct proper cofaces: exchange
a vertex of the coface outside the face for a vertex outside the coface.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer (2008), §6.4,
  Definition 6.13 and Proposition 6.14.
-/

public section

namespace PreAbstractSimplicialComplex

/-- The boundary of a simplex has no free pair. -/
theorem not_isFreePair_simplexBoundary {ι : Type*} (V σ τ : Finset ι) :
    ¬ IsFreePair (simplexBoundary V) σ τ := by
  classical
  intro h
  obtain ⟨a, haσ, rfl⟩ := Finset.covBy_iff_exists_insert.mp h.covBy
  have hτ := (mem_simplexBoundary.mp h.upper_mem).2
  obtain ⟨b, hbV, hbτ⟩ := Finset.exists_of_ssubset hτ
  have hab : a ≠ b := by
    rintro rfl
    exact hbτ (Finset.mem_insert_self _ _)
  have hs : σ ⊆ insert b σ := Finset.subset_insert _ _
  have hV : insert b σ ⊆ V :=
    Finset.insert_subset hbV (h.lower_ssubset_upper.subset.trans hτ.subset)
  have hω : insert b σ ∈ simplexBoundary V :=
    mem_simplexBoundary.mpr ⟨(mem_simplexBoundary.mp h.lower_mem).1.mono hs,
      (Finset.ssubset_iff_of_subset hV).mpr
        ⟨a, hτ.subset (Finset.mem_insert_self _ _), by simp [hab, haσ]⟩⟩
  exact hbτ (h.subset_upper_of_lower_subset hω hs (Finset.mem_insert_self _ _))

end PreAbstractSimplicialComplex
