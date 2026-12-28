/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Basic
import Mathlib.Data.Finset.Grade

/-!
# Noncollapsibility of simplex boundaries

The boundary of a simplex has no free pair (`not_isFreePair_simplexBoundary`), so no
elementary collapse starts from it. It is never a one-vertex complex, so even the empty
collapse sequence cannot make it collapsible (`not_collapsible_simplexBoundary`).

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

/-- The boundary of any simplex is not collapsible, including when the spanning set has
at most two vertices. -/
theorem not_collapsible_simplexBoundary {ι : Type*} (V : Finset ι) :
    ¬ Collapsible (simplexBoundary V) := by
  intro h
  obtain ⟨v, hv⟩ := h.exists_eq_point_of_forall_not_isFreePair (not_isFreePair_simplexBoundary V)
  exact simplexBoundary_ne_simplex_singleton V v (hv.trans (simplex_singleton v).symm)

end PreAbstractSimplicialComplex
