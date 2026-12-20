/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.StdSimplex.LebesgueCovering
import TauCeti.Geometry.Convex.ConvexSpace.Topology
import Mathlib.Tactic.Linarith

/-!
# Examples: the hypotheses of Lebesgue's covering theorem are needed

Lebesgue's covering theorem for the standard simplex
(`Convexity.StdSimplex.exists_le_ncard_setOf_mem`) fails on the segment
`Convexity.StdSimplex ℝ (Fin 2)`, the `1`-dimensional simplex, when one of its hypotheses is
dropped; in each example below, every point lies in only one member of the cover.

* Closedness is needed: the sets `{x | x.weights 0 < 1/2}` and `{x | 1/2 ≤ x.weights 0}`, the
  halves `[0, 1/2)` and `[1/2, 1]` of the segment, cover it, each misses a facet, and they are
  disjoint.
* The hypothesis on facets is needed: the simplex itself is a closed cover by one set.
* Finiteness is needed: the singletons are closed, cover the simplex, and each misses the facet of
  a vertex at which its point has positive weight.

## Main results

* `TauCeti.not_forall_exists_two_le_ncard_setOf_mem_of_finite_of_disjoint`: closedness is needed.
* `TauCeti.not_forall_exists_two_le_ncard_setOf_mem_of_finite_of_isClosed`: the hypothesis on
  facets is needed.
* `TauCeti.not_forall_exists_two_le_ncard_setOf_mem_of_isClosed_of_disjoint`: finiteness is
  needed.
-/

public section

open Set Convexity

namespace TauCeti

/-- **Closedness is needed in Lebesgue's covering theorem.** The halves
`{x | x.weights 0 < 1/2}` and `{x | 1/2 ≤ x.weights 0}` of the segment `StdSimplex ℝ (Fin 2)`
form a finite cover, each half disjoint from a facet, in which no point lies in two members; the
first half is not closed. -/
theorem not_forall_exists_two_le_ncard_setOf_mem_of_finite_of_disjoint :
    ¬ ∀ 𝒜 : Set (Set (StdSimplex ℝ (Fin 2))), 𝒜.Finite → ⋃₀ 𝒜 = univ →
      (∀ A ∈ 𝒜, ∃ i, Disjoint A {x | x.weights i = 0}) →
        ∃ x, 2 ≤ {A ∈ 𝒜 | x ∈ A}.ncard := by
  intro h
  let A₀ : Set (StdSimplex ℝ (Fin 2)) := {x | x.weights 0 < 1 / 2}
  have hfacet : ∀ A ∈ ({A₀, A₀ᶜ} : Set (Set (StdSimplex ℝ (Fin 2)))),
      ∃ i, Disjoint A {x | x.weights i = 0} := by
    rintro A (rfl | rfl)
    · -- A point on the facet `x.weights 1 = 0` has `x.weights 0 = 1`.
      refine ⟨1, disjoint_left.2 fun x hx h1 ↦ ?_⟩
      have := x.total_fin_two
      simp only [A₀, mem_ofPred_eq] at hx h1
      linarith
    · refine ⟨0, disjoint_left.2 fun x hx h0 ↦ hx ?_⟩
      simp only [A₀, mem_ofPred_eq] at h0 ⊢
      linarith
  obtain ⟨x, hx⟩ := h {A₀, A₀ᶜ} (toFinite _) (by simp) hfacet
  -- No point lies in both a set and its complement.
  have hs : {A ∈ ({A₀, A₀ᶜ} : Set (Set (StdSimplex ℝ (Fin 2)))) | x ∈ A}.Subsingleton := by
    rintro A ⟨hA | hA, hxA⟩ B ⟨hB | hB, hxB⟩ <;> subst A B <;> simp_all
  have := (ncard_le_one hs.finite).2 hs
  omega

/-- **The hypothesis on facets is needed in Lebesgue's covering theorem.** The segment
`StdSimplex ℝ (Fin 2)` is a finite closed cover of itself by one set, which meets both facets. -/
theorem not_forall_exists_two_le_ncard_setOf_mem_of_finite_of_isClosed :
    ¬ ∀ 𝒜 : Set (Set (StdSimplex ℝ (Fin 2))), 𝒜.Finite → (∀ A ∈ 𝒜, IsClosed A) →
      ⋃₀ 𝒜 = univ → ∃ x, 2 ≤ {A ∈ 𝒜 | x ∈ A}.ncard := by
  intro h
  obtain ⟨x, hx⟩ := h {univ} (finite_singleton _) (by simp) (by simp)
  have : {A ∈ ({univ} : Set (Set (StdSimplex ℝ (Fin 2)))) | x ∈ A}.ncard ≤ 1 :=
    (ncard_le_ncard (sep_subset _ _)).trans (ncard_singleton _).le
  omega

/-- **Finiteness is needed in Lebesgue's covering theorem.** The singletons of the segment
`StdSimplex ℝ (Fin 2)` form a closed cover in which each member misses the facet of a vertex where
its point has positive weight, and no point lies in two members. -/
theorem not_forall_exists_two_le_ncard_setOf_mem_of_isClosed_of_disjoint :
    ¬ ∀ 𝒜 : Set (Set (StdSimplex ℝ (Fin 2))), (∀ A ∈ 𝒜, IsClosed A) → ⋃₀ 𝒜 = univ →
      (∀ A ∈ 𝒜, ∃ i, Disjoint A {x | x.weights i = 0}) →
        ∃ x, 2 ≤ {A ∈ 𝒜 | x ∈ A}.ncard := by
  intro h
  have hfacet : ∀ A ∈ range fun y : StdSimplex ℝ (Fin 2) ↦ ({y} : Set _),
      ∃ i, Disjoint A {x | x.weights i = 0} := forall_mem_range.2 fun y ↦ by
    obtain ⟨i, hi⟩ := y.support_weights_nonempty
    exact ⟨i, disjoint_singleton_left.2 (Finsupp.mem_support_iff.1 hi)⟩
  obtain ⟨x, hx⟩ := h (range fun y : StdSimplex ℝ (Fin 2) ↦ ({y} : Set _))
    (forall_mem_range.2 fun _ ↦ isClosed_singleton) (by ext; simp) hfacet
  -- A point lies only in its own singleton.
  have hs : {A ∈ range fun y : StdSimplex ℝ (Fin 2) ↦ ({y} : Set _) | x ∈ A}.Subsingleton := by
    rintro _ ⟨⟨y, rfl⟩, hy⟩ _ ⟨⟨z, rfl⟩, hz⟩
    rw [mem_singleton_iff] at hy hz
    rw [← hy, ← hz]
  have := (ncard_le_one hs.finite).2 hs
  omega

end TauCeti
