/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Shelling.Join
public import TauCeti.AlgebraicTopology.SimplicialComplex.Shelling.Link
public import TauCeti.Examples.AlgebraicTopology.SimplicialComplex.BowTie

/-!
# Worked examples: shellable and nonshellable complexes

* The boundary of a triangle is shellable, and every order of its three edges is a shelling.
* The join of three copies of the `0`-sphere, which is the boundary of an octahedron, is shellable.
* The bow-tie `TauCeti.BowTie.bowTie`, two triangles that share exactly one vertex, is pure but not
  shellable: its two facets do not share a ridge, so it is not strongly connected.
-/

public section

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex TauCeti.BowTie

namespace TauCeti.ShellingExamples

/-- Every order of the edges of a triangle is a shelling; the edges are listed by the opposite
vertices. -/
example (e : Fin 3 ≃ (univ : Finset (Fin 3))) :
    IsShelling (simplexBoundary (univ : Finset (Fin 3))) 1 fun j => univ.erase (e j).val :=
  isShelling_simplexBoundary (by simp) e

/-- The `0`-sphere, as the boundary of an edge. -/
abbrev zeroSphere : PreAbstractSimplicialComplex (Fin 2) := simplexBoundary univ

/-- The `0`-sphere is not void. -/
theorem zeroSphere_ne_bot : zeroSphere ≠ ⊥ := by
  intro h
  have h0 : ({0} : Finset (Fin 2)) ∈ zeroSphere :=
    singleton_mem_simplexBoundary.mpr ⟨mem_univ 0, by decide⟩
  exact notMem_bot (h ▸ h0)

/-- The boundary of the octahedron, as a join of three `0`-spheres, is shellable. -/
example : IsShellable (join (join zeroSphere zeroSphere) zeroSphere) 2 := by
  have h : IsShellable zeroSphere 0 := isShellable_simplexBoundary (by simp)
  refine (h.join h zeroSphere_ne_bot zeroSphere_ne_bot).join h (fun hbot => ?_) zeroSphere_ne_bot
  obtain ⟨σ, hσ, -⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr zeroSphere_ne_bot)
  exact notMem_bot (hbot ▸ disjSum_mem_join hσ hσ)

/-- The bow-tie is pure. -/
example : IsPure bowTie 2 := isPure_iff.mpr fun σ hσ => by
  obtain ⟨-, τ, hτ, hστ⟩ := mem_ofGenerators.mp hσ
  refine ⟨τ, mem_ofGenerators_of_mem hτ ?_, hστ, ?_⟩ <;>
  · rcases hτ with rfl | rfl <;> decide

/-- The bow-tie is not shellable. -/
example : ¬ IsShellable bowTie 2 := fun h => by
  have hC : ∀ σ : Finset (Fin 5), σ ∈ ({{0, 1, 2}, {0, 3, 4}} : Finset (Finset (Fin 5))) ↔
      σ ∈ bowTie ∧ #σ = 2 + 1 := by
    simp only [mem_ofGenerators, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
      exists_eq_left]
    decide
  -- The facet `{0, 1, 2}` has no neighbour in the facet graph.
  obtain ⟨p⟩ := (h.isNormalComplex hC).preconnected ⟨{0, 1, 2}, by decide⟩ ⟨{0, 3, 4}, by decide⟩
  have hadj := p.adj_snd (SimpleGraph.Walk.not_nil_of_ne (by decide))
  rw [facetGraph_adj] at hadj
  generalize p.snd = v at hadj
  revert v
  decide

end TauCeti.ShellingExamples
