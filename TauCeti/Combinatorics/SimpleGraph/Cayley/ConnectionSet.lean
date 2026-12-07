/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Connection sets of graph actions

The connection set `TauCeti.cayleySet Γ G v` consists of the elements moving `v` to a neighbour
of `v`. For a group action preserving adjacency, this set is invariant under inversion, and
`SimpleGraph.mulCayley_cayleySet_adj` characterizes adjacency by the images of the vertices.
The orbit map is bundled as `SimpleGraph.mulCayleyOrbitHom`, without a transitivity assumption.
These constructions are shared by Sabidussi's theorem and the retraction onto a Cayley graph.

The connection set and adjacency-transport argument are adapted from B. Braams, `lean-ASGT`
(<https://github.com/bjbraams/lean-ASGT>), `ASGT/GraphSymmetryAndCayleyGraphs/Cayley.lean`.
-/

public section

open scoped Pointwise

namespace TauCeti

/-- The connection set of an action of `Γ` on the vertices of `G` at the vertex `v`: the
elements moving `v` to a neighbour of `v`. -/
def cayleySet (Γ : Type*) [Monoid Γ] {V : Type*} (G : SimpleGraph V) [MulAction Γ V]
    (v : V) : Set Γ :=
  {g | G.Adj (g • v) v}

end TauCeti

namespace SimpleGraph

open TauCeti

@[simp]
theorem mem_cayleySet_iff {Γ : Type*} [Monoid Γ] {V : Type*} (G : SimpleGraph V)
    [MulAction Γ V] (v : V) (g : Γ) :
    g ∈ cayleySet Γ G v ↔ G.Adj (g • v) v :=
  Iff.rfl

variable {Γ : Type*} [Group Γ] {V : Type*} (G : SimpleGraph V) [MulAction Γ V]
  (hact : ∀ (g : Γ) ⦃x y : V⦄, G.Adj x y → G.Adj (g • x) (g • y))

include hact

/-- Membership of `g⁻¹ * h` in the connection set is adjacency of the images of `v`. -/
theorem inv_mul_mem_cayleySet_iff (v : V) (g h : Γ) :
    g⁻¹ * h ∈ cayleySet Γ G v ↔ G.Adj (h • v) (g • v) := by
  rw [mem_cayleySet_iff, mul_smul]
  exact ⟨fun hadj ↦ by simpa using hact g hadj,
    fun hadj ↦ by simpa using hact g⁻¹ hadj⟩

/-- If `Γ` acts on the vertices of `G` by automorphisms, the connection set `cayleySet Γ G v` is
symmetric. -/
@[simp]
theorem inv_cayleySet (v : V) : (cayleySet Γ G v)⁻¹ = cayleySet Γ G v := by
  apply Set.inv_eq_self_iff_inv_subset.mpr
  intro g hg
  rw [Set.mem_inv] at hg
  have hadj := (inv_mul_mem_cayleySet_iff G hact v g 1).1 (by simpa using hg)
  simpa only [mem_cayleySet_iff, one_smul] using hadj.symm

/-- If `Γ` acts on the vertices of `G` by automorphisms, two group elements are adjacent in the
Cayley graph `mulCayley (cayleySet Γ G v)` exactly when they move `v` to adjacent vertices. -/
@[simp]
theorem mulCayley_cayleySet_adj (v : V) (g h : Γ) :
    (mulCayley (cayleySet Γ G v)).Adj g h ↔ G.Adj (g • v) (h • v) := by
  simp only [mulCayley_adj, inv_mul_mem_cayleySet_iff G hact]
  exact ⟨fun ⟨_, h'⟩ ↦ h'.elim Adj.symm id,
    fun hadj ↦ ⟨fun hgh ↦ hadj.ne (by rw [hgh]), Or.inr hadj⟩⟩

/-- The orbit map from the Cayley graph of a connection set to the original graph. -/
def mulCayleyOrbitHom (v : V) : mulCayley (cayleySet Γ G v) →g G where
  toFun g := g • v
  map_rel' := (mulCayley_cayleySet_adj G hact v _ _).1

@[simp]
theorem mulCayleyOrbitHom_apply (v : V) (g : Γ) : mulCayleyOrbitHom G hact v g = g • v :=
  (rfl)

end SimpleGraph
