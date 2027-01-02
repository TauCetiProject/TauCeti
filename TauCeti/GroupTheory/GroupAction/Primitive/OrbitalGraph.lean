/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.GroupAction.Primitive
import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import TauCeti.GroupTheory.GroupAction.Primitive.Basic

/-!
# Orbital graphs of a group action

Let a group `G` act on a type `V`. The orbits of `G` on `V × V` are its *orbitals*. The undirected
orbital graph of a pair `(x, y)` joins the distinct points `a` and `b` when `(a, b)` or `(b, a)`
lies in the orbital of `(x, y)`. Its edges are permuted transitively by `G`, and it is preserved
by `G`; the notion turns questions about a permutation group into questions about graphs.

The basic fact about a primitive action is that all of these graphs are connected. It holds for
every graph with at least one edge that `G` preserves: the connected component of a vertex is a
block, so by primitivity it is a single point or everything, and it is not a single point for an
endpoint of an edge.

## Main definitions

* `MulAction.orbitalGraph G x y`: the undirected orbital graph of the pair `(x, y)`.

## Main results

* `MulAction.isBlock_setOf_reachable`: the connected components of a graph preserved by `G` are
  blocks.
* `SimpleGraph.preconnected_of_isPreprimitive`: a graph with an edge that is preserved by a
  primitive action is connected.
* `MulAction.connected_orbitalGraph`: the orbital graph of a pair of distinct points under a
  primitive action is connected.
* `MulAction.isMultiplyPretransitive_two_of_orbitalGraph_eq_top`: an action with a complete orbital
  graph, the two points of whose pair are exchanged by a group element, is doubly transitive.

## References

* L. Babai, *On the order of uniprimitive permutation groups*, Ann. of Math. 113 (1981), 553–568.
-/

public section

open MulAction

variable {G V : Type*} [Group G] [MulAction G V]

namespace MulAction

/-- The vertices reachable from a given vertex, in a graph preserved by a group action, form a
block. -/
theorem isBlock_setOf_reachable {Γ : SimpleGraph V}
    (hact : ∀ (g : G) ⦃a b : V⦄, Γ.Adj a b → Γ.Adj (g • a) (g • b)) (a : V) :
    IsBlock G {b | Γ.Reachable a b} := by
  have h := isBlock_preimage_singleton (G := G) (f := Γ.connectedComponentMk)
    (fun g b c h ↦ SimpleGraph.ConnectedComponent.eq.2
      ((SimpleGraph.ConnectedComponent.eq.1 h).map ⟨(g • ·), fun h ↦ hact g h⟩))
    (Γ.connectedComponentMk a)
  convert h using 1
  ext b
  simp [SimpleGraph.reachable_comm]

end MulAction

namespace SimpleGraph

variable {Γ : SimpleGraph V}

/-- A graph with at least one edge that is preserved by a primitive action is connected. -/
theorem preconnected_of_isPreprimitive [IsPreprimitive G V]
    (hact : ∀ (g : G) ⦃a b : V⦄, Γ.Adj a b → Γ.Adj (g • a) (g • b)) (hΓ : Γ ≠ ⊥) :
    Γ.Preconnected := by
  obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.1 hΓ
  obtain h | h := (isBlock_setOf_reachable hact a).subsingleton_or_eq_univ
  · exact absurd (h (Reachable.refl a) hab.reachable) hab.ne
  · exact ((connected_iff_exists_forall_reachable Γ).2
      ⟨a, Set.eq_univ_iff_forall.1 h⟩).preconnected

end SimpleGraph

namespace MulAction

variable {x y a b : V}

variable (G) in
/-- The undirected **orbital graph** of the pair `(x, y)`: distinct points `a` and `b` are adjacent
when some element of `G` carries `(x, y)` to `(a, b)` or to `(b, a)`. -/
def orbitalGraph (x y : V) : SimpleGraph V :=
  .fromRel fun a b ↦ ∃ g : G, g • x = a ∧ g • y = b

theorem orbitalGraph_adj :
    (orbitalGraph G x y).Adj a b ↔
      a ≠ b ∧ ((∃ g : G, g • x = a ∧ g • y = b) ∨ ∃ g : G, g • x = b ∧ g • y = a) :=
  Iff.rfl

/-- Adjacency in the orbital graph of a pair of distinct points: the condition that the adjacent
points are distinct is automatic. -/
theorem orbitalGraph_adj_of_ne (hxy : x ≠ y) :
    (orbitalGraph G x y).Adj a b ↔
      (∃ g : G, g • x = a ∧ g • y = b) ∨ ∃ g : G, g • x = b ∧ g • y = a := by
  rw [orbitalGraph_adj, and_iff_right_iff_imp]
  rintro (⟨g, rfl, rfl⟩ | ⟨g, rfl, rfl⟩)
  · simpa using hxy
  · simpa using hxy.symm

variable (G) in
/-- The points of a pair of distinct points are adjacent in its orbital graph. -/
theorem orbitalGraph_adj_self (hxy : x ≠ y) : (orbitalGraph G x y).Adj x y :=
  (orbitalGraph_adj_of_ne hxy).2 (.inl ⟨1, one_smul G x, one_smul G y⟩)

variable (G) in
/-- The orbital graph does not depend on the order of the two points. -/
theorem orbitalGraph_comm (x y : V) : orbitalGraph G x y = orbitalGraph G y x := by
  ext a b
  simp only [orbitalGraph_adj, and_comm (a := _ • x = _), or_comm]

variable (G) in
/-- The orbital graph of a pair on the diagonal has no edges. -/
@[simp]
theorem orbitalGraph_self (x : V) : orbitalGraph G x x = ⊥ := by
  ext a b
  simp only [orbitalGraph_adj, SimpleGraph.bot_adj, iff_false, not_and]
  rintro hab (⟨g, rfl, rfl⟩ | ⟨g, rfl, rfl⟩) <;> exact hab rfl

/-- The group preserves its orbital graphs. -/
@[simp]
theorem orbitalGraph_adj_smul_smul (g : G) :
    (orbitalGraph G x y).Adj (g • a) (g • b) ↔ (orbitalGraph G x y).Adj a b := by
  simp only [orbitalGraph_adj, exists_smul_eq_smul_and_smul_eq_smul, ne_eq, smul_left_cancel_iff]

/-- The orbital graph depends only on the orbital of the pair `(x, y)`: translating the pair by a
group element does not change it. -/
@[simp]
theorem orbitalGraph_smul_smul (g : G) (x y : V) :
    orbitalGraph G (g • x) (g • y) = orbitalGraph G x y := by
  ext a b
  simp only [orbitalGraph_adj, exists_smul_smul_eq_and_smul_smul_eq]

/-- **Primitive orbital connectivity.** The orbital graph of a pair of distinct points under a
primitive action is connected. -/
theorem connected_orbitalGraph [IsPreprimitive G V] (hxy : x ≠ y) :
    (orbitalGraph G x y).Connected :=
  have : Nonempty V := ⟨x⟩
  ⟨SimpleGraph.preconnected_of_isPreprimitive (G := G)
    (fun g _ _ ↦ (orbitalGraph_adj_smul_smul g).2)
    (SimpleGraph.ne_bot_iff_exists_adj.2 ⟨x, y, orbitalGraph_adj_self G hxy⟩)⟩

/-- If the orbital graph of `(x, y)` is complete and some group element exchanges `x` and `y`, then
the action is doubly transitive: the orbit of `(x, y)` contains every pair of distinct points. -/
theorem isMultiplyPretransitive_two_of_orbitalGraph_eq_top (htop : orbitalGraph G x y = ⊤)
    (hswap : ∃ g : G, g • x = y ∧ g • y = x) : IsMultiplyPretransitive G V 2 := by
  obtain ⟨s, hsx, hsy⟩ := hswap
  have hall {a b : V} (hab : a ≠ b) : ∃ g : G, g • x = a ∧ g • y = b := by
    obtain ⟨-, h | ⟨g, hb, ha⟩⟩ :=
      orbitalGraph_adj.1 (htop ▸ hab : (orbitalGraph G x y).Adj a b)
    · exact h
    · exact ⟨g * s, by rw [mul_smul, hsx, ha], by rw [mul_smul, hsy, hb]⟩
  refine is_two_pretransitive_iff.2 fun {a b c d} hab hcd ↦ ?_
  obtain ⟨g, rfl, rfl⟩ := hall hab
  obtain ⟨k, rfl, rfl⟩ := hall hcd
  exact ⟨k * g⁻¹, by simp [mul_smul], by simp [mul_smul]⟩

end MulAction
