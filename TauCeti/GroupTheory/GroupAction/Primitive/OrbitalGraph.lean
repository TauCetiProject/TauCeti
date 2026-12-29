/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.Combinatorics.Enumerative.DoubleCounting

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

* `SimpleGraph.isBlock_setOf_reachable`: the connected components of a graph preserved by `G` are
  blocks.
* `SimpleGraph.preconnected_of_isPreprimitive`: a graph with an edge that is preserved by a
  primitive action is connected.
* `MulAction.connected_orbitalGraph`: the orbital graph of a pair of distinct points under a
  primitive action is connected.
* `MulAction.ncard_orbit_stabilizer_comm`: in a transitive action on a finite set, the orbit of `y`
  under the stabilizer of `x` is as long as the orbit of `x` under the stabilizer of `y`.

## References

* L. Babai, *On the order of uniprimitive permutation groups*, Ann. of Math. 113 (1981), 553–568.
-/

public section

open MulAction

variable {G V : Type*} [Group G] [MulAction G V]

namespace SimpleGraph

variable {Γ : SimpleGraph V}

/-- The vertices reachable from a given vertex, in a graph preserved by a group action, form a
block. -/
theorem isBlock_setOf_reachable (hact : ∀ (g : G) ⦃a b : V⦄, Γ.Adj a b → Γ.Adj (g • a) (g • b))
    (a : V) : IsBlock G {b | Γ.Reachable a b} := by
  have hreach (g : G) {b c : V} (h : Γ.Reachable b c) : Γ.Reachable (g • b) (g • c) :=
    h.map ⟨(g • ·), fun h ↦ hact g h⟩
  refine isBlock_iff_smul_eq_of_mem.2 fun g b hb hgb ↦ ?_
  have hag : Γ.Reachable a (g • a) := hgb.trans (hreach g hb).symm
  ext c
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  refine ⟨fun hc ↦ hag.trans ?_, fun hc ↦ ?_⟩
  · simpa using hreach g hc
  · simpa using hreach g⁻¹ (hag.symm.trans hc)

/-- A graph with at least one edge that is preserved by a primitive action is connected. -/
theorem preconnected_of_isPreprimitive [IsPreprimitive G V]
    (hact : ∀ (g : G) ⦃a b : V⦄, Γ.Adj a b → Γ.Adj (g • a) (g • b)) (hΓ : Γ ≠ ⊥) :
    Γ.Preconnected := by
  obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.1 hΓ
  obtain h | h := (isBlock_setOf_reachable hact a).subsingleton_or_eq_univ
  · exact absurd (h (Reachable.refl a) hab.reachable) hab.ne
  · have ha (c : V) : Γ.Reachable a c := Set.eq_univ_iff_forall.1 h c
    exact fun c d ↦ (ha c).symm.trans (ha d)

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
  have key (g : G) {a b : V} (h : (orbitalGraph G x y).Adj a b) :
      (orbitalGraph G x y).Adj (g • a) (g • b) := by
    obtain ⟨hne, h⟩ := orbitalGraph_adj.1 h
    refine orbitalGraph_adj.2 ⟨by simpa using hne, ?_⟩
    obtain ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ := h
    · exact .inl ⟨g * k, mul_smul g k x, mul_smul g k y⟩
    · exact .inr ⟨g * k, mul_smul g k x, mul_smul g k y⟩
  exact ⟨fun h ↦ by simpa using key g⁻¹ h, key g⟩

/-- **Paired suborbits have the same length.** If `G` acts transitively on a finite set, the orbit
of `y` under the stabilizer of `x` has as many points as the orbit of `x` under the stabilizer
of `y`. -/
theorem ncard_orbit_stabilizer_comm [Finite V] [IsPretransitive G V] (x y : V) :
    (orbit (stabilizer G x) y).ncard = (orbit (stabilizer G y) x).ncard := by
  classical
  have := Fintype.ofFinite V
  -- Both count, divided by the number of points, the pairs in the orbital of `(x, y)`.
  let r (a b : V) : Prop := ∃ g : G, g • x = a ∧ g • y = b
  have hr (g : G) (a b : V) : r (g • a) (g • b) ↔ r a b := by
    refine ⟨fun ⟨k, ha, hb⟩ ↦ ⟨g⁻¹ * k, ?_, ?_⟩, fun ⟨k, ha, hb⟩ ↦ ⟨g * k, ?_, ?_⟩⟩ <;>
      simp [mul_smul, ha, hb]
  have h := Finset.card_mul_eq_card_mul (s := Finset.univ) (t := Finset.univ) r
    (m := (orbit (stabilizer G x) y).ncard) (n := (orbit (stabilizer G y) x).ncard)
    (fun a _ ↦ ?_) fun b _ ↦ ?_
  · exact Nat.eq_of_mul_eq_mul_left (Fintype.card_pos_iff.2 ⟨x⟩) h
  · obtain ⟨g, rfl⟩ := exists_smul_eq G x a
    rw [← Set.ncard_smul_set g, ← Set.ncard_coe_finset]
    congr 1
    ext b
    obtain ⟨c, rfl⟩ := MulAction.surjective g b
    simp only [Finset.coe_bipartiteAbove, Finset.mem_univ, true_and, Set.mem_ofPred_eq, hr,
      Set.smul_mem_smul_set_iff]
    exact ⟨fun ⟨k, hk, hc⟩ ↦ ⟨⟨k, hk⟩, hc⟩, fun ⟨k, hc⟩ ↦ ⟨k, k.property, hc⟩⟩
  · obtain ⟨g, rfl⟩ := exists_smul_eq G y b
    rw [← Set.ncard_smul_set g, ← Set.ncard_coe_finset]
    congr 1
    ext a
    obtain ⟨c, rfl⟩ := MulAction.surjective g a
    simp only [Finset.coe_bipartiteBelow, Finset.mem_univ, true_and, Set.mem_ofPred_eq, hr,
      Set.smul_mem_smul_set_iff]
    exact ⟨fun ⟨k, hc, hk⟩ ↦ ⟨⟨k, hk⟩, hc⟩, fun ⟨k, hc⟩ ↦ ⟨k, hc, k.property⟩⟩

/-- **Primitive orbital connectivity.** The orbital graph of a pair of distinct points under a
primitive action is connected. -/
theorem connected_orbitalGraph [IsPreprimitive G V] (hxy : x ≠ y) :
    (orbitalGraph G x y).Connected :=
  have : Nonempty V := ⟨x⟩
  ⟨SimpleGraph.preconnected_of_isPreprimitive (G := G)
    (fun g _ _ ↦ (orbitalGraph_adj_smul_smul g).2)
    (SimpleGraph.ne_bot_iff_exists_adj.2 ⟨x, y, orbitalGraph_adj_self G hxy⟩)⟩

end MulAction
