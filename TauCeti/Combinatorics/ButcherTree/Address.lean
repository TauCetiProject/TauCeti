/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ButcherTree.LeafCount
public import TauCeti.Data.List.AddressDist
import TauCeti.Data.Fintype.Fiber.Basic

/-!
# Addresses in an ordered representative of a rooted tree

An address lists child indices on the path from the root, starting the numbering at zero
at every vertex. The prefix order records ancestry. By `List.addressDist_cons_cons`,
distances within a branch are unchanged on removing its first letter, while the distance
across two branches is the sum of the two depths in the branches plus two.

`TauCeti.OrderedTree.exists_bijOn_of_mk_eq` matches the addresses of any two representatives
of the same unordered tree. The matching fixes the root, preserves distances and matches
the leaves. In particular it can transport both vertex and leaf samples.
-/

public section

open Finset List

namespace TauCeti.OrderedTree

/-- Addresses of all vertices, with root `[]` and zero-based child indices. -/
def vertices : OrderedTree → Finset (List ℕ)
  | node m ch => insert [] (univ.biUnion fun i : Fin m ↦ (vertices (ch i)).image (i.val :: ·))

/-- Addresses of childless vertices. A tree with no children has the root as its only leaf. -/
def leaves : OrderedTree → Finset (List ℕ)
  | node m ch => if m = 0 then {[]} else
      univ.biUnion fun i : Fin m ↦ (leaves (ch i)).image (i.val :: ·)

variable {m : ℕ} {ch : Fin m → OrderedTree} {j : ℕ} {u v : List ℕ} {t : OrderedTree}

/-- Each branch contributes its addresses prefixed by its index. -/
theorem vertices_node (m : ℕ) (ch : Fin m → OrderedTree) :
    (node m ch).vertices =
      insert [] (univ.biUnion fun i : Fin m ↦ (ch i).vertices.image (i.val :: ·)) := (rfl)

/-- A nonterminal root contributes only the leaves of its branches. -/
theorem leaves_node (m : ℕ) (ch : Fin m → OrderedTree) :
    (node m ch).leaves = if m = 0 then {[]} else
      univ.biUnion fun i : Fin m ↦ (ch i).leaves.image (i.val :: ·) := (rfl)

@[simp] theorem nil_mem_vertices (t : OrderedTree) : [] ∈ t.vertices := by
  cases t
  simp [vertices_node]

@[simp] theorem nil_mem_leaves_node : [] ∈ (node m ch).leaves ↔ m = 0 := by
  rw [leaves_node]
  split <;> simp_all

@[simp] theorem cons_mem_vertices_node :
    j :: u ∈ (node m ch).vertices ↔ ∃ h : j < m, u ∈ (ch ⟨j, h⟩).vertices := by
  simp [vertices_node, Fin.exists_iff]

@[simp] theorem cons_mem_leaves_node :
    j :: u ∈ (node m ch).leaves ↔ ∃ h : j < m, u ∈ (ch ⟨j, h⟩).leaves := by
  rw [leaves_node]
  split
  · subst m
    simp
  · simp [Fin.exists_iff]

/-- A leaf is a vertex whose address cannot be extended by a single child index. -/
theorem mem_leaves_iff :
    u ∈ t.leaves ↔ u ∈ t.vertices ∧ ∀ j, u ++ [j] ∉ t.vertices := by
  induction t generalizing u with
  | node m ch ih =>
    cases u with
    | nil =>
      suffices m = 0 ↔ ∀ j, m ≤ j by simpa
      exact ⟨fun h j ↦ h.symm ▸ Nat.zero_le j, fun h ↦ Nat.eq_zero_of_le_zero (h 0)⟩
    | cons j u => by_cases hj : j < m <;> simp [hj, ih]

/-- Every leaf is a vertex. -/
theorem leaves_subset_vertices (t : OrderedTree) : t.leaves ⊆ t.vertices :=
  fun _ hu ↦ (mem_leaves_iff.mp hu).1

/-- The ancestors of a vertex, including the vertex itself, are all present. -/
theorem mem_vertices_of_prefix (hv : v ∈ t.vertices) (h : u <+: v) : u ∈ t.vertices := by
  induction t generalizing u v with
  | node m ch ih =>
    cases u with
    | nil => exact nil_mem_vertices _
    | cons j u =>
      cases v with
      | nil => simp at h
      | cons k v =>
        obtain ⟨rfl, huv⟩ := cons_prefix_cons.mp h
        obtain ⟨hj, hv⟩ := cons_mem_vertices_node.mp hv
        exact cons_mem_vertices_node.mpr ⟨hj, ih _ hv huv⟩

/-- The last common ancestor of two vertices is a vertex. Only the first endpoint
needs to be in the tree. -/
theorem take_commonPrefixLength_mem_vertices (hu : u ∈ t.vertices) (v : List ℕ) :
    u.take (u.commonPrefixLength v) ∈ t.vertices :=
  mem_vertices_of_prefix hu (take_prefix _ _)

/-- The number of vertex addresses of an ordered tree equals its order. -/
@[simp] theorem card_vertices (t : OrderedTree) : t.vertices.card = t.order := by
  induction t with
  | node m ch ih =>
    rw [vertices_node, card_insert_of_notMem (by simp), card_biUnion, order_node, add_comm]
    · simp [card_image_of_injective _ List.cons_injective, ih]
    · grind [Set.PairwiseDisjoint, Set.Pairwise, Finset.disjoint_left, Fin.ext]

/-- Counting leaf addresses gives the leaf statistic on ordered trees. -/
@[simp] theorem card_leaves (t : OrderedTree) : t.leaves.card = t.orderedLeaves := by
  induction t with
  | node m ch ih =>
    rw [leaves_node, orderedLeaves_node]
    split
    · simp
    rw [card_biUnion]
    · simp [card_image_of_injective _ List.cons_injective, ih]
    · grind [Set.PairwiseDisjoint, Set.Pairwise, Finset.disjoint_left, Fin.ext]

/-- Each tree admits a leaf sample, including the singleton tree. -/
theorem leaves_nonempty (t : OrderedTree) : t.leaves.Nonempty :=
  card_pos.mp (by rw [card_leaves]; exact t.one_le_orderedLeaves)

private theorem addressDist_eq_of_branches {n : ℕ} (e : Fin m ≃ Fin n)
    (g : Fin m → List ℕ → List ℕ) (f : List ℕ → List ℕ) (hroot : f [] = [])
    (hf : ∀ i : Fin m, ∀ u, f (i.val :: u) = (e i).val :: g i u)
    (hr : ∀ i, g i [] = [])
    (hd : ∀ i, ∀ u ∈ (ch i).vertices, ∀ v ∈ (ch i).vertices,
      addressDist (g i u) (g i v) = addressDist u v) :
    ∀ u ∈ (node m ch).vertices, ∀ v ∈ (node m ch).vertices,
      addressDist (f u) (f v) = addressDist u v := by
  have hlen (i : Fin m) (u) (hu : u ∈ (ch i).vertices) : (g i u).length = u.length := by
    simpa [hr] using hd i [] (nil_mem_vertices _) u hu
  rintro (_ | ⟨j, u⟩) hu (_ | ⟨k, v⟩) hv
  · rw [hroot]
  · obtain ⟨hk, hv⟩ := cons_mem_vertices_node.mp hv
    rw [hf ⟨k, hk⟩]
    simp [hroot, hlen _ _ hv]
  · obtain ⟨hj, hu⟩ := cons_mem_vertices_node.mp hu
    rw [hf ⟨j, hj⟩]
    simp [hroot, hlen _ _ hu]
  · obtain ⟨hj, hu⟩ := cons_mem_vertices_node.mp hu
    obtain ⟨hk, hv⟩ := cons_mem_vertices_node.mp hv
    rw [hf ⟨j, hj⟩, hf ⟨k, hk⟩]
    by_cases hjk : j = k
    · subst k
      simp [hd _ _ hu _ hv]
    · simp [Fin.val_inj, hjk, hlen _ _ hu, hlen _ _ hv]

/-- A change of ordered representative induces a single rooted isometry on vertices
which also takes the leaf set bijectively onto the leaf set. -/
theorem exists_bijOn_of_mk_eq {s t : OrderedTree} (h : ButcherTree.mk s = ButcherTree.mk t) :
    ∃ f : List ℕ → List ℕ, Set.BijOn f s.vertices t.vertices ∧ Set.BijOn f s.leaves t.leaves ∧
      f [] = [] ∧
      ∀ u ∈ s.vertices, ∀ v ∈ s.vertices, addressDist (f u) (f v) = addressDist u v := by
  induction s generalizing t with
  | node m ch ih =>
    obtain ⟨n, d⟩ := t
    have ho := congrArg ButcherTree.order h
    have hl := congrArg ButcherTree.leafCount h
    simp only [ButcherTree.order_mk, ButcherTree.leafCount_mk] at ho hl
    -- Match occurrences, even when several children have the same unordered shape.
    rw [ButcherTree.mk_node, ButcherTree.mk_node, ButcherTree.node_inj,
      ← Fin.univ_val_map, ← Fin.univ_val_map] at h
    obtain ⟨e, he⟩ := Function.exists_equiv_of_map_univ_eq h
    choose g hv hw hr hd using fun i ↦ ih i (congrFun he i).symm
    let f : List ℕ → List ℕ
      | [] => []
      | j :: u => if hj : j < m then (e ⟨j, hj⟩).val :: g ⟨j, hj⟩ u else []
    have hf (i : Fin m) (u : List ℕ) : f (i.val :: u) = (e i).val :: g i u := by
      simp [f, i.isLt]
    have dist_eq := addressDist_eq_of_branches (ch := ch) e g f rfl hf hr hd
    have inj : Set.InjOn f (node m ch).vertices := by
      intro u hu v hv' huv
      exact addressDist_eq_zero.mp (by rw [← dist_eq u hu v hv', huv, addressDist_self])
    have mv : Set.MapsTo f (node m ch).vertices (node n d).vertices := by
      rintro (_ | ⟨j, u⟩) hu
      · exact nil_mem_vertices _
      obtain ⟨hj, hu⟩ := cons_mem_vertices_node.mp hu
      rw [mem_coe, hf ⟨j, hj⟩]
      exact cons_mem_vertices_node.mpr ⟨(e _).isLt, (hv _).mapsTo hu⟩
    have ml : Set.MapsTo f (node m ch).leaves (node n d).leaves := by
      rintro (_ | ⟨j, u⟩) hu
      · have hmn : m = n := by simpa using Fintype.card_congr e
        simpa [f, hmn] using hu
      obtain ⟨hj, hu⟩ := cons_mem_leaves_node.mp hu
      rw [mem_coe, hf ⟨j, hj⟩]
      exact cons_mem_leaves_node.mpr ⟨(e _).isLt, (hw _).mapsTo hu⟩
    have il := inj.mono (coe_subset.mpr (leaves_subset_vertices _))
    exact ⟨f, ⟨mv, inj, surjOn_of_injOn_of_card_le _ mv inj (by simp [ho])⟩,
      ⟨ml, il, surjOn_of_injOn_of_card_le _ ml il (by simp [hl])⟩, rfl, dist_eq⟩

end TauCeti.OrderedTree
