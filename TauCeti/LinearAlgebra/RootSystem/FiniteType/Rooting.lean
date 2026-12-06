/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram
import TauCeti.LinearAlgebra.RootSystem.FiniteType.TwoDoubleEdges

/-!
# Rooting the diagram of a finite-type matrix

A *rooting* of the diagram of an integer matrix `A` is a height function on the indices for which
adjacent indices have distinct heights and every index has at most one neighbour of smaller height,
its parent. The diagram is then a forest, each component hanging from its unique index of least
height. This file asks moreover that each index `j` be joined to its parent `i` by the entry
`A j i = -1`: on its own side, every child is joined simply to its parent, whatever the
multiplicity of the edge.

Such a rooting is what lets one solve, one child at a time, equations of the shape
`μ j ^ (-A j i) = c i j * μ i ^ (-A i j)` along the edges in any group: the exponent on the child
side is `1`. Every finite-type matrix has one. Root each component of its diagram at an index of
least symmetrizer, and take the distance to the root as the height. The symmetrizer `d` changes
only across a multiple edge, and then the side with `A j i = -1` has the larger value. A child
joined to its parent by an entry below `-1` would therefore be lighter than its parent. The
symmetrizer would increase and then decrease along the path from the root, so that path would carry
two multiple edges, which a finite-type diagram forbids
(`TauCeti.IsFiniteType.apply_mul_apply_le_one_of_chain_of_two_le`).

## Main definitions

* `TauCeti.IsRooting`: a height function rooting the diagram of a matrix so that every child is
  joined to its parent by the entry `-1` on its own side.

## Main results

* `TauCeti.IsRooting.isAcyclic`: a diagram with a rooting is a forest.
* `TauCeti.IsRooting.neg_one_le_or_neg_one_le`: under a rooting, one of the two entries of every
  transposed pair of distinct indices is at least `-1`.
* `TauCeti.IsFiniteType.exists_isRooting`: **the diagram of a finite-type matrix has a rooting.**

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups II*,
  final section, for solving rescaling equations along a forest.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §11.4, for the
  single multiple edge of a connected finite-type diagram.
-/

public section

namespace TauCeti

open SimpleGraph

variable {B : Type*} {A : Matrix B B ℤ}

/-- A height function **roots** the diagram of `A` when adjacent indices have distinct heights,
every index has at most one neighbour of smaller height (its *parent*), and every index `j` with
parent `i` has `A j i = -1`. -/
structure IsRooting (A : Matrix B B ℤ) (height : B → ℕ) : Prop where
  /-- Adjacent indices have distinct heights. -/
  ne_of_adj ⦃i j : B⦄ : (diagramGraph A).Adj i j → height i ≠ height j
  /-- Every index has at most one neighbour of smaller height. -/
  eq_of_adj_of_lt ⦃i i' j : B⦄ : (diagramGraph A).Adj i j → (diagramGraph A).Adj i' j →
    height i < height j → height i' < height j → i = i'
  /-- Every child is joined to its parent by the entry `-1` on its own side. -/
  apply_eq_neg_one ⦃i j : B⦄ : (diagramGraph A).Adj i j → height i < height j → A j i = -1

namespace IsRooting

variable {height : B → ℕ}

/-- **A diagram with a rooting is a forest**: on a cycle, an index of greatest height would have two
neighbours of smaller height. -/
theorem isAcyclic (h : IsRooting A height) : (diagramGraph A).IsAcyclic :=
  isAcyclic_of_forall_adj_le_eq height fun _ _ _ hu hw hle hle' ↦
    h.eq_of_adj_of_lt hu.symm hw.symm (lt_of_le_of_ne hle (h.ne_of_adj hu.symm))
      (lt_of_le_of_ne hle' (h.ne_of_adj hw.symm))

/-- **Under a rooting, one entry of each transposed pair of distinct indices is at least `-1`.**
Entries off the diagram vanish on one side, and on an edge the child's entry is `-1`. -/
theorem neg_one_le_or_neg_one_le (h : IsRooting A height) {i j : B} (hij : i ≠ j) :
    -1 ≤ A i j ∨ -1 ≤ A j i := by
  by_cases hi : A i j = 0
  · exact Or.inl (by rw [hi]; norm_num)
  by_cases hj : A j i = 0
  · exact Or.inr (by rw [hj]; norm_num)
  have hadj : (diagramGraph A).Adj i j := diagramGraph_adj.mpr ⟨hij, hi, hj⟩
  rcases lt_or_gt_of_ne (h.ne_of_adj hadj) with hlt | hlt
  · exact Or.inr (h.apply_eq_neg_one hadj hlt).ge
  · exact Or.inl (h.apply_eq_neg_one hadj.symm hlt).ge

end IsRooting

namespace IsFiniteType

/-- On an edge of a finite-type diagram, the symmetrizer takes the same value at both ends exactly
when the edge is single. -/
private theorem apply_mul_apply_eq_one_iff (h : IsFiniteType A) {d : B → ℚ} (hd : ∀ i, 0 < d i)
    (hsym : ∀ i j, d i * (A i j : ℚ) = d j * (A j i : ℚ)) {i j : B}
    (hadj : (diagramGraph A).Adj i j) : A i j * A j i = 1 ↔ d i = d j := by
  obtain ⟨hij, hi, hj⟩ := diagramGraph_adj.mp hadj
  have hmem := h.apply_mul_apply_mem_of_ne hij
  have hi' : A i j ≤ -1 := by have := h.apply_le_zero_of_ne hij; omega
  have hj' : A j i ≤ -1 := by have := h.apply_le_zero_of_ne hij.symm; omega
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  have hs := hsym i j
  constructor
  · intro h1
    have ha : A i j = -1 := by nlinarith [mul_le_mul_of_nonpos_left hj' (by omega : A i j ≤ 0)]
    have hb : A j i = -1 := by nlinarith [mul_le_mul_of_nonpos_left hi' (by omega : A j i ≤ 0)]
    rw [ha, hb] at hs
    push_cast at hs
    linarith
  · intro hdij
    rw [hdij] at hs
    have heq : A i j = A j i := by exact_mod_cast mul_left_cancel₀ (hd j).ne' hs
    rw [heq] at hmem ⊢
    have hle : A j i * A j i ≤ 3 := by rcases hmem with h' | h' | h' | h' <;> linarith
    rcases (by omega : A j i = -1 ∨ A j i ≤ -2) with h1 | h2
    · rw [h1]; norm_num
    · nlinarith

/-- **If the symmetrizer differs at the start and at the penultimate vertex of a path of a
finite-type diagram, the last edge of the path is single.** The symmetrizer changes only across
multiple edges, so the path from its last change to the end would otherwise be a chain whose first
and last edges are multiple, which
`TauCeti.IsFiniteType.apply_mul_apply_le_one_of_chain_of_two_le` forbids; the diagram being a
forest, the path has no chords. -/
private theorem apply_mul_apply_le_one_of_isPath (h : IsFiniteType A) {d : B → ℚ}
    (hd : ∀ i, 0 < d i) (hsym : ∀ i j, d i * (A i j : ℚ) = d j * (A j i : ℚ)) {u v : B}
    {q : (diagramGraph A).Walk u v} (hq : q.IsPath) (hlen : 2 ≤ q.length)
    (hne : d u ≠ d (q.getVert (q.length - 1))) :
    A (q.getVert (q.length - 1)) v * A v (q.getVert (q.length - 1)) ≤ 1 := by
  classical
  -- The last edge before the penultimate vertex across which the symmetrizer changes.
  let P : ℕ → Prop := fun s ↦ d (q.getVert s) ≠ d (q.getVert (s + 1))
  have hex : ∃ s < q.length - 1, P s := by
    by_contra! hall
    have hconst : ∀ t ≤ q.length - 1, d u = d (q.getVert t) := by
      intro t height
      induction t with
      | zero => rw [Walk.getVert_zero]
      | succ t ih => rw [ih (by omega), not_not.mp (hall t (by omega))]
    exact hne (hconst _ le_rfl)
  obtain ⟨s₀, hs₀, hPs₀⟩ := hex
  obtain ⟨s, hs⟩ : ∃ s, Nat.findGreatest P (q.length - 2) = s := ⟨_, rfl⟩
  have hs_le : s ≤ q.length - 2 := hs ▸ Nat.findGreatest_le _
  have hPs : P s := hs ▸ Nat.findGreatest_spec (P := P) (by omega) hPs₀
  have hadj : ∀ t < q.length, (diagramGraph A).Adj (q.getVert t) (q.getVert (t + 1)) :=
    fun t height ↦ q.adj_getVert_succ height
  have hchain := h.apply_mul_apply_le_one_of_chain_of_two_le (m := q.length - s - 2)
    (v := fun t ↦ q.getVert (s + t))
    (fun a ha b hb hab ↦ by
      simp only [Set.mem_Iio] at ha hb
      have := hq.getVert_injOn (show s + a ≤ q.length by omega)
        (show s + b ≤ q.length by omega) hab
      omega)
    (fun a b hab hb ↦ by
      by_contra hc
      refine h.isAcyclic_diagramGraph.not_adj_getVert_of_add_one_lt hq (i := s + a) (j := s + b)
        (by omega) (by omega) ((h.diagramGraph_adj_iff).mpr ⟨fun heq ↦ ?_, hc⟩)
      have := hq.getVert_injOn (show s + a ≤ q.length by omega)
        (show s + b ≤ q.length by omega) heq
      omega)
    (fun t height height' ↦ by
      rw [← add_assoc]
      have hgt : Nat.findGreatest P (q.length - 2) < s + t := by omega
      exact (apply_mul_apply_eq_one_iff h hd hsym (hadj _ (by omega))).mpr
        (not_not.mp (Nat.findGreatest_is_greatest hgt (by omega))))
    (by
      have h1 := h.one_le_apply_mul_apply (diagramGraph_adj.mp (hadj s (by omega))).2.1
      have hne1 := mt (apply_mul_apply_eq_one_iff h hd hsym (hadj s (by omega))).mp hPs
      simp only [add_zero]
      omega)
  rwa [show s + (q.length - s - 2 + 1) = q.length - 1 by omega,
    show s + (q.length - s - 2 + 2) = q.length by omega, q.getVert_length] at hchain

/-- **On a path from an index `r` to `j` whose penultimate vertex is `i`, if `r` has symmetrizer at
most that of `j`, then `A j i = -1`.** Otherwise the edge from `i` to `j` is multiple with `i` the
heavier end, so the symmetrizer differs at `r` and at `i`, and the last edge would be single. -/
private theorem apply_eq_neg_one_of_isPath (h : IsFiniteType A) {d : B → ℚ} (hd : ∀ i, 0 < d i)
    (hsym : ∀ i j, d i * (A i j : ℚ) = d j * (A j i : ℚ)) {r i j : B}
    {q : (diagramGraph A).Walk r j} (hq : q.IsPath) (hpen : q.getVert (q.length - 1) = i)
    (hadj : (diagramGraph A).Adj i j) (hr : d r ≤ d j) : A j i = -1 := by
  obtain ⟨hij, hi0, hj0⟩ := diagramGraph_adj.mp hadj
  have hmem := h.apply_mul_apply_mem_of_ne hij
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  have hi' : A i j ≤ -1 := by have := h.apply_le_zero_of_ne hij; omega
  have hj' : A j i ≤ -1 := by have := h.apply_le_zero_of_ne hij.symm; omega
  by_contra hne
  have hj2 : A j i ≤ -2 := by omega
  have hi1 : A i j = -1 := by rcases hmem with h0 | h1 | h2 | h3 <;> nlinarith
  -- The parent is strictly heavier than the child, hence than the root.
  have hdij : d r < d i := by
    have hs := hsym i j
    rw [hi1] at hs
    push_cast at hs
    have hcast : ((A j i : ℤ) : ℚ) ≤ -2 := by exact_mod_cast hj2
    nlinarith [hd j]
  have hne0 : d r ≠ d (q.getVert (q.length - 1)) := by
    rw [hpen]
    exact hdij.ne
  have hlen : 2 ≤ q.length := by
    by_contra hc
    exact hne0 (by rw [show q.length - 1 = 0 by omega, Walk.getVert_zero])
  have hlast := apply_mul_apply_le_one_of_isPath h hd hsym hq hlen hne0
  rw [hpen, hi1] at hlast
  linarith

/-- **The diagram of a finite-type matrix has a rooting**: a height function for which adjacent
indices have distinct heights, every index has at most one neighbour of smaller height, and every
index `j` with such a neighbour `i` has `A j i = -1`.

Each component is rooted at an index of least symmetrizer, with the distance to that root as the
height. -/
theorem exists_isRooting (h : IsFiniteType A) : ∃ height : B → ℕ, IsRooting A height := by
  classical
  have := h.finite
  have : Fintype B := Fintype.ofFinite B
  set G := diagramGraph A
  have hac : G.IsAcyclic := h.isAcyclic_diagramGraph
  obtain ⟨d, hd, hpd⟩ := h.exists_symmetrizer
  -- In each component, choose a root of least symmetrizer.
  have hroot : ∀ C : G.ConnectedComponent, ∃ r, G.connectedComponentMk r = C ∧
      ∀ v, G.connectedComponentMk v = C → d r ≤ d v := fun C ↦ by
    obtain ⟨v, hv⟩ := C.nonempty_supp
    obtain ⟨r, hr, hmin⟩ :=
      (Finset.univ.filter fun v ↦ G.connectedComponentMk v = C).exists_min_image d
        ⟨v, by simpa using hv⟩
    exact ⟨r, by simpa using hr, fun v hv ↦ hmin v (by simpa using hv)⟩
  choose root hrootC hrootmin using hroot
  let r : B → B := fun v ↦ root (G.connectedComponentMk v)
  have hr_reach : ∀ v, G.Reachable (r v) v := fun v ↦
    ConnectedComponent.exact (hrootC (G.connectedComponentMk v))
  have hr_adj : ∀ {i j}, G.Adj i j → r i = r j := fun hadj ↦ by
    simp only [r, ConnectedComponent.sound hadj.reachable]
  -- Uniqueness of the parent, from the uniqueness of the neighbour closer to the root.
  have huniq : ∀ ⦃i i' j : B⦄, G.Adj i j → G.Adj i' j → G.dist (r i) i < G.dist (r j) j →
      G.dist (r i') i' < G.dist (r j) j → i = i' := by
    intro i i' j hi hi' hlt hlt'
    rw [hr_adj hi] at hlt
    rw [hr_adj hi'] at hlt'
    have hjr : j ≠ r j := by
      intro hjr
      have h0 : G.dist (r j) j = 0 := by rw [← hjr]; exact SimpleGraph.dist_self
      omega
    exact (hac.existsUnique_adj_dist_lt (hr_reach j) hjr).unique ⟨hi.symm, hlt⟩ ⟨hi'.symm, hlt'⟩
  refine ⟨fun v ↦ G.dist (r v) v, ?_, huniq, ?_⟩
  · intro i j hadj
    rw [hr_adj hadj]
    exact hac.dist_ne_of_adj hadj (by rw [← hr_adj hadj]; exact hr_reach i)
  -- The parent `i` of `j` is the penultimate vertex of a shortest path from the root to `j`.
  intro i j hadj hlt
  obtain ⟨q, hq, hqlen⟩ := (hr_reach j).exists_path_of_dist
  have hn0 : 0 < q.length := hqlen ▸ (Nat.zero_le _).trans_lt ((hr_adj hadj) ▸ hlt)
  have hadj' : G.Adj (q.getVert (q.length - 1)) j := by
    simpa [Nat.sub_add_cancel hn0] using q.adj_getVert_succ (i := q.length - 1) (by omega)
  have hle : G.dist (r j) (q.getVert (q.length - 1)) < G.dist (r j) j := by
    have := G.dist_le (q.take (q.length - 1))
    rw [Walk.take_length, min_eq_left (by omega)] at this
    omega
  have hpen : q.getVert (q.length - 1) = i := huniq hadj' hadj (by rwa [hr_adj hadj']) hlt
  exact apply_eq_neg_one_of_isPath h hd (fun i j ↦ by simpa using hpd.isHermitian.apply j i) hq
    hpen hadj (hrootmin _ j rfl)

end IsFiniteType

end TauCeti
