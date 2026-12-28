/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import TauCeti.Combinatorics.Graph.Orientation.Harmonic

/-!
# Subdividing the edges of a metric multigraph

Fix a multigraph `G` with chosen endpoint maps `tail` and `head` on its actual edges. Given a
number `k e` of new vertices for every actual edge `e`, the graph `Graph.subdivide tail head k`
replaces `e` by a chain of `k e + 1` consecutive edges from `tail e` to `head e`: its vertices are
the old vertices `Sum.inl v` and the new vertices `Sum.inr (e, j)` for `1 ≤ j ≤ k e`, and its
edges are the pairs `(e, i)` with `i ≤ k e`, the `i`-th piece of `e`. The pieces come with the
orientation `Graph.subdivideOrientation`, from node `i` to node `i + 1` of the chain. When the
endpoint maps come from an orientation of `G`, this is the subdivision of `G`; the incidence of
`G` is otherwise not used, in line with the cochain API of
`TauCeti.Combinatorics.Graph.HarmonicCochain`.

Keep the metric fixed: if the edge `e` of length `ℓ e` is cut into pieces of rational lengths
`piece e i` with `∑ i, piece e i = ℓ e`, a jump `c e` on `e` is spread over the pieces
proportionally to their lengths, `c (e, i) = (piece e i / ℓ e) * c e` (`Graph.subdivideExtend`),
and a cochain on the pieces is restricted back by adding its values along each chain
(`Graph.subdivideRestrict`). Over a field of characteristic zero, restriction undoes extension,
extension preserves the current `c / ℓ` on every piece, and the two maps are adjoint for the
length-weighted edge pairings. Both maps preserve exact cochains, and a cochain on the pieces
summing to zero along every chain is exact, so restriction identifies the cochains modulo exact
cochains. For nonzero piece lengths, a harmonic cochain on the pieces has constant current along
every chain, and an extended cochain is harmonic exactly when the original one is, so extension and
restriction identify the harmonic cochains of the two graphs. For positive lengths they commute
with harmonic projection, so the harmonic representative of a cohomology class does not depend on
the subdivision. Cutting an edge into `m` equal pieces gives the jump `c e / m` on every piece,
not `c e`.

## Main definitions

* `Graph.subdivide`: the graph obtained by subdividing every edge into a chain.
* `Graph.subdivideOrientation`: the orientation of the pieces along their chains.
* `Graph.subdivideLength`: the metric on the pieces.
* `Graph.subdivideExtend`: proportional extension of cochains to the pieces.
* `Graph.subdivideRestrict`: restriction of cochains by summing along the chains.
* `Graph.subdividePotential`: the potential obtained by linear interpolation along the chains.
* `Graph.subdivideHarmonicEquiv`: the identification of harmonic cochains.
* `Graph.subdivideCohomologyEquiv`: the identification of cochains modulo exact cochains.

## Main results

* `Graph.subdivideRestrict_subdivideExtend`: restriction undoes extension.
* `Graph.subdivideExtend_edgeDifferential`, `Graph.subdivideRestrict_edgeDifferential`: both maps
  send exact cochains to exact cochains.
* `Graph.mem_exactCochains_of_subdivideRestrict_eq_zero`: a cochain whose sum along every chain
  vanishes is exact.
* `Graph.edgeDivergence_subdivideExtend_subdivideVertex`,
  `Graph.edgeDivergence_subdivideExtend_subdivideInterior`: the divergence of an extended cochain
  is the old divergence at old vertices and vanishes at the new vertices.
* `Graph.subdivideExtend_subdivideRestrict_of_mem_harmonicCochains`: a harmonic cochain on the
  pieces has constant current along each chain, so it is extended from its restriction.
* `Graph.edgePairing_subdivideExtend`, `Graph.edgePairing_subdivideExtend_subdivideExtend`:
  extension is adjoint to restriction and preserves the edge pairing.
* `Graph.harmonicProjectionOnto_subdivideExtend`, `Graph.harmonicProjectionOnto_subdivideRestrict`:
  extension and restriction commute with harmonic projection.

## References

* A. Besser and S. L. Zerbes, *Vologodsky integration on curves with semi-stable reduction*,
  arXiv:1711.06950, Corollary 1.2 and the subdivision argument preceding it.
* A. Besser, *p-adic heights and Vologodsky integration*, arXiv:1711.06957, Proposition 4.12(3).
-/

public section

open Finset

namespace Graph

variable {V E : Type*} {G : Graph V E}

/-! ### The subdivided graph -/

section Construction

variable (tail head : G.edgeSet → G.vertexSet) (k : G.edgeSet → ℕ)

/-- The nodes of the chain replacing the edge `e`: node `0` is the tail of `e`, node `k e + 1` its
head, and node `j` with `1 ≤ j ≤ k e` is the new vertex `Sum.inr (e, j)`. -/
def subdivideNode (e : G.edgeSet) (j : ℕ) : V ⊕ (G.edgeSet × ℕ) :=
  if j = 0 then .inl (tail e) else if j = k e + 1 then .inl (head e) else .inr (e, j)

@[simp]
theorem subdivideNode_zero (e : G.edgeSet) : subdivideNode tail head k e 0 = .inl (tail e) := by
  simp [subdivideNode]

@[simp]
theorem subdivideNode_self_add_one (e : G.edgeSet) :
    subdivideNode tail head k e (k e + 1) = .inl (head e) := by
  simp [subdivideNode]

/-- The interior nodes of a chain are new vertices. -/
theorem subdivideNode_of_ne (e : G.edgeSet) {j : ℕ} (h₀ : j ≠ 0) (h₁ : j ≠ k e + 1) :
    subdivideNode tail head k e j = .inr (e, j) := by
  simp [subdivideNode, h₀, h₁]

/-- A node of a chain is an old vertex only at the two ends of the chain. -/
theorem subdivideNode_eq_inl_iff (e : G.edgeSet) (j : ℕ) (v : V) :
    subdivideNode tail head k e j = .inl v ↔
      j = 0 ∧ (tail e : V) = v ∨ j = k e + 1 ∧ (head e : V) = v := by
  unfold subdivideNode
  split_ifs with h₀ h₁ <;> simp_all

/-- The interior nodes of the chains are the new vertices, each on exactly one chain. -/
theorem subdivideNode_eq_inr_iff (e : G.edgeSet) (j : ℕ) (p : G.edgeSet × ℕ) :
    subdivideNode tail head k e j = .inr p ↔ j ≠ 0 ∧ j ≠ k e + 1 ∧ (e, j) = p := by
  unfold subdivideNode
  split_ifs with h₀ h₁ <;> simp_all

/-- The nodes of a chain, from its tail to its head, lie in the vertex set of the subdivided
graph. -/
theorem subdivideNode_mem (e : G.edgeSet) {j : ℕ} (hj : j ≤ k e + 1) :
    subdivideNode tail head k e j ∈
      Sum.inl '' G.vertexSet ∪ Sum.inr '' {p : G.edgeSet × ℕ | 1 ≤ p.2 ∧ p.2 ≤ k p.1} := by
  unfold subdivideNode
  split_ifs with h₀ h₁
  · exact .inl ⟨_, (tail e).property, rfl⟩
  · exact .inl ⟨_, (head e).property, rfl⟩
  · exact .inr ⟨(e, j), ⟨by dsimp only; omega, by dsimp only; omega⟩, rfl⟩

/-- The graph obtained from the endpoint maps `tail` and `head` by replacing every actual edge
`e` with a chain of `k e + 1` edges `(e, 0), …, (e, k e)` through `k e` new vertices
`Sum.inr (e, 1), …, Sum.inr (e, k e)`. Parallel edges and loops are subdivided separately. -/
def subdivide : Graph (V ⊕ (G.edgeSet × ℕ)) (G.edgeSet × ℕ) where
  vertexSet := Sum.inl '' G.vertexSet ∪ Sum.inr '' {p | 1 ≤ p.2 ∧ p.2 ≤ k p.1}
  IsLink a x y := a.2 ≤ k a.1 ∧
    (x = subdivideNode tail head k a.1 a.2 ∧ y = subdivideNode tail head k a.1 (a.2 + 1) ∨
      x = subdivideNode tail head k a.1 (a.2 + 1) ∧ y = subdivideNode tail head k a.1 a.2)
  edgeSet := {a | a.2 ≤ k a.1}
  isLink_symm _ _ := ⟨fun _ _ h ↦ ⟨h.1, h.2.symm.imp And.symm And.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h h' := by
    rcases h with ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      rcases h' with ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp
  edge_mem_iff_exists_isLink _ := ⟨fun h ↦ ⟨_, _, h, .inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
  left_mem_of_isLink _ _ _ h := by
    rcases h with ⟨h, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ <;> exact subdivideNode_mem tail head k _ (by omega)

@[simp, grind =]
theorem mem_subdivide_vertexSet (x : V ⊕ (G.edgeSet × ℕ)) :
    x ∈ (subdivide tail head k).vertexSet ↔
      x ∈ Sum.inl '' G.vertexSet ∪ Sum.inr '' {p : G.edgeSet × ℕ | 1 ≤ p.2 ∧ p.2 ≤ k p.1} :=
  (Iff.rfl)

@[simp, grind =]
theorem mem_subdivide_edgeSet (a : G.edgeSet × ℕ) :
    a ∈ (subdivide tail head k).edgeSet ↔ a.2 ≤ k a.1 :=
  (Iff.rfl)

/-- The index of a piece is at most the number of new vertices on its edge. -/
theorem subdivide_edgeSet_snd_le (a : (subdivide tail head k).edgeSet) : a.val.2 ≤ k a.val.1 :=
  (mem_subdivide_edgeSet tail head k _).1 a.property

@[simp, grind =]
theorem subdivide_isLink (a : G.edgeSet × ℕ) (x y : V ⊕ (G.edgeSet × ℕ)) :
    (subdivide tail head k).IsLink a x y ↔ a.2 ≤ k a.1 ∧
      (x = subdivideNode tail head k a.1 a.2 ∧ y = subdivideNode tail head k a.1 (a.2 + 1) ∨
        x = subdivideNode tail head k a.1 (a.2 + 1) ∧ y = subdivideNode tail head k a.1 a.2) :=
  (Iff.rfl)

/-- The orientation of the subdivided graph along its chains: the piece `(e, i)` points from
node `i` to node `i + 1` of the chain of `e`, so that each chain runs from `tail e` to
`head e`. -/
def subdivideOrientation : (subdivide tail head k).Orientation where
  tail a := ⟨subdivideNode tail head k a.val.1 a.val.2,
    subdivideNode_mem tail head k _ (Nat.le_succ_of_le (subdivide_edgeSet_snd_le _ _ _ a))⟩
  head a := ⟨subdivideNode tail head k a.val.1 (a.val.2 + 1),
    subdivideNode_mem tail head k _ (Nat.succ_le_succ (subdivide_edgeSet_snd_le _ _ _ a))⟩
  isLink a := ⟨subdivide_edgeSet_snd_le _ _ _ a, .inl ⟨rfl, rfl⟩⟩

@[simp]
theorem coe_subdivideOrientation_tail (a : (subdivide tail head k).edgeSet) :
    ((subdivideOrientation tail head k).tail a : V ⊕ (G.edgeSet × ℕ)) =
      subdivideNode tail head k a.val.1 a.val.2 :=
  (rfl)

@[simp]
theorem coe_subdivideOrientation_head (a : (subdivide tail head k).edgeSet) :
    ((subdivideOrientation tail head k).head a : V ⊕ (G.edgeSet × ℕ)) =
      subdivideNode tail head k a.val.1 (a.val.2 + 1) :=
  (rfl)

/-- An old vertex as a vertex of the subdivided graph. -/
def subdivideVertex (v : G.vertexSet) : (subdivide tail head k).vertexSet :=
  ⟨.inl v, .inl ⟨v, v.property, rfl⟩⟩

@[simp]
theorem coe_subdivideVertex (v : G.vertexSet) :
    (subdivideVertex tail head k v : V ⊕ (G.edgeSet × ℕ)) = .inl v :=
  (rfl)

/-- Distinct old vertices remain distinct in the subdivided graph. -/
theorem subdivideVertex_injective : Function.Injective (subdivideVertex tail head k) :=
  fun _ _ h ↦ Subtype.ext (Sum.inl_injective (congrArg Subtype.val h))

/-- The new vertex `Sum.inr (e, i + 1)` of the chain of `e`, for `i < k e`. -/
def subdivideInterior (e : G.edgeSet) (i : Fin (k e)) : (subdivide tail head k).vertexSet :=
  ⟨.inr (e, i + 1), .inr ⟨(e, i + 1), ⟨by dsimp only; omega, by dsimp only; omega⟩, rfl⟩⟩

@[simp]
theorem coe_subdivideInterior (e : G.edgeSet) (i : Fin (k e)) :
    (subdivideInterior tail head k e i : V ⊕ (G.edgeSet × ℕ)) = .inr (e, i + 1) :=
  (rfl)

/-- Every vertex of the subdivided graph is an old vertex or a new vertex of some chain. -/
theorem subdivideVertex_or_subdivideInterior (x : (subdivide tail head k).vertexSet) :
    (∃ v, x = subdivideVertex tail head k v) ∨ ∃ e i, x = subdivideInterior tail head k e i := by
  obtain ⟨x, ⟨v, hv, rfl⟩ | ⟨⟨e, j⟩, ⟨h₁, h₂⟩, rfl⟩⟩ := x
  · exact .inl ⟨⟨v, hv⟩, rfl⟩
  · refine .inr ⟨e, ⟨j - 1, by simp only at h₂; omega⟩, Subtype.ext ?_⟩
    simp only [coe_subdivideInterior, Sum.inr.injEq, Prod.mk.injEq, true_and]
    simp only at h₁
    omega

/-- Distinct positions on the chains give distinct new vertices. -/
theorem subdivideInterior_injective :
    Function.Injective fun p : Σ e : G.edgeSet, Fin (k e) ↦
      subdivideInterior tail head k p.1 p.2 := by
  rintro ⟨e, i⟩ ⟨e', i'⟩ h
  have h' := congrArg Subtype.val h
  simp only [coe_subdivideInterior, Sum.inr.injEq, Prod.mk.injEq, add_left_inj] at h'
  obtain ⟨rfl, h'⟩ := h'
  rw [Fin.val_inj] at h'
  rw [h']

/-- The new vertices are distinct from the old ones. -/
theorem subdivideVertex_ne_subdivideInterior (v : G.vertexSet) (e : G.edgeSet) (i : Fin (k e)) :
    subdivideVertex tail head k v ≠ subdivideInterior tail head k e i := by
  intro h
  simpa using congrArg Subtype.val h

/-- The vertex at the node `j` of the chain of `e` is its tail for `j = 0`, its head for
`j = k e + 1`, and the new vertex `subdivideInterior e i` for `j = i + 1` with `i < k e`. -/
theorem coe_eq_subdivideNode_iff (x : (subdivide tail head k).vertexSet) (e : G.edgeSet)
    (j : ℕ) :
    (x : V ⊕ (G.edgeSet × ℕ)) = subdivideNode tail head k e j ↔
      j = 0 ∧ x = subdivideVertex tail head k (tail e) ∨
        j = k e + 1 ∧ x = subdivideVertex tail head k (head e) ∨
          ∃ i : Fin (k e), j = i + 1 ∧ x = subdivideInterior tail head k e i := by
  rcases subdivideVertex_or_subdivideInterior tail head k x with ⟨v, rfl⟩ | ⟨e', i, rfl⟩
  · rw [coe_subdivideVertex, eq_comm, subdivideNode_eq_inl_iff]
    simp [Subtype.ext_iff, eq_comm]
  · rw [coe_subdivideInterior, eq_comm, subdivideNode_eq_inr_iff]
    constructor
    · rintro ⟨-, -, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact .inr (.inr ⟨i, rfl, rfl⟩)
    · rintro (⟨-, h⟩ | ⟨-, h⟩ | ⟨i', rfl, h⟩)
      · exact (subdivideVertex_ne_subdivideInterior tail head k _ _ _ h.symm).elim
      · exact (subdivideVertex_ne_subdivideInterior tail head k _ _ _ h.symm).elim
      · obtain ⟨rfl, h⟩ := Sigma.mk.inj (subdivideInterior_injective tail head k h)
        obtain rfl := eq_of_heq h
        exact ⟨by omega, by omega, rfl⟩

/-- The vertices of the subdivided graph are the old vertices and the new vertices of the
chains. -/
noncomputable def subdivideVertexEquiv :
    (subdivide tail head k).vertexSet ≃ G.vertexSet ⊕ Σ e : G.edgeSet, Fin (k e) :=
  (Equiv.ofBijective (Sum.elim (subdivideVertex tail head k)
      fun p ↦ subdivideInterior tail head k p.1 p.2) <| by
    refine ⟨?_, fun x ↦ ?_⟩
    · rintro (v | p) (v' | p') h
      · exact congrArg Sum.inl (subdivideVertex_injective tail head k h)
      · exact (subdivideVertex_ne_subdivideInterior tail head k _ _ _ h).elim
      · exact (subdivideVertex_ne_subdivideInterior tail head k _ _ _ h.symm).elim
      · exact congrArg Sum.inr (subdivideInterior_injective tail head k h)
    · rcases subdivideVertex_or_subdivideInterior tail head k x with ⟨v, rfl⟩ | ⟨e, i, rfl⟩
      · exact ⟨.inl v, rfl⟩
      · exact ⟨.inr ⟨e, i⟩, rfl⟩).symm

@[simp]
theorem subdivideVertexEquiv_symm_inl (v : G.vertexSet) :
    (subdivideVertexEquiv tail head k).symm (.inl v) = subdivideVertex tail head k v :=
  (rfl)

@[simp]
theorem subdivideVertexEquiv_symm_inr (p : Σ e : G.edgeSet, Fin (k e)) :
    (subdivideVertexEquiv tail head k).symm (.inr p) = subdivideInterior tail head k p.1 p.2 :=
  (rfl)

@[simp]
theorem subdivideVertexEquiv_subdivideVertex (v : G.vertexSet) :
    subdivideVertexEquiv tail head k (subdivideVertex tail head k v) = .inl v := by
  rw [← Equiv.eq_symm_apply, subdivideVertexEquiv_symm_inl]

@[simp]
theorem subdivideVertexEquiv_subdivideInterior (e : G.edgeSet) (i : Fin (k e)) :
    subdivideVertexEquiv tail head k (subdivideInterior tail head k e i) = .inr ⟨e, i⟩ := by
  rw [← Equiv.eq_symm_apply, subdivideVertexEquiv_symm_inr]

/-- The `i`-th piece of the chain replacing the edge `e`. -/
def subdivideEdge (e : G.edgeSet) (i : Fin (k e + 1)) : (subdivide tail head k).edgeSet :=
  ⟨(e, i), Nat.lt_succ_iff.1 i.isLt⟩

@[simp]
theorem coe_subdivideEdge (e : G.edgeSet) (i : Fin (k e + 1)) :
    (subdivideEdge tail head k e i : G.edgeSet × ℕ) = (e, (i : ℕ)) :=
  (rfl)

/-- The position of a piece in the chain of its edge. -/
def subdivideEdgeIndex (a : (subdivide tail head k).edgeSet) : Fin (k a.val.1 + 1) :=
  ⟨a.val.2, Nat.lt_succ_of_le (subdivide_edgeSet_snd_le _ _ _ a)⟩

@[simp]
theorem coe_subdivideEdgeIndex (a : (subdivide tail head k).edgeSet) :
    (subdivideEdgeIndex tail head k a : ℕ) = a.val.2 :=
  (rfl)

/-- Every edge of the subdivided graph is a piece of the chain of its edge. -/
@[simp]
theorem subdivideEdge_subdivideEdgeIndex (a : (subdivide tail head k).edgeSet) :
    subdivideEdge tail head k a.val.1 (subdivideEdgeIndex tail head k a) = a :=
  (rfl)

/-- Two functions on the edges of the subdivided graph agree when they agree on every piece. -/
theorem funext_subdivideEdge {M : Sort*} {F F' : (subdivide tail head k).edgeSet → M}
    (h : ∀ e i, F (subdivideEdge tail head k e i) = F' (subdivideEdge tail head k e i)) :
    F = F' := by
  ext a
  rw [← subdivideEdge_subdivideEdgeIndex tail head k a]
  exact h _ _

/-- The edges of the subdivided graph are the pieces of the chains. -/
def subdivideEdgeEquiv : (subdivide tail head k).edgeSet ≃ Σ e : G.edgeSet, Fin (k e + 1) where
  toFun a := ⟨a.val.1, subdivideEdgeIndex tail head k a⟩
  invFun p := subdivideEdge tail head k p.1 p.2
  left_inv := subdivideEdge_subdivideEdgeIndex tail head k
  right_inv _ := rfl

@[simp]
theorem subdivideEdgeEquiv_apply (a : (subdivide tail head k).edgeSet) :
    subdivideEdgeEquiv tail head k a = ⟨a.val.1, subdivideEdgeIndex tail head k a⟩ :=
  (rfl)

@[simp]
theorem subdivideEdgeEquiv_symm_apply (p : Σ e : G.edgeSet, Fin (k e + 1)) :
    (subdivideEdgeEquiv tail head k).symm p = subdivideEdge tail head k p.1 p.2 :=
  (rfl)

instance [Fintype G.edgeSet] : Fintype (subdivide tail head k).edgeSet :=
  Fintype.ofEquiv _ (subdivideEdgeEquiv tail head k).symm

/-- A sum over the edges of the subdivided graph is a sum over the pieces of every chain. -/
theorem sum_subdivide_edgeSet [Fintype G.edgeSet] {M : Type*} [AddCommMonoid M]
    (F : (subdivide tail head k).edgeSet → M) :
    ∑ a, F a = ∑ e, ∑ i, F (subdivideEdge tail head k e i) := by
  rw [← (subdivideEdgeEquiv tail head k).symm.sum_comp, Fintype.sum_sigma]
  simp only [subdivideEdgeEquiv_symm_apply]

/-- The tail of a piece is an old vertex `v` exactly when it is the first piece of an edge with
tail `v`. -/
theorem subdivideOrientation_tail_eq_subdivideVertex_iff (a : (subdivide tail head k).edgeSet)
    (v : G.vertexSet) :
    (subdivideOrientation tail head k).tail a = subdivideVertex tail head k v ↔
      a.val.2 = 0 ∧ tail a.val.1 = v := by
  have ha := subdivide_edgeSet_snd_le tail head k a
  rw [Subtype.ext_iff, coe_subdivideOrientation_tail, coe_subdivideVertex,
    subdivideNode_eq_inl_iff, Subtype.ext_iff]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h
    · omega
  · exact .inl

/-- The head of a piece is an old vertex `v` exactly when it is the last piece of an edge with
head `v`. -/
theorem subdivideOrientation_head_eq_subdivideVertex_iff (a : (subdivide tail head k).edgeSet)
    (v : G.vertexSet) :
    (subdivideOrientation tail head k).head a = subdivideVertex tail head k v ↔
      a.val.2 = k a.val.1 ∧ head a.val.1 = v := by
  rw [Subtype.ext_iff, coe_subdivideOrientation_head, coe_subdivideVertex,
    subdivideNode_eq_inl_iff, Subtype.ext_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, h'⟩)
    · omega
    · exact ⟨by omega, h'⟩
  · rintro ⟨h, h'⟩
    exact .inr ⟨by omega, h'⟩

/-- The only piece leaving the new vertex `Sum.inr (e, i + 1)` is the piece `i + 1` of `e`. -/
theorem subdivideOrientation_tail_eq_subdivideInterior_iff (a : (subdivide tail head k).edgeSet)
    (e : G.edgeSet) (i : Fin (k e)) :
    (subdivideOrientation tail head k).tail a = subdivideInterior tail head k e i ↔
      a = subdivideEdge tail head k e i.succ := by
  obtain ⟨⟨e', j⟩, hj⟩ := a
  rw [Subtype.ext_iff, coe_subdivideOrientation_tail, coe_subdivideInterior,
    subdivideNode_eq_inr_iff, Subtype.ext_iff, coe_subdivideEdge]
  simp only [Prod.mk.injEq, Fin.val_succ]
  constructor
  · rintro ⟨-, -, rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by omega, by omega, rfl, rfl⟩

/-- The only piece entering the new vertex `Sum.inr (e, i + 1)` is the piece `i` of `e`. -/
theorem subdivideOrientation_head_eq_subdivideInterior_iff (a : (subdivide tail head k).edgeSet)
    (e : G.edgeSet) (i : Fin (k e)) :
    (subdivideOrientation tail head k).head a = subdivideInterior tail head k e i ↔
      a = subdivideEdge tail head k e i.castSucc := by
  obtain ⟨⟨e', j⟩, hj⟩ := a
  rw [Subtype.ext_iff, coe_subdivideOrientation_head, coe_subdivideInterior,
    subdivideNode_eq_inr_iff, Subtype.ext_iff, coe_subdivideEdge]
  simp only [Prod.mk.injEq, Fin.val_castSucc, add_left_inj]
  constructor
  · rintro ⟨-, -, rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by omega, by omega, rfl, rfl⟩

/-- The lengths of the pieces: the piece `(e, i)` has length `piece e i`. -/
def subdivideLength (piece : G.edgeSet → ℕ → ℚ) : (subdivide tail head k).edgeSet → ℚ :=
  fun a ↦ piece a.val.1 a.val.2

@[simp]
theorem subdivideLength_apply (piece : G.edgeSet → ℕ → ℚ) (a : (subdivide tail head k).edgeSet) :
    subdivideLength tail head k piece a = piece a.val.1 a.val.2 :=
  (rfl)

/-- Pieces of positive length give a positive metric on the subdivided graph. -/
theorem subdivideLength_pos {piece : G.edgeSet → ℕ → ℚ}
    (hpos : ∀ e (i : Fin (k e + 1)), 0 < piece e i) (a : (subdivide tail head k).edgeSet) :
    0 < subdivideLength tail head k piece a :=
  hpos a.val.1 (subdivideEdgeIndex tail head k a)

end Construction

/-- An edge cut into pieces of positive lengths has positive length. -/
theorem length_pos_of_sum_piece {k : G.edgeSet → ℕ} {length : G.edgeSet → ℚ}
    {piece : G.edgeSet → ℕ → ℚ} (hsum : ∀ e, ∑ i : Fin (k e + 1), piece e i = length e)
    (hpos : ∀ e (i : Fin (k e + 1)), 0 < piece e i) (e : G.edgeSet) : 0 < length e :=
  hsum e ▸ Finset.sum_pos (fun i _ ↦ hpos e i) Finset.univ_nonempty

/-! ### Extension and restriction of cochains -/

section Cochains

variable (K : Type*) [Field K] (R : Type*) (tail head : G.edgeSet → G.vertexSet) (k : G.edgeSet → ℕ)
  (length : G.edgeSet → ℚ) (piece : G.edgeSet → ℕ → ℚ)

/-- Extension of a cochain to the pieces, keeping the metric: the jump `c e` is spread over the
pieces of `e` proportionally to their lengths, `c (e, i) = (piece e i / ℓ e) * c e`. -/
noncomputable def subdivideExtend :
    (G.edgeSet → K) →ₗ[K] ((subdivide tail head k).edgeSet → K) where
  toFun c a := ((piece a.val.1 a.val.2 / length a.val.1 : ℚ) : K) * c a.val.1
  map_add' c d := by
    ext a
    simp [mul_add]
  map_smul' r c := by
    ext a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp]
theorem subdivideExtend_apply (c : G.edgeSet → K) (a : (subdivide tail head k).edgeSet) :
    subdivideExtend K tail head k length piece c a =
      ((piece a.val.1 a.val.2 / length a.val.1 : ℚ) : K) * c a.val.1 :=
  (rfl)

/-- Restriction of a cochain on the pieces: the jump on an old edge is the sum of the jumps along
its chain. -/
def subdivideRestrict [Semiring R] :
    ((subdivide tail head k).edgeSet → R) →ₗ[R] (G.edgeSet → R) where
  toFun c e := ∑ i, c (subdivideEdge tail head k e i)
  map_add' c d := by
    ext e
    simp [Finset.sum_add_distrib]
  map_smul' r c := by
    ext e
    simp [Finset.mul_sum]

@[simp]
theorem subdivideRestrict_apply [Semiring R]
    (c : (subdivide tail head k).edgeSet → R) (e : G.edgeSet) :
    subdivideRestrict R tail head k c e = ∑ i, c (subdivideEdge tail head k e i) :=
  (rfl)

/-- Restriction as a sum over the indices `0, …, k e` of the pieces of `e`. -/
theorem subdivideRestrict_apply_eq_sum_range [Semiring R]
    (c : (subdivide tail head k).edgeSet → R) (e : G.edgeSet) :
    subdivideRestrict R tail head k c e = ∑ i ∈ range (k e + 1),
      if h : i < k e + 1 then c (subdivideEdge tail head k e ⟨i, h⟩) else 0 :=
  Finset.sum_fin_eq_sum_range _

variable [CharZero K]

/-- Cutting every edge into `k e + 1` equal pieces divides every jump by `k e + 1`. -/
theorem subdivideExtend_apply_of_eq_div (c : G.edgeSet → K) (a : (subdivide tail head k).edgeSet)
    (hℓ : length a.val.1 ≠ 0) :
    subdivideExtend K tail head k length (fun e _ ↦ length e / (k e + 1)) c a =
      c a.val.1 / (k a.val.1 + 1) := by
  rw [subdivideExtend_apply, div_div_cancel_left₀ hℓ]
  push_cast
  ring

/-- Restriction undoes extension, when the pieces of every edge add up to its length. -/
theorem subdivideRestrict_subdivideExtend
    (hsum : ∀ e, ∑ i : Fin (k e + 1), piece e i = length e) (hℓ : ∀ e, length e ≠ 0)
    (c : G.edgeSet → K) :
    subdivideRestrict K tail head k (subdivideExtend K tail head k length piece c) = c := by
  ext e
  simp only [subdivideRestrict_apply, subdivideExtend_apply, coe_subdivideEdge, ← Finset.sum_mul]
  rw [← Rat.cast_sum, ← Finset.sum_div, hsum, div_self (hℓ e), Rat.cast_one, one_mul]

/-- An extended cochain carries the original current `c e / ℓ e` on every piece of `e`. -/
theorem subdivideExtend_apply_div (hpiece : ∀ e (i : Fin (k e + 1)), piece e i ≠ 0)
    (c : G.edgeSet → K) (a : (subdivide tail head k).edgeSet) :
    subdivideExtend K tail head k length piece c a /
        (subdivideLength tail head k piece a : K) =
      c a.val.1 / (length a.val.1 : K) := by
  have hp : (piece a.val.1 a.val.2 : K) ≠ 0 := Rat.cast_ne_zero.2
    (hpiece a.val.1 (subdivideEdgeIndex tail head k a))
  rw [subdivideExtend_apply, subdivideLength_apply, Rat.cast_div]
  field_simp

/-! ### Exactness -/

open Classical in
/-- The potential on the subdivided graph obtained by interpolating a potential `f` linearly in
the length along each chain: the node of the chain of `e` at distance `s` from its tail gets
`f (tail e) - (s / ℓ e) * (f (tail e) - f (head e))`. -/
noncomputable def subdividePotential (f : G.vertexSet → K) :
    (subdivide tail head k).vertexSet → K
  | ⟨.inl v, _⟩ => if hv : v ∈ G.vertexSet then f ⟨v, hv⟩ else 0
  | ⟨.inr (e, j), _⟩ =>
    f (tail e) - ((∑ i ∈ range j, piece e i) / length e : ℚ) * (f (tail e) - f (head e))

omit [CharZero K] in
@[simp]
theorem subdividePotential_subdivideVertex (f : G.vertexSet → K) (v : G.vertexSet) :
    subdividePotential K tail head k length piece f (subdivideVertex tail head k v) = f v := by
  simp [subdividePotential, subdivideVertex]

omit [CharZero K] in
@[simp]
theorem subdividePotential_subdivideInterior (f : G.vertexSet → K) (e : G.edgeSet)
    (i : Fin (k e)) :
    subdividePotential K tail head k length piece f (subdivideInterior tail head k e i) =
      f (tail e) -
        ((∑ j ∈ range (i + 1), piece e j) / length e : ℚ) * (f (tail e) - f (head e)) := by
  simp [subdividePotential, subdivideInterior]

omit [CharZero K] in
/-- The interpolated potential at the node `j` of the chain of `e`. -/
theorem subdividePotential_eq (hsum : ∀ e, ∑ i : Fin (k e + 1), piece e i = length e)
    (hℓ : ∀ e, length e ≠ 0) (f : G.vertexSet → K) (e : G.edgeSet) {j : ℕ}
    (x : (subdivide tail head k).vertexSet) (hx : (x : V ⊕ (G.edgeSet × ℕ)) =
      subdivideNode tail head k e j) :
    subdividePotential K tail head k length piece f x =
      f (tail e) - ((∑ i ∈ range j, piece e i) / length e : ℚ) * (f (tail e) - f (head e)) := by
  rcases (coe_eq_subdivideNode_iff tail head k x e j).1 hx with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩
  · simp
  · rw [← Fin.sum_univ_eq_sum_range (piece e), hsum, div_self (hℓ e)]
    simp
  · simp

/-- Extension sends the differential of `f` to the differential of its interpolation. -/
theorem subdivideExtend_edgeDifferential
    (hsum : ∀ e, ∑ i : Fin (k e + 1), piece e i = length e) (hℓ : ∀ e, length e ≠ 0)
    (f : G.vertexSet → K) :
    subdivideExtend K tail head k length piece (edgeDifferential tail head f) =
      edgeDifferential (subdivideOrientation tail head k).tail
        (subdivideOrientation tail head k).head
        (subdividePotential K tail head k length piece f) := by
  ext a
  rw [edgeDifferential_apply,
    subdividePotential_eq K tail head k length piece hsum hℓ f a.val.1 (j := a.val.2) _ rfl,
    subdividePotential_eq K tail head k length piece hsum hℓ f a.val.1 (j := a.val.2 + 1) _ rfl,
    subdivideExtend_apply, edgeDifferential_apply, Finset.sum_range_succ]
  push_cast
  ring

/-- Restriction sends the differential of a potential to the differential of its restriction to
the old vertices, by telescoping along the chains. -/
theorem subdivideRestrict_edgeDifferential [Ring R]
    (g : (subdivide tail head k).vertexSet → R) :
    subdivideRestrict R tail head k
        (edgeDifferential (subdivideOrientation tail head k).tail
          (subdivideOrientation tail head k).head g) =
      edgeDifferential tail head (g ∘ subdivideVertex tail head k) := by
  ext e
  let N : ℕ → R := fun j ↦
    if h : j ≤ k e + 1 then g ⟨subdivideNode tail head k e j, subdivideNode_mem tail head k e h⟩
    else 0
  have hN (i : ℕ) (hi : i ∈ range (k e + 1)) :
      (if h : i < k e + 1 then edgeDifferential (subdivideOrientation tail head k).tail
          (subdivideOrientation tail head k).head g (subdivideEdge tail head k e ⟨i, h⟩)
        else 0) = N i - N (i + 1) := by
    have hi := mem_range.1 hi
    simp only [edgeDifferential_apply, N, hi, Nat.le_of_lt hi, Nat.succ_le_of_lt hi, ↓reduceDIte]
    exact congrArg₂ (· - ·) (congrArg g (Subtype.ext (by simp)))
      (congrArg g (Subtype.ext (by simp)))
  rw [subdivideRestrict_apply_eq_sum_range, Finset.sum_congr rfl hN, Finset.sum_range_sub']
  simp only [N, edgeDifferential_apply, Function.comp_apply, Nat.zero_le, le_rfl, ↓reduceDIte]
  congr 1
  exact congrArg g (Subtype.ext (by simp))

/-- Extension sends exact cochains to exact cochains. -/
theorem subdivideExtend_mem_exactCochains
    (hsum : ∀ e, ∑ i : Fin (k e + 1), piece e i = length e) (hℓ : ∀ e, length e ≠ 0)
    {c : G.edgeSet → K} (hc : c ∈ exactCochains K tail head) :
    subdivideExtend K tail head k length piece c ∈
      exactCochains K (subdivideOrientation tail head k).tail
        (subdivideOrientation tail head k).head := by
  obtain ⟨f, rfl⟩ := (mem_exactCochains_iff K tail head c).1 hc
  rw [subdivideExtend_edgeDifferential K tail head k length piece hsum hℓ]
  exact edgeDifferential_mem_exactCochains _ _ _

/-- Restriction sends exact cochains to exact cochains. -/
theorem subdivideRestrict_mem_exactCochains [Ring R]
    {c : (subdivide tail head k).edgeSet → R}
    (hc : c ∈ exactCochains R (subdivideOrientation tail head k).tail
      (subdivideOrientation tail head k).head) :
    subdivideRestrict R tail head k c ∈ exactCochains R tail head := by
  obtain ⟨g, rfl⟩ := (mem_exactCochains_iff R _ _ c).1 hc
  rw [subdivideRestrict_edgeDifferential]
  exact edgeDifferential_mem_exactCochains _ _ _

/-- A cochain on the pieces whose sum along every chain vanishes is exact: it is the
differential of the potential vanishing at the old vertices and given by the partial sums along
each chain at the new vertices. -/
theorem mem_exactCochains_of_subdivideRestrict_eq_zero [Ring R]
    {c : (subdivide tail head k).edgeSet → R} (hc : subdivideRestrict R tail head k c = 0) :
    c ∈ exactCochains R (subdivideOrientation tail head k).tail
      (subdivideOrientation tail head k).head := by
  classical
  let D : G.edgeSet → ℕ → R := fun e i ↦
    if h : i < k e + 1 then c (subdivideEdge tail head k e ⟨i, h⟩) else 0
  let g : (subdivide tail head k).vertexSet → R := fun x ↦
    Sum.elim (fun _ ↦ 0) (fun p ↦ -∑ i ∈ range p.2, D p.1 i) x.val
  have hg (e : G.edgeSet) {j : ℕ} (x : (subdivide tail head k).vertexSet)
      (hx : (x : V ⊕ (G.edgeSet × ℕ)) = subdivideNode tail head k e j) :
      g x = -∑ i ∈ range j, D e i := by
    rcases (coe_eq_subdivideNode_iff tail head k x e j).1 hx with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩
    · simp [g]
    · rw [(subdivideRestrict_apply_eq_sum_range R tail head k c e).symm.trans (congrFun hc e)]
      simp [g]
    · simp [g]
  refine (mem_exactCochains_iff R _ _ c).2 ⟨g, funext fun a ↦ ?_⟩
  have ha := subdivide_edgeSet_snd_le tail head k a
  rw [edgeDifferential_apply, hg a.val.1 _ (coe_subdivideOrientation_tail tail head k a),
    hg a.val.1 _ (coe_subdivideOrientation_head tail head k a), Finset.sum_range_succ,
    neg_sub_neg, add_sub_cancel_left]
  simp only [D, Nat.lt_succ_of_le ha, ↓reduceDIte]
  exact congrArg c (subdivideEdge_subdivideEdgeIndex tail head k a)

/-- Extending the restriction of a cochain on the pieces changes it by an exact cochain. -/
theorem subdivideExtend_subdivideRestrict_sub_mem_exactCochains
    (hsum : ∀ e, ∑ i : Fin (k e + 1), piece e i = length e) (hℓ : ∀ e, length e ≠ 0)
    (c : (subdivide tail head k).edgeSet → K) :
    subdivideExtend K tail head k length piece (subdivideRestrict K tail head k c) - c ∈
      exactCochains K (subdivideOrientation tail head k).tail
        (subdivideOrientation tail head k).head := by
  refine mem_exactCochains_of_subdivideRestrict_eq_zero K tail head k ?_
  rw [map_sub, subdivideRestrict_subdivideExtend K tail head k length piece hsum hℓ, sub_self]

variable {k length piece} in
/-- Subdivision with a fixed metric identifies the cochains modulo exact cochains: restriction
induces a linear equivalence, with inverse induced by extension. -/
noncomputable def subdivideCohomologyEquiv
    (hsum : ∀ e, ∑ i : Fin (k e + 1), piece e i = length e) (hℓ : ∀ e, length e ≠ 0) :
    (((subdivide tail head k).edgeSet → K) ⧸
        exactCochains K (A := K) (subdivideOrientation tail head k).tail
          (subdivideOrientation tail head k).head) ≃ₗ[K]
      (G.edgeSet → K) ⧸ exactCochains K (A := K) tail head :=
  LinearEquiv.ofLinearMap
    (Submodule.mapQ _ _ (subdivideRestrict K tail head k) fun _ hc ↦
      subdivideRestrict_mem_exactCochains K tail head k hc)
    (Submodule.mapQ _ _ (subdivideExtend K tail head k length piece) fun _ hc ↦
      subdivideExtend_mem_exactCochains K tail head k length piece hsum hℓ hc)
    (by
      ext c
      simp [subdivideRestrict_subdivideExtend K tail head k length piece hsum hℓ])
    (by
      ext c
      simpa [Submodule.Quotient.eq] using
        subdivideExtend_subdivideRestrict_sub_mem_exactCochains K tail head k length piece hsum
          hℓ c)

variable {k length piece} in
@[simp]
theorem subdivideCohomologyEquiv_mk
    (hsum : ∀ e, ∑ i : Fin (k e + 1), piece e i = length e) (hℓ : ∀ e, length e ≠ 0)
    (c : (subdivide tail head k).edgeSet → K) :
    subdivideCohomologyEquiv K tail head hsum hℓ (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (subdivideRestrict K tail head k c) :=
  (rfl)

variable {k length piece} in
@[simp]
theorem subdivideCohomologyEquiv_symm_mk
    (hsum : ∀ e, ∑ i : Fin (k e + 1), piece e i = length e) (hℓ : ∀ e, length e ≠ 0)
    (c : G.edgeSet → K) :
    (subdivideCohomologyEquiv K tail head hsum hℓ).symm (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (subdivideExtend K tail head k length piece c) :=
  (rfl)

/-! ### Divergence and the edge pairing -/

variable [Fintype G.edgeSet]

omit [CharZero K] in
/-- The divergence of a cochain on the pieces at an old vertex `v` sees only the first pieces of
the edges leaving `v` and the last pieces of the edges entering `v`. -/
theorem edgeDivergence_subdivide_subdivideVertex [DecidableEq G.vertexSet]
    (c : (subdivide tail head k).edgeSet → K) (v : G.vertexSet) :
    edgeDivergence K (subdivideOrientation tail head k).tail
        (subdivideOrientation tail head k).head (subdivideLength tail head k piece) c
        (subdivideVertex tail head k v) =
      ∑ e, ((if tail e = v then c (subdivideEdge tail head k e 0) / (piece e 0 : K) else 0) -
        (if head e = v then
          c (subdivideEdge tail head k e (Fin.last _)) / (piece e (k e) : K) else 0)) := by
  classical
  rw [edgeDivergence_apply, sum_subdivide_edgeSet]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [subdivideOrientation_tail_eq_subdivideVertex_iff,
    subdivideOrientation_head_eq_subdivideVertex_iff, coe_subdivideEdge, subdivideLength_apply,
    Finset.sum_sub_distrib, ite_and]
  congr 1
  · rw [Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [Fin.val_eq_zero_iff, hi]) (by simp)]
    simp
  · rw [Finset.sum_eq_single (Fin.last _)
      (fun i _ hi ↦ by simp [← Fin.val_inj, Fin.val_last] at hi; simp [hi]) (by simp)]
    simp

omit [CharZero K] in
/-- The divergence of a cochain on the pieces at the new vertex `Sum.inr (e, i + 1)` is the
current on the next piece minus the current on the previous one. -/
theorem edgeDivergence_subdivide_subdivideInterior (c : (subdivide tail head k).edgeSet → K)
    (e : G.edgeSet) (i : Fin (k e)) :
    edgeDivergence K (subdivideOrientation tail head k).tail
        (subdivideOrientation tail head k).head (subdivideLength tail head k piece) c
        (subdivideInterior tail head k e i) =
      c (subdivideEdge tail head k e i.succ) / (piece e (i + 1) : K) -
        c (subdivideEdge tail head k e i.castSucc) / (piece e i : K) := by
  classical
  rw [edgeDivergence_apply, Finset.sum_sub_distrib]
  simp only [subdivideOrientation_tail_eq_subdivideInterior_iff,
    subdivideOrientation_head_eq_subdivideInterior_iff, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, subdivideLength_apply, coe_subdivideEdge, Fin.val_succ, Fin.val_castSucc]

/-- At an old vertex an extended cochain has the divergence of the original cochain. -/
theorem edgeDivergence_subdivideExtend_subdivideVertex
    (hpiece : ∀ e (i : Fin (k e + 1)), piece e i ≠ 0) (c : G.edgeSet → K) (v : G.vertexSet) :
    edgeDivergence K (subdivideOrientation tail head k).tail
        (subdivideOrientation tail head k).head (subdivideLength tail head k piece)
        (subdivideExtend K tail head k length piece c) (subdivideVertex tail head k v) =
      edgeDivergence K tail head length c v := by
  classical
  have h (e : G.edgeSet) (i : Fin (k e + 1)) :
      subdivideExtend K tail head k length piece c (subdivideEdge tail head k e i) /
          (piece e i : K) = c e / (length e : K) :=
    subdivideExtend_apply_div K tail head k length piece hpiece c _
  have h₀ (e : G.edgeSet) := h e 0
  have hl (e : G.edgeSet) := h e (Fin.last _)
  simp only [Fin.val_zero, Fin.val_last] at h₀ hl
  rw [edgeDivergence_subdivide_subdivideVertex, edgeDivergence_apply]
  simp only [h₀, hl]

/-- At every new vertex an extended cochain has zero divergence: its current is constant along
each chain. -/
theorem edgeDivergence_subdivideExtend_subdivideInterior
    (hpiece : ∀ e (i : Fin (k e + 1)), piece e i ≠ 0) (c : G.edgeSet → K) (e : G.edgeSet)
    (i : Fin (k e)) :
    edgeDivergence K (subdivideOrientation tail head k).tail
        (subdivideOrientation tail head k).head (subdivideLength tail head k piece)
        (subdivideExtend K tail head k length piece c) (subdivideInterior tail head k e i) = 0 := by
  have h (j : Fin (k e + 1)) :
      subdivideExtend K tail head k length piece c (subdivideEdge tail head k e j) /
          (piece e j : K) = c e / (length e : K) :=
    subdivideExtend_apply_div K tail head k length piece hpiece c _
  rw [edgeDivergence_subdivide_subdivideInterior, ← Fin.val_succ, h, ← Fin.val_castSucc, h,
    sub_self]

/-- An extended cochain is harmonic exactly when the original cochain is. -/
theorem subdivideExtend_mem_harmonicCochains_iff
    (hpiece : ∀ e (i : Fin (k e + 1)), piece e i ≠ 0) (c : G.edgeSet → K) :
    subdivideExtend K tail head k length piece c ∈
        harmonicCochains K (subdivideOrientation tail head k).tail
          (subdivideOrientation tail head k).head (subdivideLength tail head k piece) ↔
      c ∈ harmonicCochains K tail head length := by
  rw [mem_harmonicCochains_iff, mem_harmonicCochains_iff]
  constructor
  · intro h
    ext v
    rw [← edgeDivergence_subdivideExtend_subdivideVertex K tail head k length piece hpiece]
    exact congrFun h _
  · intro h
    ext x
    rcases subdivideVertex_or_subdivideInterior tail head k x with ⟨v, rfl⟩ | ⟨e, i, rfl⟩
    · rw [edgeDivergence_subdivideExtend_subdivideVertex K tail head k length piece hpiece, h,
        Pi.zero_apply, Pi.zero_apply]
    · exact edgeDivergence_subdivideExtend_subdivideInterior K tail head k length piece hpiece c e i

omit [CharZero K] in
/-- A harmonic cochain on the pieces has constant current along each chain. -/
theorem subdivideEdge_div_eq_of_mem_harmonicCochains {c : (subdivide tail head k).edgeSet → K}
    (hc : c ∈ harmonicCochains K (subdivideOrientation tail head k).tail
      (subdivideOrientation tail head k).head (subdivideLength tail head k piece))
    (e : G.edgeSet) (i : Fin (k e + 1)) :
    c (subdivideEdge tail head k e i) / (piece e i : K) =
      c (subdivideEdge tail head k e 0) / (piece e 0 : K) := by
  rw [mem_harmonicCochains_iff] at hc
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have h := congrFun hc (subdivideInterior tail head k e i)
    rw [edgeDivergence_subdivide_subdivideInterior, Pi.zero_apply, sub_eq_zero] at h
    rw [Fin.val_succ, h, ← ih, Fin.val_castSucc]

variable {K tail head k length piece} in
/-- A harmonic cochain on the pieces is the extension of its restriction. -/
theorem subdivideExtend_subdivideRestrict_of_mem_harmonicCochains
    (hsum : ∀ e, ∑ i : Fin (k e + 1), piece e i = length e)
    (hpiece : ∀ e (i : Fin (k e + 1)), piece e i ≠ 0) (hℓ : ∀ e, length e ≠ 0)
    {c : (subdivide tail head k).edgeSet → K}
    (hc : c ∈ harmonicCochains K (subdivideOrientation tail head k).tail
      (subdivideOrientation tail head k).head (subdivideLength tail head k piece)) :
    subdivideExtend K tail head k length piece (subdivideRestrict K tail head k c) = c := by
  have hp (e : G.edgeSet) (i : Fin (k e + 1)) : (piece e i : K) ≠ 0 :=
    Rat.cast_ne_zero.2 (hpiece e i)
  have hconst (e : G.edgeSet) (i : Fin (k e + 1)) :
      c (subdivideEdge tail head k e i) =
        (piece e i : K) * (c (subdivideEdge tail head k e 0) / (piece e 0 : K)) := by
    rw [← subdivideEdge_div_eq_of_mem_harmonicCochains K tail head k piece hc e i,
      mul_div_cancel₀ _ (hp e i)]
  refine funext_subdivideEdge tail head k fun e j ↦ ?_
  have hsumK : ∑ i : Fin (k e + 1), (piece e i : K) = length e := by
    rw [← hsum e, Rat.cast_sum]
  rw [subdivideExtend_apply, subdivideRestrict_apply, coe_subdivideEdge,
    Finset.sum_congr rfl fun i _ ↦ hconst e i, ← Finset.sum_mul, hsumK, Rat.cast_div, hconst e j]
  field_simp [Rat.cast_ne_zero.2 (hℓ e), hp e 0]

variable {K tail head k length piece} in
/-- Restriction sends harmonic cochains on the pieces to harmonic cochains. -/
theorem subdivideRestrict_mem_harmonicCochains
    (hsum : ∀ e, ∑ i : Fin (k e + 1), piece e i = length e)
    (hpiece : ∀ e (i : Fin (k e + 1)), piece e i ≠ 0) (hℓ : ∀ e, length e ≠ 0)
    {c : (subdivide tail head k).edgeSet → K}
    (hc : c ∈ harmonicCochains K (subdivideOrientation tail head k).tail
      (subdivideOrientation tail head k).head (subdivideLength tail head k piece)) :
    subdivideRestrict K tail head k c ∈ harmonicCochains K tail head length := by
  rw [← subdivideExtend_mem_harmonicCochains_iff K tail head k length piece hpiece,
    subdivideExtend_subdivideRestrict_of_mem_harmonicCochains hsum hpiece hℓ hc]
  exact hc

/-- Extension is adjoint to restriction for the length-weighted edge pairings. -/
theorem edgePairing_subdivideExtend (hpiece : ∀ e (i : Fin (k e + 1)), piece e i ≠ 0)
    (c : G.edgeSet → K) (d : (subdivide tail head k).edgeSet → K) :
    edgePairing (subdivideLength tail head k piece) (subdivideExtend K tail head k length piece c)
        d =
      edgePairing length c (subdivideRestrict K tail head k d) := by
  rw [edgePairing_apply, edgePairing_apply, sum_subdivide_edgeSet]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [subdivideRestrict_apply, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hp : (piece e i : K) ≠ 0 := Rat.cast_ne_zero.2 (hpiece e i)
  rcases eq_or_ne (length e) 0 with hℓ | hℓ
  · simp [hℓ]
  · have hℓ' : (length e : K) ≠ 0 := Rat.cast_ne_zero.2 hℓ
    simp only [subdivideExtend_apply, subdivideLength_apply, coe_subdivideEdge, Rat.cast_div]
    field_simp

/-- Extension preserves the length-weighted edge pairing, when the pieces of every edge add up
to its length. -/
theorem edgePairing_subdivideExtend_subdivideExtend
    (hsum : ∀ e, ∑ i : Fin (k e + 1), piece e i = length e) (c d : G.edgeSet → K) :
    edgePairing (subdivideLength tail head k piece) (subdivideExtend K tail head k length piece c)
        (subdivideExtend K tail head k length piece d) =
      edgePairing length c d := by
  rw [edgePairing_apply, edgePairing_apply, sum_subdivide_edgeSet]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hterm (i : Fin (k e + 1)) :
      subdivideExtend K tail head k length piece c (subdivideEdge tail head k e i) *
          subdivideExtend K tail head k length piece d (subdivideEdge tail head k e i) /
          (subdivideLength tail head k piece (subdivideEdge tail head k e i) : K) =
        (piece e i : K) * (c e * d e / (length e : K) ^ 2) := by
    simp only [subdivideExtend_apply, subdivideLength_apply, coe_subdivideEdge, Rat.cast_div]
    rcases eq_or_ne (piece e i : K) 0 with hp | hp
    · simp [hp]
    rcases eq_or_ne (length e : K) 0 with hℓ | hℓ
    · simp [hℓ]
    field_simp
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_mul, ← Rat.cast_sum, hsum]
  rcases eq_or_ne (length e : K) 0 with hℓ | hℓ
  · simp [hℓ]
  field_simp

/-! ### Harmonic cochains and cohomology -/

variable {k length piece} in
/-- Subdivision with a fixed metric identifies the harmonic cochains: extension and restriction
are inverse linear equivalences between the harmonic cochains of the two graphs. -/
noncomputable def subdivideHarmonicEquiv
    (hsum : ∀ e, ∑ i : Fin (k e + 1), piece e i = length e)
    (hpiece : ∀ e (i : Fin (k e + 1)), piece e i ≠ 0) (hℓ : ∀ e, length e ≠ 0) :
    harmonicCochains K tail head length ≃ₗ[K]
      harmonicCochains K (subdivideOrientation tail head k).tail
        (subdivideOrientation tail head k).head (subdivideLength tail head k piece) :=
  LinearEquiv.ofLinearMap
    ((subdivideExtend K tail head k length piece).restrict fun _ hc ↦
      (subdivideExtend_mem_harmonicCochains_iff K tail head k length piece
        hpiece _).2 hc)
    ((subdivideRestrict K tail head k).restrict fun _ hc ↦
      subdivideRestrict_mem_harmonicCochains hsum hpiece hℓ hc)
    (by
      ext ⟨c, hc⟩ : 2
      exact subdivideExtend_subdivideRestrict_of_mem_harmonicCochains hsum hpiece hℓ hc)
    (by
      ext ⟨c, hc⟩ : 2
      exact subdivideRestrict_subdivideExtend K tail head k length piece hsum hℓ c)

variable {k length piece} in
@[simp]
theorem coe_subdivideHarmonicEquiv_apply
    (hsum : ∀ e, ∑ i : Fin (k e + 1), piece e i = length e)
    (hpiece : ∀ e (i : Fin (k e + 1)), piece e i ≠ 0) (hℓ : ∀ e, length e ≠ 0)
    (c : harmonicCochains K tail head length) :
    (subdivideHarmonicEquiv K tail head hsum hpiece hℓ c : (subdivide tail head k).edgeSet → K) =
      subdivideExtend K tail head k length piece c :=
  (rfl)

variable {k length piece} in
@[simp]
theorem coe_subdivideHarmonicEquiv_symm_apply
    (hsum : ∀ e, ∑ i : Fin (k e + 1), piece e i = length e)
    (hpiece : ∀ e (i : Fin (k e + 1)), piece e i ≠ 0) (hℓ : ∀ e, length e ≠ 0)
    (c : harmonicCochains K (subdivideOrientation tail head k).tail
      (subdivideOrientation tail head k).head (subdivideLength tail head k piece)) :
    ((subdivideHarmonicEquiv K tail head hsum hpiece hℓ).symm c : G.edgeSet → K) =
      subdivideRestrict K tail head k c :=
  (rfl)

/-- Extension commutes with harmonic projection: the harmonic part of an extended cochain is the
extension of the harmonic part. -/
theorem harmonicProjectionOnto_subdivideExtend
    (hsum : ∀ e, ∑ i : Fin (k e + 1), piece e i = length e)
    (hpos : ∀ e (i : Fin (k e + 1)), 0 < piece e i) (c : G.edgeSet → K) :
    (harmonicProjectionOnto K (subdivideOrientation tail head k).tail
        (subdivideOrientation tail head k).head (subdivideLength tail head k piece)
        (subdivideLength_pos tail head k hpos) (subdivideExtend K tail head k length piece c) :
        (subdivide tail head k).edgeSet → K) =
      subdivideExtend K tail head k length piece
        (harmonicProjectionOnto K tail head length (length_pos_of_sum_piece hsum hpos) c) := by
  have hℓ (e : G.edgeSet) : length e ≠ 0 := (length_pos_of_sum_piece hsum hpos e).ne'
  set h := harmonicProjectionOnto K tail head length (length_pos_of_sum_piece hsum hpos) c
  have hh := (subdivideExtend_mem_harmonicCochains_iff K tail head k length piece
    (fun e i ↦ (hpos e i).ne') h).2 h.property
  refine congrArg Subtype.val ((harmonicProjectionOnto_eq_iff_sub_mem_exact K _ _ _
    (subdivideLength_pos tail head k hpos) _ ⟨_, hh⟩).2 ?_)
  rw [← map_sub]
  exact subdivideExtend_mem_exactCochains K tail head k length piece hsum hℓ
    (sub_harmonicProjectionOnto_mem_exact K tail head length _ c)

/-- Restriction commutes with harmonic projection. -/
theorem harmonicProjectionOnto_subdivideRestrict
    (hsum : ∀ e, ∑ i : Fin (k e + 1), piece e i = length e)
    (hpos : ∀ e (i : Fin (k e + 1)), 0 < piece e i) (c : (subdivide tail head k).edgeSet → K) :
    (harmonicProjectionOnto K tail head length (length_pos_of_sum_piece hsum hpos)
        (subdivideRestrict K tail head k c) : G.edgeSet → K) =
      subdivideRestrict K tail head k
        (harmonicProjectionOnto K (subdivideOrientation tail head k).tail
          (subdivideOrientation tail head k).head (subdivideLength tail head k piece)
          (subdivideLength_pos tail head k hpos) c) := by
  set h := harmonicProjectionOnto K (subdivideOrientation tail head k).tail
    (subdivideOrientation tail head k).head (subdivideLength tail head k piece)
    (subdivideLength_pos tail head k hpos) c
  refine congrArg Subtype.val ((harmonicProjectionOnto_eq_iff_sub_mem_exact K _ _ _
    (length_pos_of_sum_piece hsum hpos) _ ⟨_, subdivideRestrict_mem_harmonicCochains hsum
      (fun e i ↦ (hpos e i).ne') (fun e ↦ (length_pos_of_sum_piece hsum hpos e).ne')
      h.property⟩).2 ?_)
  rw [← map_sub]
  exact subdivideRestrict_mem_exactCochains K tail head k
    (sub_harmonicProjectionOnto_mem_exact K _ _ _ _ c)

end Cochains

end Graph
