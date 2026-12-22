/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Orientation.Isomorphism
public import TauCeti.Combinatorics.Graph.Orientation.Subdivision

/-!
# Successive subdivisions and their common refinement

Subdivide a multigraph `G`, with endpoint maps `tail` and `head`, by cutting every actual edge `e`
into the chain of pieces `(e, 0), …, (e, k e)` (`Graph.subdivide`), and then subdivide the result
along its chains, cutting the piece `(e, i)` into the `m e i + 1` pieces `((e, i), 0), …,
((e, i), m e i)`. The same graph is obtained in one step by cutting every edge `e` into the
concatenation of these chains, a chain of `Graph.subdivideRefineCount k m e + 1` pieces: the
piece `((e, i), j)` becomes the piece number `Graph.subdivideRefineOffset m e i + j` of `e`, where
`Graph.subdivideRefineOffset m e i = ∑_{i' < i} (m e i' + 1)` counts the refined pieces before the
`i`-th piece of `e`.

`Graph.subdivideRefineIso` is this identification as an isomorphism of multigraphs from the twice
subdivided graph to the subdivision by the common refinement. It carries the orientation of the
pieces along their chains to the orientation along the refined chains, it sends the old vertices
to the old vertices, and the vertex between the pieces `(e, i - 1)` and `(e, i)` to the refined
node `Graph.subdivideRefineOffset m e i`.

Keep the metric fixed. If the pieces of `e` have lengths `piece e i`, and the piece `(e, i)` is cut
into pieces of lengths `subpiece e i j`, the common refinement cuts `e` into the pieces of lengths
`Graph.subdivideRefinePiece k m subpiece e n`, the lengths `subpiece e i j` listed in order. The
isomorphism preserves the lengths, and the refined lengths add up to the length of `e` when the
lengths at each stage add up. Successive proportional extension of a cochain is extension along
the common refinement, and successive restriction, adding the jumps along the chains, is
restriction along the common refinement. So a jump `c e` is spread over the refined pieces as
`(subpiece e i j / ℓ e) * c e` in both constructions; the intermediate lengths cancel, provided they
are nonzero. This lets the cochains, harmonic representatives and cohomology classes attached to
two successive subdivisions with a fixed metric be compared with those of a single subdivision.

## Main definitions

* `Graph.subdivideRefineOffset`: the number of refined pieces before a piece of the first
  subdivision.
* `Graph.subdivideRefineCount`: the number of new vertices on an edge in the common refinement.
* `Graph.subdivideRefinePiece`: the lengths of the pieces of the common refinement.
* `Graph.subdivideRefineIso`: the isomorphism from the twice subdivided graph to the subdivision
  by the common refinement.

## Main results

* `Graph.orientationEquiv_subdivideRefineIso`: the isomorphism carries the orientation of the
  twice subdivided graph to the orientation of the common refinement.
* `Graph.subdivideLength_subdivideRefineIso_edgeEquiv`: it preserves the lengths of the pieces.
* `Graph.sum_subdivideRefinePiece`: the refined lengths of an edge add up to its length.
* `Graph.subdivideExtend_subdivideExtend`: successive extension is extension along the common
  refinement.
* `Graph.subdivideRestrict_subdivideRestrict`: successive restriction is restriction along the
  common refinement.

## References

* A. Besser and S. L. Zerbes, *Vologodsky integration on curves with semi-stable reduction*,
  arXiv:1711.06950, Corollary 1.2 and the subdivision argument preceding it.
* A. Besser, *p-adic heights and Vologodsky integration*, arXiv:1711.06957, Proposition 4.12(3).
-/

public section

open Finset

namespace Graph

variable {V E : Type*} {G : Graph V E}

/-! ### Positions of the refined pieces -/

section Offset

variable (m : G.edgeSet → ℕ → ℕ)

/-- The number of refined pieces of `e` before its `i`-th piece, when the piece `(e, i')` is cut
into `m e i' + 1` pieces: `∑_{i' < i} (m e i' + 1)`. The `j`-th refined piece of `(e, i)` is the
refined piece number `subdivideRefineOffset m e i + j` of `e`. -/
def subdivideRefineOffset (e : G.edgeSet) (i : ℕ) : ℕ :=
  ∑ i' ∈ range i, (m e i' + 1)

@[simp]
theorem subdivideRefineOffset_zero (e : G.edgeSet) : subdivideRefineOffset m e 0 = 0 := by
  simp [subdivideRefineOffset]

theorem subdivideRefineOffset_succ (e : G.edgeSet) (i : ℕ) :
    subdivideRefineOffset m e (i + 1) = subdivideRefineOffset m e i + m e i + 1 := by
  simp [subdivideRefineOffset, sum_range_succ, add_assoc]

theorem subdivideRefineOffset_strictMono (e : G.edgeSet) :
    StrictMono (subdivideRefineOffset m e) :=
  strictMono_nat_of_lt_succ fun i ↦ by rw [subdivideRefineOffset_succ]; omega

/-- A refined piece of the `i`-th piece comes before the `i'`-th piece, for `i < i'`. -/
theorem subdivideRefineOffset_add_lt {e : G.edgeSet} {i i' j : ℕ} (hii' : i < i')
    (hj : j ≤ m e i) : subdivideRefineOffset m e i + j < subdivideRefineOffset m e i' := by
  have := (subdivideRefineOffset_strictMono m e).monotone (Nat.succ_le_of_lt hii')
  rw [subdivideRefineOffset_succ] at this
  omega

/-- The refined pieces of distinct pieces, or distinct refined pieces of one piece, are at
distinct positions. -/
theorem subdivideRefineOffset_add_inj {e : G.edgeSet} {i i' j j' : ℕ} (hj : j ≤ m e i)
    (hj' : j' ≤ m e i') :
    subdivideRefineOffset m e i + j = subdivideRefineOffset m e i' + j' ↔ i = i' ∧ j = j' := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  rcases lt_trichotomy i i' with hlt | rfl | hgt
  · have := subdivideRefineOffset_add_lt m hlt hj
    omega
  · exact ⟨rfl, by omega⟩
  · have := subdivideRefineOffset_add_lt m hgt hj'
    omega

/-- Every position before the `N`-th piece is the position of a refined piece of an earlier
piece. -/
theorem exists_subdivideRefineOffset_add_eq {e : G.edgeSet} {N n : ℕ}
    (hn : n < subdivideRefineOffset m e N) :
    ∃ i < N, ∃ j ≤ m e i, subdivideRefineOffset m e i + j = n := by
  induction N with
  | zero => simp at hn
  | succ N ih =>
    by_cases h : n < subdivideRefineOffset m e N
    · obtain ⟨i, hi, j, hj, rfl⟩ := ih h
      exact ⟨i, by omega, j, hj, rfl⟩
    · rw [subdivideRefineOffset_succ] at hn
      exact ⟨N, by omega, n - subdivideRefineOffset m e N, by omega, by omega⟩

/-- A sum over the positions before the `N`-th piece is a sum over the refined pieces of the
first `N` pieces. -/
theorem sum_range_subdivideRefineOffset {M : Type*} [AddCommMonoid M] (e : G.edgeSet)
    (f : ℕ → M) (N : ℕ) :
    ∑ n ∈ range (subdivideRefineOffset m e N), f n =
      ∑ i ∈ range N, ∑ j ∈ range (m e i + 1), f (subdivideRefineOffset m e i + j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ← ih, subdivideRefineOffset_succ, add_assoc,
      sum_range_add f (subdivideRefineOffset m e N) (m e N + 1)]

end Offset

/-! ### The common refinement -/

section Construction

variable (tail head : G.edgeSet → G.vertexSet) (k : G.edgeSet → ℕ) (m : G.edgeSet → ℕ → ℕ)

/-- The number of new vertices on the edge `e` in the common refinement: the `k e` vertices of
the first subdivision and the `m e i` vertices on each of its pieces `(e, i)`. -/
def subdivideRefineCount (e : G.edgeSet) : ℕ :=
  k e + ∑ i ∈ range (k e + 1), m e i

/-- The refined pieces of all pieces of `e` fill the chain of `e` in the common refinement. -/
theorem subdivideRefineOffset_self_add_one (e : G.edgeSet) :
    subdivideRefineOffset m e (k e + 1) = subdivideRefineCount k m e + 1 := by
  simp only [subdivideRefineOffset, subdivideRefineCount, sum_add_distrib, sum_const, card_range,
    smul_eq_mul, mul_one]
  omega

/-- The refined pieces of the pieces of `e` are pieces of `e` in the common refinement. -/
theorem subdivideRefineOffset_add_le {e : G.edgeSet} {i j : ℕ} (hi : i ≤ k e) (hj : j ≤ m e i) :
    subdivideRefineOffset m e i + j ≤ subdivideRefineCount k m e := by
  have := subdivideRefineOffset_add_lt m (Nat.lt_succ_of_le hi) hj
  rw [subdivideRefineOffset_self_add_one] at this
  omega

/-- The vertices of the twice subdivided graph as vertices of the common refinement: old vertices
stay, the vertex `Sum.inr (e, i)` of the first subdivision is the refined node
`subdivideRefineOffset m e i` of `e`, and the vertex `Sum.inr (a, j)` on the piece `a = (e, i)`
is the refined node `subdivideRefineOffset m e i + j`. -/
def subdivideRefineVertex :
    (V ⊕ (G.edgeSet × ℕ)) ⊕ ((subdivide tail head k).edgeSet × ℕ) → V ⊕ (G.edgeSet × ℕ)
  | .inl (.inl v) => .inl v
  | .inl (.inr (e, i)) => .inr (e, subdivideRefineOffset m e i)
  | .inr (a, j) => .inr (a.val.1, subdivideRefineOffset m a.val.1 a.val.2 + j)

@[simp]
theorem subdivideRefineVertex_inl_inl (v : V) :
    subdivideRefineVertex tail head k m (.inl (.inl v)) = .inl v :=
  (rfl)

@[simp]
theorem subdivideRefineVertex_inl_inr (e : G.edgeSet) (i : ℕ) :
    subdivideRefineVertex tail head k m (.inl (.inr (e, i))) =
      .inr (e, subdivideRefineOffset m e i) :=
  (rfl)

@[simp]
theorem subdivideRefineVertex_inr (a : (subdivide tail head k).edgeSet) (j : ℕ) :
    subdivideRefineVertex tail head k m (.inr (a, j)) =
      .inr (a.val.1, subdivideRefineOffset m a.val.1 a.val.2 + j) :=
  (rfl)

/-- The node `i` of the chain of `e` in the first subdivision is the node
`subdivideRefineOffset m e i` of the chain of `e` in the common refinement. -/
theorem subdivideRefineVertex_inl_subdivideNode (e : G.edgeSet) (i : ℕ) :
    subdivideRefineVertex tail head k m (.inl (subdivideNode tail head k e i)) =
      subdivideNode tail head (subdivideRefineCount k m) e (subdivideRefineOffset m e i) := by
  have hinj := (subdivideRefineOffset_strictMono m e).injective
  by_cases h₀ : i = 0
  · subst h₀
    simp
  by_cases h₁ : i = k e + 1
  · subst h₁
    rw [subdivideNode_self_add_one, subdivideRefineOffset_self_add_one, subdivideNode_self_add_one,
      subdivideRefineVertex_inl_inl]
  rw [subdivideNode_of_ne _ _ _ _ h₀ h₁, subdivideRefineVertex_inl_inr, subdivideNode_of_ne]
  · exact fun h ↦ h₀ (hinj (h.trans (subdivideRefineOffset_zero m e).symm))
  · exact fun h ↦ h₁ (hinj (h.trans (subdivideRefineOffset_self_add_one k m e).symm))

/-- The node `j` of the chain of the piece `a = (e, i)` in the twice subdivided graph is the node
`subdivideRefineOffset m e i + j` of the chain of `e` in the common refinement. -/
theorem subdivideRefineVertex_subdivideNode (a : (subdivide tail head k).edgeSet) {j : ℕ}
    (hj : j ≤ m a.val.1 a.val.2 + 1) :
    subdivideRefineVertex tail head k m
        (subdivideNode (subdivideOrientation tail head k).tail
          (subdivideOrientation tail head k).head (fun a ↦ m a.val.1 a.val.2) a j) =
      subdivideNode tail head (subdivideRefineCount k m) a.val.1
        (subdivideRefineOffset m a.val.1 a.val.2 + j) := by
  have ha := subdivide_edgeSet_snd_le tail head k a
  by_cases hj₀ : j = 0
  · subst hj₀
    rw [subdivideNode_zero, coe_subdivideOrientation_tail, add_zero,
      subdivideRefineVertex_inl_subdivideNode]
  by_cases hj₁ : j = m a.val.1 a.val.2 + 1
  · subst hj₁
    rw [subdivideNode_self_add_one, coe_subdivideOrientation_head,
      subdivideRefineVertex_inl_subdivideNode, subdivideRefineOffset_succ, add_assoc]
  · have := subdivideRefineOffset_add_le k m ha (j := j) (by omega)
    rw [subdivideNode_of_ne _ _ _ _ hj₀ hj₁, subdivideRefineVertex_inr,
      subdivideNode_of_ne _ _ _ _ (by omega) (by omega)]

variable {tail head k m} in
/-- The vertices of the twice subdivided graph go to vertices of the common refinement. -/
private theorem subdivideRefineVertex_mapsTo :
    Set.MapsTo (subdivideRefineVertex tail head k m)
      (subdivide (subdivideOrientation tail head k).tail
        (subdivideOrientation tail head k).head (fun a ↦ m a.val.1 a.val.2)).vertexSet
      (subdivide tail head (subdivideRefineCount k m)).vertexSet := by
  intro x hx
  rw [mem_subdivide_vertexSet] at hx
  rw [mem_subdivide_vertexSet]
  rcases hx with ⟨y, hy, rfl⟩ | ⟨⟨a, j⟩, ⟨hj₁, hj₂⟩, rfl⟩
  · rw [mem_subdivide_vertexSet] at hy
    rcases hy with ⟨v, hv, rfl⟩ | ⟨⟨e, i⟩, ⟨hi₁, hi₂⟩, rfl⟩
    · exact .inl ⟨v, hv, rfl⟩
    · have h₀ := (subdivideRefineOffset_strictMono m e) (show 0 < i by omega)
      have h₁ := subdivideRefineOffset_add_le k m hi₂ (j := 0) (Nat.zero_le _)
      simp only [subdivideRefineOffset_zero, add_zero] at h₀ h₁
      exact .inr ⟨(e, subdivideRefineOffset m e i), ⟨h₀, h₁⟩, rfl⟩
  · have := subdivideRefineOffset_add_le k m (subdivide_edgeSet_snd_le tail head k a) hj₂
    exact .inr ⟨_, ⟨by dsimp only; omega, this⟩, rfl⟩

variable {tail head k m} in
/-- Distinct vertices of the twice subdivided graph are distinct in the common refinement. -/
private theorem subdivideRefineVertex_injOn :
    Set.InjOn (subdivideRefineVertex tail head k m)
      (subdivide (subdivideOrientation tail head k).tail
        (subdivideOrientation tail head k).head (fun a ↦ m a.val.1 a.val.2)).vertexSet := by
  intro x hx x' hx' h
  rw [mem_subdivide_vertexSet] at hx hx'
  rcases hx with ⟨y, hy, rfl⟩ | ⟨⟨a, j⟩, ⟨hj₁, hj₂⟩, rfl⟩ <;>
    rcases hx' with ⟨y', hy', rfl⟩ | ⟨⟨a', j'⟩, ⟨hj₁', hj₂'⟩, rfl⟩
  · rw [mem_subdivide_vertexSet] at hy hy'
    rcases hy with ⟨v, -, rfl⟩ | ⟨⟨e, i⟩, -, rfl⟩ <;>
      rcases hy' with ⟨v', -, rfl⟩ | ⟨⟨e', i'⟩, -, rfl⟩
    · simpa using h
    · simp at h
    · simp at h
    · simp only [subdivideRefineVertex_inl_inr, Sum.inr.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rw [(subdivideRefineOffset_strictMono m e).injective h]
  · rw [mem_subdivide_vertexSet] at hy
    rcases hy with ⟨v, -, rfl⟩ | ⟨⟨e, i⟩, -, rfl⟩
    · simp at h
    · simp only [subdivideRefineVertex_inl_inr, subdivideRefineVertex_inr, Sum.inr.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have := ((subdivideRefineOffset_add_inj m (j := 0) (Nat.zero_le _) hj₂').1
        (by simpa using h)).2
      omega
  · rw [mem_subdivide_vertexSet] at hy'
    rcases hy' with ⟨v', -, rfl⟩ | ⟨⟨e', i'⟩, -, rfl⟩
    · simp at h
    · simp only [subdivideRefineVertex_inl_inr, subdivideRefineVertex_inr, Sum.inr.injEq,
        Prod.mk.injEq] at h
      obtain ⟨he, h⟩ := h
      subst he
      have := ((subdivideRefineOffset_add_inj m (j' := 0) hj₂ (Nat.zero_le _)).1
        (by simpa using h)).2
      omega
  · simp only [subdivideRefineVertex_inr, Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨he, h⟩ := h
    obtain ⟨⟨e, i⟩, hi⟩ := a
    obtain ⟨⟨e', i'⟩, hi'⟩ := a'
    dsimp only at he h hj₂ hj₂'
    subst he
    obtain ⟨rfl, rfl⟩ := (subdivideRefineOffset_add_inj m hj₂ hj₂').1 h
    rfl

/-- A position at most `subdivideRefineCount k m e` lies in the refined chain of a piece of `e`. -/
theorem exists_subdivideRefineOffset_add_eq_of_le {e : G.edgeSet} {n : ℕ}
    (hn : n ≤ subdivideRefineCount k m e) :
    ∃ i ≤ k e, ∃ j ≤ m e i, subdivideRefineOffset m e i + j = n := by
  obtain ⟨i, hi, h⟩ := exists_subdivideRefineOffset_add_eq m (e := e) (N := k e + 1) (n := n)
    (by rw [subdivideRefineOffset_self_add_one]; omega)
  exact ⟨i, Nat.le_of_lt_succ hi, h⟩

variable {tail head k m} in
/-- Every vertex of the common refinement comes from a vertex of the twice subdivided graph. -/
private theorem subdivideRefineVertex_surjOn :
    Set.SurjOn (subdivideRefineVertex tail head k m)
      (subdivide (subdivideOrientation tail head k).tail
        (subdivideOrientation tail head k).head (fun a ↦ m a.val.1 a.val.2)).vertexSet
      (subdivide tail head (subdivideRefineCount k m)).vertexSet := by
  intro y hy
  rw [mem_subdivide_vertexSet] at hy
  rcases hy with ⟨v, hv, rfl⟩ | ⟨⟨e, n⟩, ⟨hn₁, hn₂⟩, rfl⟩
  · refine ⟨.inl (.inl v), ?_, rfl⟩
    rw [mem_subdivide_vertexSet]
    exact .inl ⟨_, (mem_subdivide_vertexSet _ _ _ _).2 (.inl ⟨v, hv, rfl⟩), rfl⟩
  · dsimp only at hn₁ hn₂
    obtain ⟨i, hi, j, hj, rfl⟩ := exists_subdivideRefineOffset_add_eq_of_le k m hn₂
    rcases Nat.eq_zero_or_pos j with rfl | hj₀
    · have hi₀ : i ≠ 0 := by rintro rfl; simp at hn₁
      refine ⟨.inl (.inr (e, i)), ?_, by simp⟩
      rw [mem_subdivide_vertexSet]
      exact .inl ⟨_, (mem_subdivide_vertexSet _ _ _ _).2 (.inr ⟨(e, i), ⟨by omega, hi⟩, rfl⟩),
        rfl⟩
    · refine ⟨.inr (⟨(e, i), (mem_subdivide_edgeSet _ _ _ _).2 hi⟩, j), ?_, rfl⟩
      rw [mem_subdivide_vertexSet]
      exact .inr ⟨_, ⟨by omega, hj⟩, rfl⟩

/-- The pieces of the twice subdivided graph as pieces of the common refinement: the piece `j` of
the chain of the piece `(e, i)` is the piece `subdivideRefineOffset m e i + j` of the chain of
`e`. -/
def subdivideRefineEdge
    (a : (subdivide (subdivideOrientation tail head k).tail
      (subdivideOrientation tail head k).head (fun a ↦ m a.val.1 a.val.2)).edgeSet) :
    (subdivide tail head (subdivideRefineCount k m)).edgeSet :=
  ⟨(a.val.1.val.1, subdivideRefineOffset m a.val.1.val.1 a.val.1.val.2 + a.val.2),
    (mem_subdivide_edgeSet _ _ _ _).2 <| subdivideRefineOffset_add_le k m
      (subdivide_edgeSet_snd_le tail head k a.val.1) (subdivide_edgeSet_snd_le _ _ _ a)⟩

@[simp]
theorem coe_subdivideRefineEdge
    (a : (subdivide (subdivideOrientation tail head k).tail
      (subdivideOrientation tail head k).head (fun a ↦ m a.val.1 a.val.2)).edgeSet) :
    (subdivideRefineEdge tail head k m a : G.edgeSet × ℕ) =
      (a.val.1.val.1, subdivideRefineOffset m a.val.1.val.1 a.val.1.val.2 + a.val.2) :=
  (rfl)

private theorem subdivideRefineEdge_bijective :
    Function.Bijective (subdivideRefineEdge tail head k m) := by
  refine ⟨fun a a' h ↦ ?_, fun b ↦ ?_⟩
  · obtain ⟨⟨⟨⟨e, i⟩, hi⟩, j⟩, hj⟩ := a
    obtain ⟨⟨⟨⟨e', i'⟩, hi'⟩, j'⟩, hj'⟩ := a'
    rw [mem_subdivide_edgeSet] at hj hj'
    have h := congrArg Subtype.val h
    simp only [coe_subdivideRefineEdge, Prod.mk.injEq] at h hj hj'
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := (subdivideRefineOffset_add_inj m hj hj').1 h
    rfl
  · obtain ⟨⟨e, n⟩, hn⟩ := b
    replace hn : n ≤ subdivideRefineCount k m e := (mem_subdivide_edgeSet _ _ _ _).1 hn
    obtain ⟨i, hi, j, hj, rfl⟩ := exists_subdivideRefineOffset_add_eq_of_le k m hn
    exact ⟨⟨(⟨(e, i), (mem_subdivide_edgeSet _ _ _ _).2 hi⟩, j),
      (mem_subdivide_edgeSet _ _ _ _).2 hj⟩, rfl⟩

/-- The vertices of the twice subdivided graph are the vertices of the common refinement. -/
noncomputable def subdivideRefineVertexEquiv :
    (subdivide (subdivideOrientation tail head k).tail
      (subdivideOrientation tail head k).head (fun a ↦ m a.val.1 a.val.2)).vertexSet ≃
      (subdivide tail head (subdivideRefineCount k m)).vertexSet :=
  Set.BijOn.equiv (subdivideRefineVertex tail head k m)
    ⟨subdivideRefineVertex_mapsTo, subdivideRefineVertex_injOn, subdivideRefineVertex_surjOn⟩

@[simp]
theorem coe_subdivideRefineVertexEquiv
    (x : (subdivide (subdivideOrientation tail head k).tail
      (subdivideOrientation tail head k).head (fun a ↦ m a.val.1 a.val.2)).vertexSet) :
    (subdivideRefineVertexEquiv tail head k m x : V ⊕ (G.edgeSet × ℕ)) =
      subdivideRefineVertex tail head k m x :=
  (rfl)

/-- **Successive subdivisions and their common refinement.** Subdividing the edges of `G` into
chains of `k e + 1` pieces, and then the piece `(e, i)` into a chain of `m e i + 1` pieces, gives
the graph obtained by subdividing `e` into the concatenation of these chains in one step. -/
noncomputable def subdivideRefineIso :
    Iso (subdivide (subdivideOrientation tail head k).tail
      (subdivideOrientation tail head k).head (fun a ↦ m a.val.1 a.val.2))
      (subdivide tail head (subdivideRefineCount k m)) where
  vertexEquiv := subdivideRefineVertexEquiv tail head k m
  edgeEquiv := Equiv.ofBijective _ (subdivideRefineEdge_bijective tail head k m)
  map_isLink_iff a x y := by
    have hnode (x : (subdivide (subdivideOrientation tail head k).tail
        (subdivideOrientation tail head k).head (fun a ↦ m a.val.1 a.val.2)).vertexSet) {j : ℕ}
        (hj : j ≤ m a.val.1.val.1 a.val.1.val.2 + 1) :
        subdivideRefineVertex tail head k m x = subdivideNode tail head (subdivideRefineCount k m)
          a.val.1.val.1 (subdivideRefineOffset m a.val.1.val.1 a.val.1.val.2 + j) ↔
        (x : (V ⊕ (G.edgeSet × ℕ)) ⊕ ((subdivide tail head k).edgeSet × ℕ)) =
          subdivideNode (subdivideOrientation tail head k).tail
            (subdivideOrientation tail head k).head (fun a ↦ m a.val.1 a.val.2) a.val.1 j := by
      rw [← subdivideRefineVertex_subdivideNode tail head k m _ hj]
      exact subdivideRefineVertex_injOn.eq_iff x.property
        ((mem_subdivide_vertexSet _ _ _ _).2 (subdivideNode_mem _ _ _ _ hj))
    have ha := subdivide_edgeSet_snd_le _ _ _ a
    simp only [Equiv.ofBijective_apply, coe_subdivideRefineVertexEquiv, subdivide_isLink,
      coe_subdivideRefineEdge, add_assoc, hnode x (Nat.le_succ_of_le ha),
      hnode y (Nat.le_succ_of_le ha), hnode x (Nat.succ_le_succ ha), hnode y (Nat.succ_le_succ ha),
      subdivideRefineOffset_add_le k m (subdivide_edgeSet_snd_le tail head k a.val.1) ha, ha,
      true_and]

@[simp]
theorem subdivideRefineIso_vertexEquiv :
    (subdivideRefineIso tail head k m).vertexEquiv = subdivideRefineVertexEquiv tail head k m :=
  (rfl)

@[simp]
theorem subdivideRefineIso_edgeEquiv
    (a : (subdivide (subdivideOrientation tail head k).tail
      (subdivideOrientation tail head k).head (fun a ↦ m a.val.1 a.val.2)).edgeSet) :
    (subdivideRefineIso tail head k m).edgeEquiv a = subdivideRefineEdge tail head k m a :=
  (rfl)

/-- The isomorphism fixes the old vertices. -/
@[simp]
theorem subdivideRefineVertexEquiv_subdivideVertex (v : G.vertexSet) :
    subdivideRefineVertexEquiv tail head k m
        (subdivideVertex (subdivideOrientation tail head k).tail
          (subdivideOrientation tail head k).head (fun a ↦ m a.val.1 a.val.2)
          (subdivideVertex tail head k v)) =
      subdivideVertex tail head (subdivideRefineCount k m) v :=
  Subtype.ext (by simp)

/-- The isomorphism sends the new vertex `subdivideInterior e i` of the first subdivision, between
the pieces `(e, i)` and `(e, i + 1)`, to the refined node `subdivideRefineOffset m e (i + 1)`. -/
@[simp]
theorem subdivideRefineVertexEquiv_subdivideVertex_subdivideInterior (e : G.edgeSet)
    (i : Fin (k e)) :
    subdivideRefineVertexEquiv tail head k m
        (subdivideVertex (subdivideOrientation tail head k).tail
          (subdivideOrientation tail head k).head (fun a ↦ m a.val.1 a.val.2)
          (subdivideInterior tail head k e i)) =
      subdivideInterior tail head (subdivideRefineCount k m) e
        ⟨subdivideRefineOffset m e i + m e i, by
          have := subdivideRefineOffset_add_le k m (e := e) (i := i + 1) (j := 0) i.isLt
            (Nat.zero_le _)
          rw [subdivideRefineOffset_succ] at this
          omega⟩ :=
  Subtype.ext (by simp [subdivideRefineOffset_succ])

/-- The isomorphism sends the new vertex `subdivideInterior a j` on the piece `a = (e, i)` to the
refined node `subdivideRefineOffset m e i + j + 1`. -/
@[simp]
theorem subdivideRefineVertexEquiv_subdivideInterior (a : (subdivide tail head k).edgeSet)
    (j : Fin (m a.val.1 a.val.2)) :
    subdivideRefineVertexEquiv tail head k m
        (subdivideInterior (subdivideOrientation tail head k).tail
          (subdivideOrientation tail head k).head (fun a ↦ m a.val.1 a.val.2) a j) =
      subdivideInterior tail head (subdivideRefineCount k m) a.val.1
        ⟨subdivideRefineOffset m a.val.1 a.val.2 + j, by
          have := subdivideRefineOffset_add_le k m (subdivide_edgeSet_snd_le tail head k a) j.isLt
          omega⟩ :=
  Subtype.ext (by simp [add_assoc])

/-- The inverse isomorphism fixes the old vertices. -/
@[simp]
theorem subdivideRefineVertexEquiv_symm_subdivideVertex (v : G.vertexSet) :
    (subdivideRefineVertexEquiv tail head k m).symm
        (subdivideVertex tail head (subdivideRefineCount k m) v) =
      subdivideVertex (subdivideOrientation tail head k).tail
        (subdivideOrientation tail head k).head (fun a ↦ m a.val.1 a.val.2)
        (subdivideVertex tail head k v) := by
  rw [Equiv.symm_apply_eq, subdivideRefineVertexEquiv_subdivideVertex]

/-- The inverse isomorphism sends the refined node `subdivideRefineOffset m e (i + 1)` to the new
vertex `subdivideInterior e i` of the first subdivision. -/
@[simp]
theorem subdivideRefineVertexEquiv_symm_subdivideInterior_eq_subdivideVertex (e : G.edgeSet)
    (i : Fin (k e)) (h : subdivideRefineOffset m e i + m e i < subdivideRefineCount k m e) :
    (subdivideRefineVertexEquiv tail head k m).symm
        (subdivideInterior tail head (subdivideRefineCount k m) e
          ⟨subdivideRefineOffset m e i + m e i, h⟩) =
      subdivideVertex (subdivideOrientation tail head k).tail
        (subdivideOrientation tail head k).head (fun a ↦ m a.val.1 a.val.2)
        (subdivideInterior tail head k e i) := by
  rw [Equiv.symm_apply_eq, subdivideRefineVertexEquiv_subdivideVertex_subdivideInterior]

/-- The inverse isomorphism sends the refined node `subdivideRefineOffset m e i + j + 1` to the new
vertex `subdivideInterior a j` on the piece `a = (e, i)`. -/
@[simp]
theorem subdivideRefineVertexEquiv_symm_subdivideInterior (a : (subdivide tail head k).edgeSet)
    (j : Fin (m a.val.1 a.val.2))
    (h : subdivideRefineOffset m a.val.1 a.val.2 + j < subdivideRefineCount k m a.val.1) :
    (subdivideRefineVertexEquiv tail head k m).symm
        (subdivideInterior tail head (subdivideRefineCount k m) a.val.1
          ⟨subdivideRefineOffset m a.val.1 a.val.2 + j, h⟩) =
      subdivideInterior (subdivideOrientation tail head k).tail
        (subdivideOrientation tail head k).head (fun a ↦ m a.val.1 a.val.2) a j := by
  rw [Equiv.symm_apply_eq, subdivideRefineVertexEquiv_subdivideInterior]

/-- The isomorphism sends the piece `j` of the chain of the piece `a = (e, i)` to the refined piece
`subdivideRefineOffset m e i + j` of `e`. -/
@[simp]
theorem subdivideRefineEdge_subdivideEdge (a : (subdivide tail head k).edgeSet)
    (j : Fin (m a.val.1 a.val.2 + 1)) :
    subdivideRefineEdge tail head k m
        (subdivideEdge (subdivideOrientation tail head k).tail
          (subdivideOrientation tail head k).head (fun a ↦ m a.val.1 a.val.2) a j) =
      subdivideEdge tail head (subdivideRefineCount k m) a.val.1
        ⟨subdivideRefineOffset m a.val.1 a.val.2 + j, Nat.lt_succ_of_le
          (subdivideRefineOffset_add_le k m (subdivide_edgeSet_snd_le tail head k a)
            (Nat.le_of_lt_succ j.isLt))⟩ :=
  Subtype.ext (by simp)

/-- The inverse isomorphism sends the refined piece `subdivideRefineOffset m e i + j` of `e` to the
piece `j` of the chain of the piece `a = (e, i)`. -/
@[simp]
theorem subdivideRefineIso_edgeEquiv_symm_subdivideEdge (a : (subdivide tail head k).edgeSet)
    (j : Fin (m a.val.1 a.val.2 + 1))
    (h : subdivideRefineOffset m a.val.1 a.val.2 + j < subdivideRefineCount k m a.val.1 + 1) :
    (subdivideRefineIso tail head k m).edgeEquiv.symm
        (subdivideEdge tail head (subdivideRefineCount k m) a.val.1
          ⟨subdivideRefineOffset m a.val.1 a.val.2 + j, h⟩) =
      subdivideEdge (subdivideOrientation tail head k).tail
        (subdivideOrientation tail head k).head (fun a ↦ m a.val.1 a.val.2) a j := by
  rw [Equiv.symm_apply_eq, subdivideRefineIso_edgeEquiv, subdivideRefineEdge_subdivideEdge]

/-- The isomorphism sends the tail of a piece to the tail of the corresponding refined piece. -/
theorem subdivideRefineIso_vertexEquiv_tail
    (a : (subdivide (subdivideOrientation tail head k).tail
      (subdivideOrientation tail head k).head (fun a ↦ m a.val.1 a.val.2)).edgeSet) :
    (subdivideRefineIso tail head k m).vertexEquiv
        ((subdivideOrientation (subdivideOrientation tail head k).tail
          (subdivideOrientation tail head k).head (fun a ↦ m a.val.1 a.val.2)).tail a) =
      (subdivideOrientation tail head (subdivideRefineCount k m)).tail
        ((subdivideRefineIso tail head k m).edgeEquiv a) :=
  Subtype.ext <| by
    simpa using subdivideRefineVertex_subdivideNode tail head k m _
      (Nat.le_succ_of_le (subdivide_edgeSet_snd_le _ _ _ a))

/-- The isomorphism sends the head of a piece to the head of the corresponding refined piece. -/
theorem subdivideRefineIso_vertexEquiv_head
    (a : (subdivide (subdivideOrientation tail head k).tail
      (subdivideOrientation tail head k).head (fun a ↦ m a.val.1 a.val.2)).edgeSet) :
    (subdivideRefineIso tail head k m).vertexEquiv
        ((subdivideOrientation (subdivideOrientation tail head k).tail
          (subdivideOrientation tail head k).head (fun a ↦ m a.val.1 a.val.2)).head a) =
      (subdivideOrientation tail head (subdivideRefineCount k m)).head
        ((subdivideRefineIso tail head k m).edgeEquiv a) :=
  Subtype.ext <| by
    simpa [add_assoc] using subdivideRefineVertex_subdivideNode tail head k m _
      (Nat.succ_le_succ (subdivide_edgeSet_snd_le _ _ _ a))

/-- The isomorphism carries the orientation of the twice subdivided graph along its chains to
the orientation of the common refinement along its chains. -/
@[simp]
theorem orientationEquiv_subdivideRefineIso :
    (subdivideRefineIso tail head k m).orientationEquiv
        (subdivideOrientation (subdivideOrientation tail head k).tail
          (subdivideOrientation tail head k).head (fun a ↦ m a.val.1 a.val.2)) =
      subdivideOrientation tail head (subdivideRefineCount k m) :=
  Orientation.ext fun b ↦ by
    obtain ⟨a, rfl⟩ := (subdivideRefineIso tail head k m).edgeEquiv.surjective b
    rw [Iso.orientationEquiv_tail, Equiv.symm_apply_apply, subdivideRefineIso_vertexEquiv_tail]

/-! ### The metric of the common refinement -/

/-- The lengths of the pieces of the common refinement, when the piece `(e, i)` of the first
subdivision is cut into pieces of lengths `subpiece e i j`: the refined piece
`subdivideRefineOffset m e i + j` has length `subpiece e i j`, and the other values are zero. -/
def subdivideRefinePiece (subpiece : G.edgeSet → ℕ → ℕ → ℚ) (e : G.edgeSet) (n : ℕ) : ℚ :=
  ∑ i ∈ range (k e + 1), ∑ j ∈ range (m e i + 1),
    if subdivideRefineOffset m e i + j = n then subpiece e i j else 0

/-- The refined piece `subdivideRefineOffset m e i + j` has length `subpiece e i j`. -/
theorem subdivideRefinePiece_subdivideRefineOffset_add (subpiece : G.edgeSet → ℕ → ℕ → ℚ)
    {e : G.edgeSet} {i j : ℕ} (hi : i ≤ k e) (hj : j ≤ m e i) :
    subdivideRefinePiece k m subpiece e (subdivideRefineOffset m e i + j) = subpiece e i j := by
  rw [subdivideRefinePiece, sum_eq_single_of_mem i (mem_range.2 (Nat.lt_succ_of_le hi)),
    sum_eq_single_of_mem j (mem_range.2 (Nat.lt_succ_of_le hj)), ite_eq_left rfl]
  · intro j' hj' hjj'
    exact ite_eq_right fun h ↦ hjj' ((subdivideRefineOffset_add_inj m
      (Nat.le_of_lt_succ (mem_range.1 hj')) hj).1 h).2
  · intro i' _ hii'
    refine sum_eq_zero fun j' hj' ↦ ite_eq_right fun h ↦ hii' ?_
    exact ((subdivideRefineOffset_add_inj m (Nat.le_of_lt_succ (mem_range.1 hj')) hj).1 h).1

/-- The isomorphism preserves the lengths of the pieces. -/
theorem subdivideLength_subdivideRefineIso_edgeEquiv (subpiece : G.edgeSet → ℕ → ℕ → ℚ)
    (a : (subdivide (subdivideOrientation tail head k).tail
      (subdivideOrientation tail head k).head (fun a ↦ m a.val.1 a.val.2)).edgeSet) :
    subdivideLength tail head (subdivideRefineCount k m) (subdivideRefinePiece k m subpiece)
        ((subdivideRefineIso tail head k m).edgeEquiv a) =
      subdivideLength (subdivideOrientation tail head k).tail
        (subdivideOrientation tail head k).head (fun a ↦ m a.val.1 a.val.2)
        (fun a j ↦ subpiece a.val.1 a.val.2 j) a := by
  simp only [subdivideRefineIso_edgeEquiv, subdivideLength_apply, coe_subdivideRefineEdge]
  exact subdivideRefinePiece_subdivideRefineOffset_add k m subpiece
    (subdivide_edgeSet_snd_le _ _ _ a.val.1) (subdivide_edgeSet_snd_le _ _ _ a)

/-- A sum over the pieces of `e` in the common refinement is a sum over the refined pieces of the
pieces of `e`. -/
theorem sum_subdivideRefineCount {M : Type*} [AddCommMonoid M] (e : G.edgeSet)
    (f : Fin (subdivideRefineCount k m e + 1) → M) :
    ∑ n, f n = ∑ i : Fin (k e + 1), ∑ j : Fin (m e i + 1),
      f ⟨subdivideRefineOffset m e i + j, Nat.lt_succ_of_le (subdivideRefineOffset_add_le k m
        (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt))⟩ := by
  let F : ℕ → M := fun n ↦ if h : n < subdivideRefineCount k m e + 1 then f ⟨n, h⟩ else 0
  have hf : ∑ n, f n = ∑ n ∈ range (subdivideRefineOffset m e (k e + 1)), F n := by
    rw [subdivideRefineOffset_self_add_one, ← Fin.sum_univ_eq_sum_range F]
    exact sum_congr rfl fun n _ ↦ by simp only [F, n.isLt, ↓reduceDIte]
  rw [hf, sum_range_subdivideRefineOffset, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ F (subdivideRefineOffset m e i + j))]
  exact sum_congr rfl fun j _ ↦ dite_eq_left _

/-- The refined lengths of every edge add up to its length, when the pieces of every edge add up
to its length and the refined pieces of every piece add up to the length of the piece. -/
theorem sum_subdivideRefinePiece {length : G.edgeSet → ℚ} {piece : G.edgeSet → ℕ → ℚ}
    {subpiece : G.edgeSet → ℕ → ℕ → ℚ}
    (hsum : ∀ e, ∑ i : Fin (k e + 1), piece e i = length e)
    (hsub : ∀ e (i : Fin (k e + 1)), ∑ j : Fin (m e i + 1), subpiece e i j = piece e i)
    (e : G.edgeSet) :
    ∑ n : Fin (subdivideRefineCount k m e + 1), subdivideRefinePiece k m subpiece e n =
      length e := by
  rw [sum_subdivideRefineCount k m e, ← hsum e]
  refine sum_congr rfl fun i _ ↦ ?_
  simp_rw [subdivideRefinePiece_subdivideRefineOffset_add k m subpiece (Nat.le_of_lt_succ i.isLt)
    (Nat.le_of_lt_succ (Fin.isLt _))]
  exact hsub e i

end Construction

/-! ### Extension and restriction along the common refinement -/

section Cochains

variable (K : Type*) [Field K] (R : Type*) (tail head : G.edgeSet → G.vertexSet)
  (k : G.edgeSet → ℕ) (m : G.edgeSet → ℕ → ℕ)

/-- **Successive extension is extension along the common refinement.** Extending a cochain
proportionally to the pieces of lengths `piece e i`, and then to the refined pieces of lengths
`subpiece e i j`, spreads the jump `c e` as `(subpiece e i j / ℓ e) * c e`, the extension along
the common refinement, provided the intermediate pieces have nonzero length. -/
theorem subdivideExtend_subdivideExtend [CharZero K] (length : G.edgeSet → ℚ)
    (piece : G.edgeSet → ℕ → ℚ) (subpiece : G.edgeSet → ℕ → ℕ → ℚ)
    (hpiece : ∀ e (i : Fin (k e + 1)), piece e i ≠ 0) (c : G.edgeSet → K) :
    subdivideExtend K (subdivideOrientation tail head k).tail
        (subdivideOrientation tail head k).head (fun a ↦ m a.val.1 a.val.2)
        (subdivideLength tail head k piece)
        (fun a j ↦ subpiece a.val.1 a.val.2 j) (subdivideExtend K tail head k length piece c) =
      subdivideExtend K tail head (subdivideRefineCount k m) length
        (subdivideRefinePiece k m subpiece) c ∘ (subdivideRefineIso tail head k m).edgeEquiv := by
  funext a
  have hp : (piece a.val.1.val.1 a.val.1.val.2 : K) ≠ 0 := Rat.cast_ne_zero.2 <| by
    simpa using hpiece _ (subdivideEdgeIndex tail head k a.val.1)
  simp only [Function.comp_apply, subdivideExtend_apply, subdivideLength_apply,
    subdivideRefineIso_edgeEquiv, coe_subdivideRefineEdge,
    subdivideRefinePiece_subdivideRefineOffset_add k m subpiece
      (subdivide_edgeSet_snd_le _ _ _ a.val.1) (subdivide_edgeSet_snd_le _ _ _ a), Rat.cast_div]
  field_simp

/-- **Successive restriction is restriction along the common refinement.** Adding the jumps of a
cochain on the refined pieces along the chains of the pieces, and then along the chains of the
edges, adds them along the chains of the common refinement. -/
theorem subdivideRestrict_subdivideRestrict [Semiring R]
    (c : (subdivide tail head (subdivideRefineCount k m)).edgeSet → R) :
    subdivideRestrict R tail head k
        (subdivideRestrict R (subdivideOrientation tail head k).tail
          (subdivideOrientation tail head k).head (fun a ↦ m a.val.1 a.val.2)
          (c ∘ (subdivideRefineIso tail head k m).edgeEquiv)) =
      subdivideRestrict R tail head (subdivideRefineCount k m) c := by
  ext e
  simp only [subdivideRestrict_apply, Function.comp_apply, subdivideRefineIso_edgeEquiv]
  rw [sum_subdivideRefineCount k m e]
  refine sum_congr rfl fun i _ ↦ Fintype.sum_equiv (finCongr (by simp)) _ _ fun j ↦ ?_
  exact congrArg c (Subtype.ext (by simp))

end Cochains

end Graph
