/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Atoms
public import Mathlib.Order.Interval.Finset.Defs
public import TauCeti.Order.Grade.FlagVector
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Ring
import TauCeti.Data.Fin.Basic

/-!
# The face poset of a polygon

For `m ≥ 1` this file defines the poset `TauCeti.PolygonFace m` of faces of an `m`-gon: the empty
face `⊥`, the `m` vertices, the `m` edges and the whole polygon `⊤`. The vertices and the edges are
both indexed by `Fin m`, and the edge `i` joins the vertices `i` and `i + 1`, cyclically. The edges
are not identified with sets of vertices, so `m = 2` is the digon, whose two edges have the same two
vertices.

The poset is graded of rank `3`. For `m ≥ 2` its flag f-vector takes the values `m`, `m` and
`2 * m` at `{1}`, `{2}` and `{1, 2}`, and its flag h-vector takes the values `m - 1`, `m - 1` and
`1`. So the flag h-vectors of polygons take infinitely many values in a fixed rank. This is what
makes them, and their joins, useful for finding the linear span of the flag h-vectors of Eulerian
posets.

## Main definitions

* `TauCeti.PolygonFace m`: the faces of an `m`-gon, with their inclusion order and their grading.

## Main results

* `TauCeti.PolygonFace.sum_univ`: a sum over the faces, split by dimension.
* `TauCeti.PolygonFace.flagF_singleton_one`, `TauCeti.PolygonFace.flagF_singleton_two`,
  `TauCeti.PolygonFace.flagF_pair_one_two`: the flag f-vector.
* `TauCeti.PolygonFace.flagH_singleton_one`, `TauCeti.PolygonFace.flagH_singleton_two`,
  `TauCeti.PolygonFace.flagH_pair_one_two`: the flag h-vector.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.17, proof of
  Theorem 3.17.2.
* C. Defant, [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  `EnumerativeCombinatorics/Poset/Eulerian/PolygonFaces.lean`, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0). The statements and the proofs of the flag
  vectors are adapted from there. The faces are sets of vertices in that file, which requires
  `m ≥ 3`.
-/

public section

namespace TauCeti

/-- The faces of an `m`-gon with vertices and edges indexed by `Fin m`. The edge `i` joins the
vertices `i` and `i + 1`. Use `⊥` and `⊤` for the constructors `bot` and `top`. -/
inductive PolygonFace (m : ℕ) : Type
  /-- The empty face, written `⊥`. -/
  | bot : PolygonFace m
  /-- The vertex `i`. -/
  | vertex (i : Fin m) : PolygonFace m
  /-- The edge from the vertex `i` to the vertex `i + 1`. -/
  | edge (i : Fin m) : PolygonFace m
  /-- The whole polygon, written `⊤`. -/
  | top : PolygonFace m
  deriving DecidableEq, Fintype

namespace PolygonFace

variable {m : ℕ}

instance : Bot (PolygonFace m) := ⟨bot⟩

instance : Top (PolygonFace m) := ⟨top⟩

/-- Case analysis on a face of a polygon, with `⊥` and `⊤` in place of the constructors. -/
@[elab_as_elim, cases_eliminator]
protected theorem cases {motive : PolygonFace m → Prop} (bot : motive ⊥)
    (vertex : ∀ i, motive (vertex i)) (edge : ∀ i, motive (edge i)) (top : motive ⊤)
    (x : PolygonFace m) : motive x :=
  match x with
  | .bot => bot
  | .vertex i => vertex i
  | .edge i => edge i
  | .top => top

@[simp] theorem vertex_ne_bot (i : Fin m) : vertex i ≠ ⊥ := nofun

@[simp] theorem bot_ne_vertex (i : Fin m) : ⊥ ≠ vertex i := nofun

@[simp] theorem edge_ne_bot (i : Fin m) : edge i ≠ ⊥ := nofun

@[simp] theorem bot_ne_edge (i : Fin m) : ⊥ ≠ edge i := nofun

@[simp] theorem vertex_ne_top (i : Fin m) : vertex i ≠ ⊤ := nofun

@[simp] theorem top_ne_vertex (i : Fin m) : ⊤ ≠ vertex i := nofun

@[simp] theorem edge_ne_top (i : Fin m) : edge i ≠ ⊤ := nofun

@[simp] theorem top_ne_edge (i : Fin m) : ⊤ ≠ edge i := nofun

instance : Nontrivial (PolygonFace m) := ⟨⟨⊥, ⊤, nofun⟩⟩

/-- A face of an `m`-gon is the empty face, a vertex, an edge or the whole polygon. -/
private def equivSum (m : ℕ) : Unit ⊕ Fin m ⊕ Fin m ⊕ Unit ≃ PolygonFace m where
  toFun := Sum.elim (fun _ => ⊥) (Sum.elim vertex (Sum.elim edge fun _ => ⊤))
  invFun
    | .bot => .inl ()
    | .vertex i => .inr (.inl i)
    | .edge i => .inr (.inr (.inl i))
    | .top => .inr (.inr (.inr ()))
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _) <;> rfl

/-- A sum over the faces of a polygon, split into the empty face, the vertices, the edges and the
whole polygon. -/
theorem sum_univ {M : Type*} [AddCommMonoid M] (f : PolygonFace m → M) :
    ∑ x, f x = f ⊥ + (∑ i, f (vertex i) + (∑ i, f (edge i) + f ⊤)) := by
  rw [← (equivSum m).sum_comp f]
  simp [equivSum, one_nsmul]

/-- An `m`-gon has `2 * m + 2` faces, including the empty face and the whole polygon. -/
@[simp]
theorem card (m : ℕ) : Fintype.card (PolygonFace m) = 2 * m + 2 := by
  rw [Fintype.card_eq_sum_ones, sum_univ]
  simp
  ring

/-! ### The inclusion order -/

variable [NeZero m]

/-- Inclusion of faces: the edge `i` contains the vertices `i` and `i + 1`. -/
instance : LE (PolygonFace m) where
  le
    | .bot, _ => True
    | _, .top => True
    | .vertex i, .vertex j => i = j
    | .vertex i, .edge j => i = j ∨ i = j + 1
    | .edge i, .edge j => i = j
    | _, _ => False

instance : PartialOrder (PolygonFace m) where
  le_refl x := by cases x <;> simp [LE.le]
  le_trans x y z := by
    rcases x with _ | _ | _ | _ <;> rcases y with _ | _ | _ | _ <;> rcases z with _ | _ | _ | _ <;>
      simp +contextual [LE.le, or_imp]
  le_antisymm x y := by
    rcases x with _ | _ | _ | _ <;> rcases y with _ | _ | _ | _ <;> simp +contextual [LE.le]

instance : BoundedOrder (PolygonFace m) where
  bot_le _ := trivial
  le_top x := by cases x <;> trivial

@[simp]
theorem vertex_le_vertex {i j : Fin m} : vertex i ≤ vertex j ↔ i = j := Iff.rfl

/-- The vertices of the edge `j` are `j` and `j + 1`. -/
@[simp]
theorem vertex_le_edge {i j : Fin m} : vertex i ≤ edge j ↔ i = j ∨ i = j + 1 := Iff.rfl

@[simp]
theorem edge_le_edge {i j : Fin m} : edge i ≤ edge j ↔ i = j := Iff.rfl

@[simp]
theorem not_edge_le_vertex (i j : Fin m) : ¬edge i ≤ vertex j := id

instance : DecidableLE (PolygonFace m)
  | .bot, _ => .isTrue bot_le
  | .vertex _, .bot => .isFalse id
  | .vertex _, .vertex _ => decidable_of_iff _ vertex_le_vertex.symm
  | .vertex _, .edge _ => decidable_of_iff _ vertex_le_edge.symm
  | .edge _, .bot => .isFalse id
  | .edge _, .vertex _ => .isFalse id
  | .edge _, .edge _ => decidable_of_iff _ edge_le_edge.symm
  | .top, .bot => .isFalse id
  | .top, .vertex _ => .isFalse id
  | .top, .edge _ => .isFalse id
  | _, .top => .isTrue le_top

instance : DecidableLT (PolygonFace m) := decidableLTOfDecidableLE

instance : LocallyFiniteOrder (PolygonFace m) := Fintype.toLocallyFiniteOrder

@[simp]
theorem bot_lt_vertex (i : Fin m) : ⊥ < vertex i := bot_lt_iff_ne_bot.2 (vertex_ne_bot i)

@[simp]
theorem bot_lt_edge (i : Fin m) : ⊥ < edge i := bot_lt_iff_ne_bot.2 (edge_ne_bot i)

@[simp]
theorem edge_lt_top (i : Fin m) : edge i < ⊤ := lt_top_iff_ne_top.2 (edge_ne_top i)

@[simp]
theorem vertex_lt_top (i : Fin m) : vertex i < ⊤ := lt_top_iff_ne_top.2 (vertex_ne_top i)

@[simp]
theorem not_vertex_lt_vertex (i j : Fin m) : ¬vertex i < vertex j := fun h =>
  h.ne (congrArg vertex (vertex_le_vertex.1 h.le))

@[simp]
theorem vertex_lt_edge {i j : Fin m} : vertex i < edge j ↔ i = j ∨ i = j + 1 := by
  simp [lt_iff_le_not_ge]

@[simp]
theorem not_edge_lt_edge (i j : Fin m) : ¬edge i < edge j := fun h =>
  h.ne (congrArg edge (edge_le_edge.1 h.le))

@[simp]
theorem not_edge_lt_vertex (i j : Fin m) : ¬edge i < vertex j := fun h =>
  not_edge_le_vertex i j h.le

/-! ### The grading -/

/-- The faces of a polygon are graded by dimension plus one: the empty face has grade `0`, the
vertices `1`, the edges `2` and the whole polygon `3`. -/
instance : GradeMinOrder ℕ (PolygonFace m) where
  grade
    | .bot => 0
    | .vertex _ => 1
    | .edge _ => 2
    | .top => 3
  grade_strictMono x y h := by
    cases x <;> cases y <;> first | (simp at h; done) | simp
  covBy_grade x y h := by
    rw [Nat.covBy_iff_add_one_eq]
    have hlt := h.lt
    cases x <;> cases y <;> first | rfl | simp at hlt
    case bot.edge i => exact (h.2 (bot_lt_vertex i) (vertex_lt_edge.2 (.inl rfl))).elim
    case bot.top => exact (h.2 (bot_lt_vertex 0) (vertex_lt_top 0)).elim
    case vertex.top i => exact (h.2 (vertex_lt_edge.2 (.inl rfl)) (edge_lt_top i)).elim
  isMin_grade x h := by
    rw [isMin_iff_eq_bot.1 h]
    exact isMin_bot

@[simp]
theorem grade_vertex (i : Fin m) : grade ℕ (vertex i) = 1 := (rfl)

@[simp]
theorem grade_edge (i : Fin m) : grade ℕ (edge i) = 2 := (rfl)

/-- The face poset of a polygon has rank `3`. -/
@[simp]
theorem grade_top : grade ℕ (⊤ : PolygonFace m) = 3 := (rfl)

/-- The faces of grade `1` are the vertices. -/
theorem grade_eq_one_iff {x : PolygonFace m} : grade ℕ x = 1 ↔ ∃ i, vertex i = x := by
  cases x <;> simp

/-- The faces of grade `2` are the edges. -/
theorem grade_eq_two_iff {x : PolygonFace m} : grade ℕ x = 2 ↔ ∃ i, edge i = x := by
  cases x <;> simp

/-- Every vertex is an atom of the face poset. -/
@[simp]
theorem isAtom_vertex (i : Fin m) : IsAtom (vertex i) :=
  bot_covBy_iff.1 ((covBy_iff_lt_covBy_grade (𝕆 := ℕ)).2 ⟨bot_lt_vertex i, by simp⟩)

@[simp]
theorem vertex_covBy_edge {i j : Fin m} : vertex i ⋖ edge j ↔ i = j ∨ i = j + 1 := by
  rw [covBy_iff_lt_covBy_grade (𝕆 := ℕ)]
  simp

/-- Every edge is a coatom of the face poset. -/
@[simp]
theorem isCoatom_edge (i : Fin m) : IsCoatom (edge i) :=
  covBy_top_iff.1 ((covBy_iff_lt_covBy_grade (𝕆 := ℕ)).2 ⟨edge_lt_top i, by simp⟩)

/-! ### The flag vectors -/

/-- An `m`-gon has `m` vertices. -/
@[simp]
theorem flagF_singleton_one : flagF (PolygonFace m) {1} = m := by
  rw [flagF_singleton]
  refine (Nat.card_congr (Equiv.subtypeEquivRight fun _ => grade_eq_one_iff)).trans ?_
  exact (Nat.card_range_of_injective fun _ _ => vertex.inj).trans (Nat.card_fin m)

/-- An `m`-gon has `m` edges. -/
@[simp]
theorem flagF_singleton_two : flagF (PolygonFace m) {2} = m := by
  rw [flagF_singleton]
  refine (Nat.card_congr (Equiv.subtypeEquivRight fun _ => grade_eq_two_iff)).trans ?_
  exact (Nat.card_range_of_injective fun _ _ => edge.inj).trans (Nat.card_fin m)

/-- In an `m`-gon with `m ≥ 2` there are `2 * m` pairs of an edge and a vertex on it. -/
@[simp]
theorem flagF_pair_one_two (hm : 2 ≤ m) : flagF (PolygonFace m) {1, 2} = 2 * m := by
  rw [flagF_pair _ one_lt_two]
  let f : Fin m × Bool →
      {p : PolygonFace m × PolygonFace m // p.1 < p.2 ∧ grade ℕ p.1 = 1 ∧ grade ℕ p.2 = 2} :=
    fun q => ⟨(vertex (if q.2 then q.1 + 1 else q.1), edge q.1), by
      cases q.2 <;> simp, by simp, by simp⟩
  have hf : f.Bijective := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, b⟩ ⟨j, c⟩ h
      have hi := add_one_ne_self hm i
      have hj := add_one_ne_self hm j
      cases b <;> cases c <;> simp [f] at h <;> grind
    · rintro ⟨⟨x, y⟩, hxy, hx, hy⟩
      obtain ⟨i, rfl⟩ := grade_eq_one_iff.1 hx
      obtain ⟨j, rfl⟩ := grade_eq_two_iff.1 hy
      rcases vertex_lt_edge.1 hxy with rfl | rfl
      · exact ⟨(i, false), rfl⟩
      · exact ⟨(j, true), rfl⟩
  rw [← Nat.card_eq_of_bijective f hf]
  simp [mul_comm]

/-- The flag h-vector of an `m`-gon at the grade of the vertices is `m - 1`. -/
@[simp]
theorem flagH_singleton_one : flagH (PolygonFace m) {1} = m - 1 := by
  rw [flagH_singleton, flagF_singleton_one]

/-- The flag h-vector of an `m`-gon at the grade of the edges is `m - 1`. -/
@[simp]
theorem flagH_singleton_two : flagH (PolygonFace m) {2} = m - 1 := by
  rw [flagH_singleton, flagF_singleton_two]

/-- The flag h-vector of an `m`-gon with `m ≥ 2` at the grades of the vertices and the edges
is `1`. -/
@[simp]
theorem flagH_pair_one_two (hm : 2 ≤ m) : flagH (PolygonFace m) {1, 2} = 1 := by
  rw [flagH_pair _ (by decide), flagF_pair_one_two hm, flagF_singleton_one, flagF_singleton_two]
  push_cast
  ring

end PolygonFace

end TauCeti
