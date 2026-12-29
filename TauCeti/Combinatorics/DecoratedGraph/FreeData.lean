/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.DecoratedGraph.Rado
import Mathlib.Data.ZMod.Units
import TauCeti.Algebra.CharP.Two
import TauCeti.Data.ZMod.Cast
import TauCeti.Data.ZMod.Two

/-!
# The free data of a decorated graph

A decorated graph with a given level function is determined by independent finite choices: at each
vertex `v` the unit `g(v)` and the labels from `v_ℓ(1)` and `v_ℓ(2)`, and at each pair of distinct
vertices the two labels between them. The conditions on a decorated graph, and at `ℓ = 2` the
reciprocity law, involve one vertex or one pair at a time: the parity of the label from `v₂(2)` is
prescribed by the level, so the reciprocity law prescribes the parity of `λ(v, w) + λ(w, v)` in
terms of the levels of `v` and `w`. This file makes the choices into a product of nonempty finite
sets, indexed by the vertices and by the pairs `v < w` for a linear order on the vertices, and
identifies the product with the set of decorated graphs, reciprocity graphs if `ℓ = 2`.

It also describes the Rado property in these coordinates. An extension request is a level together
with a choice at the new vertex and a choice at each pair formed by the new vertex and a vertex of
`S`, independently of the graph (`TauCeti.DecoratedGraph.Pattern`), and a vertex realizes the
request when finitely many coordinates take prescribed values. The coordinates belonging to
different vertices are different. This is what makes Rado graphs generic, for the product measure
and for the product topology.

## Main definitions

* `TauCeti.DecoratedGraph.VertexData L n`: the possible decorations of a single vertex of level `n`.
* `TauCeti.DecoratedGraph.PairData ℓ m n`: the possible pairs of labels between two distinct
  vertices of levels `m` and `n`.
* `TauCeti.DecoratedGraph.FreeData L level`: the product of these sets over all vertices and all
  pairs `v < w`.
* `TauCeti.DecoratedGraph.ofFreeData`: the decorated graph with given free data.
* `TauCeti.DecoratedGraph.freeDataEquiv`: if all levels are positive, free data are the same as
  decorated graphs that satisfy the reciprocity law if `ℓ = 2`.
* `TauCeti.DecoratedGraph.Pattern L level S`: the extension requests over `S`, written without
  reference to a graph.

## Main results

* `TauCeti.DecoratedGraph.isRado_ofFreeData_iff`: the graph with free data `x` is Rado if and only
  if, for every finite set `S` and every pattern over `S`, the coordinates of `x` at some vertex
  `v ∉ S` of the right level and at the pairs `{v, s}`, `s ∈ S`, are those of the pattern.

## References

* P. Koymans and C. Pagano, *Two-step nilpotent extensions are not anabelian*, Math. Z. **306**
  (2024), art. 31, §2 before Theorem 2.8 and §3 before Theorem 3.9.
-/

public section

namespace TauCeti

namespace DecoratedGraph

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {L : LogNormalization ℓ} {V : Type*} {level : V → ℕ}

/-! ### Choices at a vertex -/

/-- The possible decorations of a single vertex of level `n` in a decorated graph: its unit and the
labels into it from `v_ℓ(1)` and `v_ℓ(2)`. The label from `v_ℓ(1)` is free only if `ℓ = 2` and
`n = 1`, and at `ℓ = 2` the parity of the label from `v₂(2)` is prescribed. -/
@[ext]
structure VertexData (L : LogNormalization ℓ) (n : ℕ) where
  /-- The unit `g(v)`. -/
  gen : (ZMod (ℓ ^ n))ˣ
  /-- The label `λ(v_ℓ(1), v)`. -/
  labelOne : ZMod (ℓ ^ n)
  /-- The label `λ(v_ℓ(2), v)`. -/
  labelTwo : ZMod (ℓ ^ n)
  /-- The label from `v_ℓ(1)` is the prescribed one, except at level `1` when `ℓ = 2`. -/
  labelOne_eq (h : padicUnitsDepth ℓ ≤ n) : labelOne = logLabel L h gen
  /-- At `ℓ = 2`, the label from `v₂(2)` is odd exactly at level `1`. -/
  cast_labelTwo_eq : ℓ = 2 → (labelTwo.cast : ZMod 2) = if n = 1 then 1 else 0

namespace VertexData

variable {n : ℕ}

instance : Finite (VertexData L n) :=
  Finite.of_injective (fun d : VertexData L n ↦ (d.gen, d.labelOne, d.labelTwo))
    fun d d' h ↦ by simpa [VertexData.ext_iff] using h

instance : Nonempty (VertexData L n) :=
  ⟨{ gen := 1
     labelOne := if h : padicUnitsDepth ℓ ≤ n then logLabel L h 1 else 0
     labelTwo := if n = 1 then 1 else 0
     labelOne_eq := fun h ↦ dite_eq_left h
     cast_labelTwo_eq := fun h2 ↦ by
      split_ifs with hn
      · exact ZMod.cast_one (by simp [hn, h2])
      · exact ZMod.cast_zero }⟩

end VertexData

/-! ### Choices at a pair of vertices -/

variable (ℓ) in
/-- The possible pairs of labels `λ(v, w)`, `λ(w, v)` between two distinct vertices `v`, `w` of
levels `m` and `n`, in a decorated graph that satisfies the reciprocity law if `ℓ = 2`. -/
@[ext]
structure PairData (m n : ℕ) where
  /-- The label `λ(v, w)`. -/
  out : ZMod (ℓ ^ min m n)
  /-- The label `λ(w, v)`. -/
  inc : ZMod (ℓ ^ min n m)
  /-- At `ℓ = 2`, the reciprocity law: `λ(v, w) + λ(w, v)` is odd exactly when `m = n = 1`. -/
  reciprocity : ℓ = 2 → (out.cast : ZMod 2) + inc.cast = if m = 1 ∧ n = 1 then 1 else 0

namespace PairData

variable {m n : ℕ}

instance : Finite (PairData ℓ m n) :=
  Finite.of_injective (fun d : PairData ℓ m n ↦ (d.out, d.inc))
    fun d d' h ↦ by simpa [PairData.ext_iff] using h

instance : Nonempty (PairData ℓ m n) :=
  ⟨{ out := if m = 1 ∧ n = 1 then 1 else 0
     inc := 0
     reciprocity := fun h2 ↦ by
      by_cases h : m = 1 ∧ n = 1
      · have h2dvd : 2 ∣ ℓ ^ min m n := by simp [h, h2]
        simp [h, ZMod.cast_one h2dvd]
      · simp [h] }⟩

/-- Exchanging the two vertices of a pair. -/
def swap (d : PairData ℓ m n) : PairData ℓ n m where
  out := d.inc
  inc := d.out
  reciprocity h2 := by rw [add_comm, d.reciprocity h2]; simp only [and_comm]

omit hℓ in
@[simp]
theorem swap_out (d : PairData ℓ m n) : d.swap.out = d.inc := (rfl)

omit hℓ in
@[simp]
theorem swap_inc (d : PairData ℓ m n) : d.swap.inc = d.out := (rfl)

omit hℓ in
@[simp]
theorem swap_swap (d : PairData ℓ m n) : d.swap.swap = d := (rfl)

variable (ℓ m n) in
/-- Exchanging the two vertices of a pair, as an equivalence. -/
def swapEquiv : PairData ℓ m n ≃ PairData ℓ n m where
  toFun := swap
  invFun := swap

omit hℓ in
@[simp]
theorem swapEquiv_apply (d : PairData ℓ m n) : swapEquiv ℓ m n d = d.swap := (rfl)

omit hℓ in
@[simp]
theorem swapEquiv_symm_apply (d : PairData ℓ n m) : (swapEquiv ℓ m n).symm d = d.swap := (rfl)

/-- Adding the same residue to both labels of a pair. This keeps the parity of their sum. -/
private def shift (hm : 0 < m) (hn : 0 < n) (a : ZMod (ℓ ^ min m n)) (d : PairData ℓ m n) :
    PairData ℓ m n where
  out := d.out + a
  inc := d.inc + a.cast
  reciprocity h2 := by
    have h2m : 2 ∣ ℓ ^ min m n := (dvd_of_eq h2.symm).trans (dvd_pow_self ℓ (lt_min hm hn).ne')
    have h2n : 2 ∣ ℓ ^ min n m := min_comm m n ▸ h2m
    rw [ZMod.cast_add h2m, ZMod.cast_add h2n, ZMod.cast_cast_of_dvd h2n (by rw [min_comm]),
      add_add_add_comm, CharTwo.add_self_eq_zero, add_zero, d.reciprocity h2]

/-- Each value of the label `λ(v, w)` occurs in the same number of choices, also at `ℓ = 2`. -/
theorem card_out_mul_pow_eq_card (a : ZMod (ℓ ^ min m n)) :
    Nat.card {d : PairData ℓ m n // d.out = a} * ℓ ^ min m n = Nat.card (PairData ℓ m n) := by
  rcases Nat.eq_zero_or_pos (min m n) with h0 | hpos
  · -- At level `0` the label takes only one value.
    have : Subsingleton (ZMod (ℓ ^ min m n)) := by
      rw [h0, pow_zero]
      infer_instance
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun d : PairData ℓ m n ↦
      Subsingleton.elim d.out a), h0, pow_zero, mul_one]
  · obtain ⟨hm, hn⟩ := lt_min_iff.1 hpos
    have hle (b c : ZMod (ℓ ^ min m n)) :
        Nat.card {d : PairData ℓ m n // d.out = b} ≤ Nat.card {d : PairData ℓ m n // d.out = c} :=
      Nat.card_le_card_of_injective
        (fun d ↦ ⟨d.val.shift hm hn (c - b), by simp [shift, d.property]⟩) fun d d' h ↦ by
          simpa [shift, Subtype.ext_iff, PairData.ext_iff] using h
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (PairData.out (ℓ := ℓ) (m := m) (n := n))),
      Nat.card_sigma, Finset.sum_congr rfl fun b _ ↦ (hle b a).antisymm (hle a b)]
    simp [mul_comm]

end PairData

/-! ### The product of all choices -/

variable (V) in
/-- The index set of the free data of a decorated graph on a linearly ordered set of vertices: the
vertices and the pairs `v < w`. -/
inductive Coord [LT V] : Type _
  /-- The coordinate of a vertex. -/
  | vertex (v : V)
  /-- The coordinate of a pair `v < w`. -/
  | pair (v w : V) (h : v < w)

variable (L level) in
/-- The finite set of choices at a coordinate. -/
@[expose]
def CoordValue [LT V] : Coord V → Type
  | .vertex v => VertexData L (level v)
  | .pair v w _ => PairData ℓ (level v) (level w)

instance [LT V] : ∀ i : Coord V, Finite (CoordValue L level i)
  | .vertex v => inferInstanceAs (Finite (VertexData L (level v)))
  | .pair v w _ => inferInstanceAs (Finite (PairData ℓ (level v) (level w)))

instance [LT V] : ∀ i : Coord V, Nonempty (CoordValue L level i)
  | .vertex v => inferInstanceAs (Nonempty (VertexData L (level v)))
  | .pair v w _ => inferInstanceAs (Nonempty (PairData ℓ (level v) (level w)))

variable (L level) in
/-- The **free data** of a decorated graph with the given levels: a choice at every vertex and at
every pair `v < w`. If all levels are positive, then by `TauCeti.DecoratedGraph.freeDataEquiv` these
are the decorated graphs that satisfy the reciprocity law if `ℓ = 2`. -/
abbrev FreeData [LT V] : Type _ := ∀ i : Coord V, CoordValue L level i

variable [LinearOrder V]

/-- The coordinate of the pair formed by two distinct vertices, in either order. -/
def Coord.ofNe {v w : V} (h : v ≠ w) : Coord V :=
  if hlt : v < w then .pair v w hlt else .pair w v (lt_of_le_of_ne (not_lt.1 hlt) h.symm)

theorem Coord.ofNe_of_lt {v w : V} (h : v < w) : Coord.ofNe h.ne = .pair v w h :=
  dite_eq_left h

theorem Coord.ofNe_of_gt {v w : V} (h : w < v) : Coord.ofNe h.ne' = .pair w v h :=
  dite_eq_right h.not_gt

/-- The coordinate of a vertex is not the coordinate of a pair. -/
theorem Coord.vertex_ne_ofNe {u v w : V} (h : v ≠ w) : Coord.vertex u ≠ Coord.ofNe h := by
  rcases h.lt_or_gt with hlt | hlt <;> simp [Coord.ofNe_of_lt, Coord.ofNe_of_gt, hlt]

/-- Two pairs of distinct vertices have the same coordinate if and only if they are equal up to
order. -/
theorem Coord.ofNe_eq_ofNe_iff {v w v' w' : V} (h : v ≠ w) (h' : v' ≠ w') :
    Coord.ofNe h = Coord.ofNe h' ↔ v = v' ∧ w = w' ∨ v = w' ∧ w = v' := by
  rcases h.lt_or_gt with hlt | hlt <;> rcases h'.lt_or_gt with hlt' | hlt' <;>
    simp only [Coord.ofNe_of_lt, Coord.ofNe_of_gt, hlt, hlt', Coord.pair.injEq] <;> grind

variable (L level) in
/-- The choices at the coordinate of two distinct vertices `v` and `w` are the possible pairs of
labels `λ(v, w)`, `λ(w, v)`, in this order. -/
def CoordValue.pairEquiv {v w : V} (h : v ≠ w) :
    CoordValue L level (.ofNe h) ≃ PairData ℓ (level v) (level w) :=
  if hlt : v < w then Equiv.cast (congrArg (CoordValue L level) (Coord.ofNe_of_lt hlt))
  else (Equiv.cast (congrArg (CoordValue L level)
    (Coord.ofNe_of_gt (lt_of_le_of_ne (not_lt.1 hlt) h.symm)))).trans
      (PairData.swapEquiv ℓ (level w) (level v))

/-- The number of choices at the coordinate of a vertex. -/
theorem CoordValue.card_vertex (v : V) :
    Nat.card (CoordValue L level (.vertex v)) = Nat.card (VertexData L (level v)) := (rfl)

/-- The number of choices at the coordinate of a pair of distinct vertices, in either order. -/
theorem CoordValue.card_ofNe {v w : V} (h : v ≠ w) :
    Nat.card (CoordValue L level (.ofNe h)) = Nat.card (PairData ℓ (level v) (level w)) :=
  Nat.card_congr (CoordValue.pairEquiv L level h)

namespace FreeData

/-- The choice at the vertex `v`. -/
def atVertex (x : FreeData L level) (v : V) : VertexData L (level v) := x (.vertex v)

theorem atVertex_def (x : FreeData L level) (v : V) : x.atVertex v = x (.vertex v) := (rfl)

/-- The labels between two distinct vertices `v` and `w`, in either order. -/
def atPair (x : FreeData L level) {v w : V} (h : v ≠ w) : PairData ℓ (level v) (level w) :=
  CoordValue.pairEquiv L level h (x (.ofNe h))

theorem atPair_def (x : FreeData L level) {v w : V} (h : v ≠ w) :
    x.atPair h = CoordValue.pairEquiv L level h (x (.ofNe h)) := (rfl)

private theorem cast_apply (x : FreeData L level) {i j : Coord V} (h : i = j) :
    cast (congrArg (CoordValue L level) h) (x i) = x j := by
  subst h
  rfl

theorem atPair_of_lt (x : FreeData L level) {v w : V} (h : v < w) :
    x.atPair h.ne = x (.pair v w h) := by
  rw [atPair, CoordValue.pairEquiv, dite_eq_left h]
  -- `CoordValue` at `Coord.pair` is `PairData` by definition, which `rw` does not see.
  exact (Equiv.cast_apply _ _).trans (x.cast_apply (Coord.ofNe_of_lt h))

theorem atPair_of_gt (x : FreeData L level) {v w : V} (h : w < v) :
    x.atPair h.ne' = PairData.swap (x (.pair w v h)) := by
  rw [atPair, CoordValue.pairEquiv, dite_eq_right h.not_gt]
  -- `CoordValue` at `Coord.pair` is `PairData` by definition, which `rw` does not see.
  exact (Equiv.trans_apply _ _ _).trans <| (PairData.swapEquiv_apply _).trans <|
    congrArg PairData.swap <| (Equiv.cast_apply _ _).trans (x.cast_apply (Coord.ofNe_of_gt h))

@[simp]
theorem swap_atPair (x : FreeData L level) {v w : V} (h : v ≠ w) :
    (x.atPair h).swap = x.atPair h.symm := by
  rcases h.lt_or_gt with hlt | hlt
  · rw [atPair_of_lt x hlt, atPair_of_gt x hlt]
  · rw [atPair_of_lt x hlt, atPair_of_gt x hlt]
    exact PairData.swap_swap _

/-- Free data are determined by the choices at the vertices and at the pairs. -/
theorem ext_iff {x y : FreeData L level} :
    x = y ↔ (∀ v, x.atVertex v = y.atVertex v) ∧
      ∀ v w (h : v ≠ w), x.atPair h = y.atPair h := by
  refine ⟨by rintro rfl; simp, fun h ↦ funext fun i ↦ ?_⟩
  cases i with
  | vertex v => exact h.1 v
  | pair v w hlt => rw [← atPair_of_lt x hlt, ← atPair_of_lt y hlt, h.2 v w hlt.ne]

end FreeData

/-- The decorated graph with the given free data. -/
def ofFreeData (hlevel : ∀ v, 0 < level v) (x : FreeData L level) : DecoratedGraph ℓ L V level where
  gen v := (x.atVertex v).gen
  label v w := if h : v = w then 0 else (x.atPair h).out
  labelOne v := (x.atVertex v).labelOne
  labelTwo v := (x.atVertex v).labelTwo
  level_pos := hlevel
  label_self v := by simp
  labelOne_eq v := (x.atVertex v).labelOne_eq
  labelTwo_odd_iff h2 v := by
    rw [← Nat.odd_iff, ← ZMod.natCast_eq_one_iff_odd, ← ZMod.cast_eq_val,
      (x.atVertex v).cast_labelTwo_eq h2]
    simp

section OfFreeData

variable (hlevel : ∀ v, 0 < level v) (x : FreeData L level)

@[simp]
theorem ofFreeData_gen (v : V) : (ofFreeData hlevel x).gen v = (x.atVertex v).gen := (rfl)

@[simp]
theorem ofFreeData_labelOne (v : V) :
    (ofFreeData hlevel x).labelOne v = (x.atVertex v).labelOne := (rfl)

@[simp]
theorem ofFreeData_labelTwo (v : V) :
    (ofFreeData hlevel x).labelTwo v = (x.atVertex v).labelTwo := (rfl)

theorem ofFreeData_label_eq_out {v w : V} (h : v ≠ w) :
    (ofFreeData hlevel x).label v w = (x.atPair h).out := by
  simp [ofFreeData, h]

/-- The label in the opposite direction is the other component of the same choice. -/
theorem ofFreeData_label_eq_inc {v w : V} (h : v ≠ w) :
    (ofFreeData hlevel x).label w v = (x.atPair h).inc := by
  rw [ofFreeData_label_eq_out hlevel x h.symm, ← x.swap_atPair h, PairData.swap_out]

/-- A decorated graph built from free data satisfies the reciprocity law at `ℓ = 2`. -/
theorem isReciprocity_ofFreeData (h2 : ℓ = 2) : (ofFreeData hlevel x).IsReciprocity :=
  (isReciprocity_iff _ h2).2 fun v w hvw ↦ by
    rw [ofFreeData_label_eq_out hlevel x hvw, ofFreeData_label_eq_inc hlevel x hvw]
    exact (x.atPair hvw).reciprocity h2

end OfFreeData

/-- The free data of a decorated graph that satisfies the reciprocity law if `ℓ = 2`. -/
def toFreeData (Φ : DecoratedGraph ℓ L V level) (hΦ : ℓ = 2 → Φ.IsReciprocity) : FreeData L level
  | .vertex v => {
      gen := Φ.gen v
      labelOne := Φ.labelOne v
      labelTwo := Φ.labelTwo v
      labelOne_eq := Φ.labelOne_eq v
      cast_labelTwo_eq := fun h2 ↦ Φ.cast_labelTwo_of_eq_two h2 v }
  | .pair v w h => {
      out := Φ.label v w
      inc := Φ.label w v
      reciprocity := fun h2 ↦ (isReciprocity_iff Φ h2).1 (hΦ h2) v w h.ne }

section ToFreeData

variable (Φ : DecoratedGraph ℓ L V level) (hΦ : ℓ = 2 → Φ.IsReciprocity)

@[simp]
theorem atVertex_toFreeData_gen (v : V) : ((Φ.toFreeData hΦ).atVertex v).gen = Φ.gen v := (rfl)

@[simp]
theorem atVertex_toFreeData_labelOne (v : V) :
    ((Φ.toFreeData hΦ).atVertex v).labelOne = Φ.labelOne v := (rfl)

@[simp]
theorem atVertex_toFreeData_labelTwo (v : V) :
    ((Φ.toFreeData hΦ).atVertex v).labelTwo = Φ.labelTwo v := (rfl)

@[simp]
theorem atPair_toFreeData_out {v w : V} (h : v ≠ w) :
    ((Φ.toFreeData hΦ).atPair h).out = Φ.label v w := by
  rcases h.lt_or_gt with hlt | hlt
  · rw [FreeData.atPair_of_lt _ hlt, toFreeData]
  · rw [FreeData.atPair_of_gt _ hlt, toFreeData, PairData.swap_out]

@[simp]
theorem atPair_toFreeData_inc {v w : V} (h : v ≠ w) :
    ((Φ.toFreeData hΦ).atPair h).inc = Φ.label w v := by
  rw [← atPair_toFreeData_out Φ hΦ h.symm, ← FreeData.swap_atPair _ h, PairData.swap_out]

/-- A decorated graph is determined by its free data. -/
@[simp]
theorem ofFreeData_toFreeData (hlevel : ∀ v, 0 < level v) :
    ofFreeData hlevel (Φ.toFreeData hΦ) = Φ := by
  refine DecoratedGraph.ext (by ext; simp) ?_ (by ext; simp) (by ext; simp)
  funext v w
  rcases eq_or_ne v w with rfl | h
  · simp
  · simp [ofFreeData_label_eq_out hlevel _ h]

end ToFreeData

/-- The free data of the decorated graph built from `x` are `x`. -/
@[simp]
theorem toFreeData_ofFreeData (hlevel : ∀ v, 0 < level v) (x : FreeData L level)
    (hx : ℓ = 2 → (ofFreeData hlevel x).IsReciprocity) :
    (ofFreeData hlevel x).toFreeData hx = x := by
  refine FreeData.ext_iff.2 ⟨fun v ↦ by ext1 <;> simp, fun v w h ↦ ?_⟩
  ext1 <;> simp [ofFreeData_label_eq_out hlevel x h, ofFreeData_label_eq_inc hlevel x h]

/-- **Free data are decorated graphs.** If all levels are positive, a choice at every vertex and at
every pair `v < w` is the same as a decorated graph, which has to satisfy the reciprocity law if
`ℓ = 2`. -/
def freeDataEquiv (hlevel : ∀ v, 0 < level v) :
    FreeData L level ≃ {Φ : DecoratedGraph ℓ L V level // ℓ = 2 → Φ.IsReciprocity} where
  toFun x := ⟨ofFreeData hlevel x, isReciprocity_ofFreeData hlevel x⟩
  invFun Φ := Φ.val.toFreeData Φ.property
  left_inv x := toFreeData_ofFreeData hlevel x _
  right_inv Φ := Subtype.ext (ofFreeData_toFreeData Φ.val Φ.property hlevel)

@[simp]
theorem freeDataEquiv_apply_coe (hlevel : ∀ v, 0 < level v) (x : FreeData L level) :
    (freeDataEquiv hlevel x : DecoratedGraph ℓ L V level) = ofFreeData hlevel x := (rfl)

@[simp]
theorem freeDataEquiv_symm_apply (hlevel : ∀ v, 0 < level v)
    (Φ : {Φ : DecoratedGraph ℓ L V level // ℓ = 2 → Φ.IsReciprocity}) :
    (freeDataEquiv hlevel).symm Φ = Φ.val.toFreeData Φ.property := (rfl)

/-! ### Extension requests in coordinates -/

variable (L level) in
omit [LinearOrder V] in
/-- An extension request over `S`, written without reference to a decorated graph: the level `n ≥ 1`
of a new vertex, its decorations, and the labels between the new vertex and each `s ∈ S`. -/
structure Pattern (S : Finset V) where
  /-- The level of the new vertex. -/
  n : ℕ
  one_le : 1 ≤ n
  /-- The decorations of the new vertex. -/
  vertex : VertexData L n
  /-- The labels between the new vertex and the vertices of `S`. -/
  pair (s : S) : PairData ℓ n (level s)

namespace Pattern

variable {S : Finset V}

omit [LinearOrder V] in
instance : Countable (Pattern L level S) := by
  let f (p : Pattern L level S) : Σ n : ℕ, VertexData L n × ∀ s : S, PairData ℓ n (level s) :=
    ⟨p.n, p.vertex, p.pair⟩
  refine Function.Injective.countable (f := f) fun p q h ↦ ?_
  cases p
  cases q
  simp only [f, Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simp_all

-- Exposed because the statements of the `simps` lemmas on the fields after `n`, whose types depend
-- on the level, have the right types only after unfolding `toRequest`.
omit [LinearOrder V] in
/-- The extension request over `S` of a decorated graph that a pattern describes. -/
@[expose, simps]
def toRequest (p : Pattern L level S) (Φ : DecoratedGraph ℓ L V level) : Request Φ S where
  n := p.n
  one_le := p.one_le
  gen := p.vertex.gen
  fromOne := p.vertex.labelOne
  fromTwo := p.vertex.labelTwo
  out s := (p.pair s).out
  inc s := (p.pair s).inc
  fromOne_eq := p.vertex.labelOne_eq
  cast_fromTwo_eq_one_iff h2 := by simp [p.vertex.cast_labelTwo_eq h2]
  reciprocity h2 s := by
    rw [Φ.cast_labelTwo_of_eq_two h2, p.vertex.cast_labelTwo_eq h2, mul_comm,
      eq_add_ite_mul_ite_iff_of_charTwo, (p.pair s).reciprocity h2]

omit [LinearOrder V] in
/-- Every extension request over `S` is described by a pattern. -/
theorem toRequest_surjective (Φ : DecoratedGraph ℓ L V level) :
    Function.Surjective fun p : Pattern L level S ↦ p.toRequest Φ := fun r ↦ by
  have hTwo (h2 : ℓ = 2) : (r.fromTwo.cast : ZMod 2) = if r.n = 1 then 1 else 0 := by
    split_ifs with h
    · exact (r.cast_fromTwo_eq_one_iff h2).2 h
    · exact (ZMod.eq_zero_or_eq_one _).resolve_right fun h' ↦
        h ((r.cast_fromTwo_eq_one_iff h2).1 h')
  refine ⟨⟨r.n, r.one_le, ⟨r.gen, r.fromOne, r.fromTwo, r.fromOne_eq, hTwo⟩,
    fun s ↦ ⟨r.out s, r.inc s, fun h2 ↦ ?_⟩⟩, rfl⟩
  rw [← eq_add_ite_mul_ite_iff_of_charTwo, mul_comm, ← hTwo h2, ← Φ.cast_labelTwo_of_eq_two h2]
  exact r.reciprocity h2 s

-- Exposed because the statements of `target_none` and `pairEquiv_target_some` have the right types
-- only after unfolding `block`.
/-- The coordinates that decide whether the vertex `v ∉ S` realizes an extension request over `S`:
the coordinate of `v` and the coordinates of the pairs formed by `v` and the vertices of `S`. -/
@[expose]
def block {v : V} (hv : v ∉ S) : Option S → Coord V
  | none => .vertex v
  | some s => .ofNe (ne_of_mem_of_not_mem s.property hv).symm

@[simp]
theorem block_none {v : V} (hv : v ∉ S) : block hv none = .vertex v := rfl

@[simp]
theorem block_some {v : V} (hv : v ∉ S) (s : S) :
    block hv (some s) = .ofNe (ne_of_mem_of_not_mem s.property hv).symm := rfl

theorem block_injective {v : V} (hv : v ∉ S) : Function.Injective (block hv) := by
  rintro (_ | s) (_ | t) h
  · rfl
  · exact absurd h (Coord.vertex_ne_ofNe (ne_of_mem_of_not_mem t.property hv).symm)
  · exact absurd h.symm (Coord.vertex_ne_ofNe (ne_of_mem_of_not_mem s.property hv).symm)
  · rcases (Coord.ofNe_eq_ofNe_iff (ne_of_mem_of_not_mem s.property hv).symm
      (ne_of_mem_of_not_mem t.property hv).symm).1 h with ⟨-, h⟩ | ⟨h, -⟩
    · exact congrArg some (Subtype.ext h)
    · exact absurd (h ▸ t.property) hv

/-- The coordinates that decide whether two different vertices realize extension requests over `S`
are different. -/
theorem disjoint_range_block {v w : V} (hv : v ∉ S) (hw : w ∉ S) (h : v ≠ w) :
    Disjoint (Set.range (block hv)) (Set.range (block hw)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_ | s, rfl⟩ ⟨_ | t, h'⟩
  · exact h (Coord.vertex.inj h').symm
  · exact Coord.vertex_ne_ofNe (ne_of_mem_of_not_mem t.property hw).symm h'.symm
  · exact Coord.vertex_ne_ofNe (ne_of_mem_of_not_mem s.property hv).symm h'
  · rcases (Coord.ofNe_eq_ofNe_iff (ne_of_mem_of_not_mem t.property hw).symm
      (ne_of_mem_of_not_mem s.property hv).symm).1 h' with ⟨h', -⟩ | ⟨h', -⟩
    · exact h h'.symm
    · exact hw (h' ▸ s.property)

/-- The values that a pattern over `S` prescribes at the coordinates
`TauCeti.DecoratedGraph.Pattern.block` of a vertex `v ∉ S` of the right level. -/
def target (p : Pattern L level S) {v : V} (hv : v ∉ S) (hn : level v = p.n) :
    ∀ a : Option S, CoordValue L level (block hv a)
  | none => (hn ▸ p.vertex : VertexData L (level v))
  | some s => (CoordValue.pairEquiv L level (ne_of_mem_of_not_mem s.property hv).symm).symm
      (hn ▸ p.pair s : PairData ℓ (level v) (level s))

/-- At the coordinate of the vertex `v` itself, a pattern prescribes its vertex data. -/
theorem target_none (p : Pattern L level S) {v : V} (hv : v ∉ S) (hn : level v = p.n) :
    p.target hv hn none = (hn ▸ p.vertex : VertexData L (level v)) := (rfl)

/-- At the coordinate of the pair formed by `v` and `s ∈ S`, a pattern prescribes its pair data at
`s`. -/
@[simp]
theorem pairEquiv_target_some (p : Pattern L level S) {v : V} (hv : v ∉ S) (hn : level v = p.n)
    (s : S) :
    CoordValue.pairEquiv L level (ne_of_mem_of_not_mem s.property hv).symm
      (p.target hv hn (some s)) = (hn ▸ p.pair s : PairData ℓ (level v) (level s)) :=
  Equiv.apply_symm_apply _ _

/-- Free data have the coordinates that a pattern prescribes if and only if the choices at `v` and
at the pairs formed by `v` and the vertices of `S` are those of the pattern. -/
theorem forall_block_eq_target_iff (p : Pattern L level S) {v : V} (hv : v ∉ S)
    (hn : level v = p.n) (x : FreeData L level) :
    (∀ a, x (block hv a) = p.target hv hn a) ↔
      x.atVertex v = hn ▸ p.vertex ∧
        ∀ s : S, x.atPair (ne_of_mem_of_not_mem s.property hv).symm = hn ▸ p.pair s := by
  rw [Option.forall]
  refine and_congr ?_ (forall_congr' fun s ↦ ?_)
  · -- `block hv none` is `Coord.vertex v` by definition.
    rw [target_none, FreeData.atVertex_def]
    exact Iff.rfl
  · -- `block hv (some s)` is the coordinate `Coord.ofNe` of `v` and `s` by definition.
    rw [FreeData.atPair_def, ← pairEquiv_target_some p hv hn s]
    exact (CoordValue.pairEquiv L level _).apply_eq_iff_eq.symm

/-- **Realizing a request is prescribing finitely many coordinates.** The vertex `v` realizes the
extension request described by a pattern in the graph with free data `x` if and only if it lies
outside `S`, has the right level, and the coordinates of `x` in its block are the prescribed
ones. -/
theorem isRealizedBy_toRequest_iff (p : Pattern L level S) (hlevel : ∀ v, 0 < level v)
    (x : FreeData L level) (v : V) :
    (p.toRequest (ofFreeData hlevel x)).IsRealizedBy v 1 ↔
      ∃ (hv : v ∉ S) (hn : level v = p.n), ∀ a, x (block hv a) = p.target hv hn a := by
  obtain ⟨n, one_le, d, e⟩ := p
  have hone (s : S) : ((1 : ZMod (ℓ ^ n)).cast : ZMod (ℓ ^ min n (level s))) = 1 :=
    ZMod.cast_one (pow_dvd_pow ℓ (min_le_left _ _))
  -- Unfolding the request lets `simp` see that the casts below are between equal moduli.
  unfold toRequest
  constructor
  · intro h
    obtain rfl : level v = n := h.level_eq
    have hne (s : S) := (ne_of_mem_of_not_mem s.property h.notMem).symm
    -- The transports in `forall_block_eq_target_iff` are along `rfl`.
    refine ⟨h.notMem, rfl, (forall_block_eq_target_iff _ _ _ _).2
      ⟨VertexData.ext (Units.ext ?_) ?_ ?_, fun s ↦ PairData.ext ?_ ?_⟩⟩
    · simpa [ZMod.cast_id] using h.cast_gen_eq
    · simpa [ZMod.cast_id] using h.cast_labelOne_eq
    · simpa [ZMod.cast_id] using h.cast_labelTwo_eq
    · simpa [ofFreeData_label_eq_out hlevel x (hne s), hone, ZMod.cast_id] using
        h.cast_label_out_eq s
    · simpa [ofFreeData_label_eq_inc hlevel x (hne s), ZMod.cast_id] using h.cast_label_inc_eq s
  · rintro ⟨hv, hn, h⟩
    obtain rfl : level v = n := hn
    have hne (s : S) := (ne_of_mem_of_not_mem s.property hv).symm
    -- The transports in `forall_block_eq_target_iff` are along `rfl`.
    obtain ⟨hd, he⟩ : x.atVertex v = d ∧ ∀ s : S, x.atPair (hne s) = e s :=
      (forall_block_eq_target_iff _ _ _ _).1 h
    refine ⟨hv, rfl, ?_, ?_, ?_, fun s ↦ ?_, fun s ↦ ?_⟩
    · simp [hd, ZMod.cast_id]
    · simp [hd, ZMod.cast_id]
    · simp [hd, ZMod.cast_id]
    · simp [ofFreeData_label_eq_out hlevel x (hne s), he, hone, ZMod.cast_id]
    · simp [ofFreeData_label_eq_inc hlevel x (hne s), he, ZMod.cast_id]

end Pattern

/-- **The Rado property in coordinates.** The decorated graph with free data `x` is Rado if and only
if, for every finite set `S` of vertices and every pattern over `S`, some vertex `v ∉ S` of the
right level has the coordinates that the pattern prescribes. -/
theorem isRado_ofFreeData_iff (hlevel : ∀ v, 0 < level v) (x : FreeData L level) :
    (ofFreeData hlevel x).IsRado ↔ ∀ (S : Finset V) (p : Pattern L level S),
      ∃ v : {v // v ∉ S ∧ level v = p.n}, ∀ a,
        x (Pattern.block v.property.1 a) = p.target v.property.1 v.property.2 a := by
  rw [isRado_def, and_iff_right (isReciprocity_ofFreeData hlevel x)]
  refine forall_congr' fun S ↦ (Pattern.toRequest_surjective _).forall.trans <|
    forall_congr' fun p ↦ ?_
  simp only [Pattern.isRealizedBy_toRequest_iff, Subtype.exists]
  exact exists_congr fun v ↦
    ⟨fun ⟨hv, hn, h⟩ ↦ ⟨⟨hv, hn⟩, h⟩, fun ⟨⟨hv, hn⟩, h⟩ ↦ ⟨hv, hn, h⟩⟩

end DecoratedGraph

end TauCeti
