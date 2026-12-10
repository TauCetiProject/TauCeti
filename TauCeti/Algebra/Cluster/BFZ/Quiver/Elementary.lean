/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BFZ.Successor
public import TauCeti.Algebra.Cluster.IceQuiver.Amalgamation

import Mathlib.Tactic.Ring

/-!
# Elementary BFZ quivers and vertex embeddings

For each signed letter `l : I ⊕ I` and symmetrizable integer matrix `A` with positive weights `s`
satisfying `s i * A j i = s j * A i j`, Goncharov–Shen's all-frozen elementary quiver `J_∘(l)`
has two vertices of colour `Sum.elim id id l` (at levels `0` and `1`, joined by an arrow of
weight `±1`) and one level-zero vertex of every other colour. Half-arrows join a level-zero
vertex of another colour to the two letter-colour vertices when the corresponding off-diagonal
Cartan entries are nonzero.

Amalgamating `J_∘(w[a])` along a double word `w : List (I ⊕ I)` via `List.bfzLetterVertexEmb`
identifies successive boundary vertices of each colour and yields `List.bfzFrozenQuiver`.

## References

* V. Fock and A. Goncharov, *Cluster X-varieties, amalgamation, and Poisson–Lie groups*,
  Algebra, Arithmetic, and Geometry (2009), §3.2.
* A. Goncharov and L. Shen, *Quantum geometry of moduli spaces of local systems and
  representation theory*, §11.2.1.
-/

public section

namespace Matrix

open TauCeti

variable {I : Type*} [DecidableEq I]

/-! ### Elementary all-frozen quivers -/

/-- The rational full matrix of the all-frozen elementary quiver `J_∘(l)` associated to a single
signed letter `l : I ⊕ I` and integer matrix `A` (Goncharov–Shen, §11.2.1, transposed to the
column convention). -/
def bfzElementaryFullMatrix (A : Matrix I I ℤ) (l : I ⊕ I) :
    Matrix [l].BfzVertex [l].BfzVertex ℚ :=
  fun u v ↦
    let k := Sum.elim id id l
    let ε : ℚ := if l.isLeft then 1 else -1
    if u.color = k then
      if v.color = k then ε * ((v.level : ℚ) - (u.level : ℚ))
      else -ε * ((u.level : ℚ) - 1 / 2) * (A v.color k : ℚ)
    else
      if v.color = k then ε * ((v.level : ℚ) - 1 / 2) * (A k u.color : ℚ)
      else 0

theorem bfzElementaryFullMatrix_apply_of_color_eq (A : Matrix I I ℤ) (l : I ⊕ I)
    {u v : [l].BfzVertex} (hu : u.color = Sum.elim id id l) (hv : v.color = Sum.elim id id l) :
    bfzElementaryFullMatrix A l u v =
      (if l.isLeft then (1 : ℚ) else -1) * ((v.level : ℚ) - (u.level : ℚ)) := by
  simp [bfzElementaryFullMatrix, hu, hv]

theorem bfzElementaryFullMatrix_apply_of_color_eq_ne (A : Matrix I I ℤ) (l : I ⊕ I)
    {u v : [l].BfzVertex} (hu : u.color = Sum.elim id id l) (hv : v.color ≠ Sum.elim id id l) :
    bfzElementaryFullMatrix A l u v =
      -(if l.isLeft then (1 : ℚ) else -1) * ((u.level : ℚ) - 1 / 2) *
        (A v.color (Sum.elim id id l) : ℚ) := by
  simp [bfzElementaryFullMatrix, hu, hv]

theorem bfzElementaryFullMatrix_apply_of_color_ne_eq (A : Matrix I I ℤ) (l : I ⊕ I)
    {u v : [l].BfzVertex} (hu : u.color ≠ Sum.elim id id l) (hv : v.color = Sum.elim id id l) :
    bfzElementaryFullMatrix A l u v =
      (if l.isLeft then (1 : ℚ) else -1) * ((v.level : ℚ) - 1 / 2) *
        (A (Sum.elim id id l) u.color : ℚ) := by
  simp [bfzElementaryFullMatrix, hu, hv]

theorem bfzElementaryFullMatrix_apply_of_color_ne (A : Matrix I I ℤ) (l : I ⊕ I)
    {u v : [l].BfzVertex} (hu : u.color ≠ Sum.elim id id l) (hv : v.color ≠ Sum.elim id id l) :
    bfzElementaryFullMatrix A l u v = 0 := by
  simp [bfzElementaryFullMatrix, hu, hv]

@[simp]
theorem bfzElementaryFullMatrix_apply_self (A : Matrix I I ℤ) (l : I ⊕ I)
    (u : [l].BfzVertex) :
    bfzElementaryFullMatrix A l u u = 0 := by
  by_cases hu : u.color = Sum.elim id id l <;> simp [bfzElementaryFullMatrix, hu]

private theorem bfzElementary_weight_mul_eq_ne (A : Matrix I I ℤ) (s : I → ℤ)
    (hAs : ∀ i j, s i * A j i = s j * A i j) (l : I ⊕ I)
    {u v : [l].BfzVertex} (hu : u.color = Sum.elim id id l) (hv : v.color ≠ Sum.elim id id l) :
    (s u.color : ℚ) * bfzElementaryFullMatrix A l u v =
      -((s v.color : ℚ) * bfzElementaryFullMatrix A l v u) := by
  set k := Sum.elim id id l
  have hq : (s k : ℚ) * (A v.color k : ℚ) = (s v.color : ℚ) * (A k v.color : ℚ) := by
    exact_mod_cast hAs k v.color
  rw [bfzElementaryFullMatrix_apply_of_color_eq_ne A l hu hv,
    bfzElementaryFullMatrix_apply_of_color_ne_eq A l hv hu, hu]
  calc
    (s k : ℚ) * (-(if l.isLeft then (1 : ℚ) else -1) * ((u.level : ℚ) - 1 / 2) *
        (A v.color k : ℚ))
      = -((if l.isLeft then (1 : ℚ) else -1) * ((u.level : ℚ) - 1 / 2)) *
          ((s k : ℚ) * (A v.color k : ℚ)) := by ring
    _ = -((if l.isLeft then (1 : ℚ) else -1) * ((u.level : ℚ) - 1 / 2)) *
          ((s v.color : ℚ) * (A k v.color : ℚ)) := by rw [hq]
    _ = -((s v.color : ℚ) * ((if l.isLeft then (1 : ℚ) else -1) * ((u.level : ℚ) - 1 / 2) *
          (A k v.color : ℚ))) := by ring

/-- The elementary full matrix satisfies weighted skew-symmetry for positive weights `s`
symmetrizing `A`. Since there are no mutable vertices, row and column integrality are vacuous. -/
theorem isFullMatrix_bfzElementaryFullMatrix (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hAs : ∀ i j, s i * A j i = s j * A i j) (l : I ⊕ I) :
    WeightedIceQuiver.IsFullMatrix (Function.Embedding.ofIsEmpty : Empty ↪ [l].BfzVertex)
      (fun v ↦ s v.color) (bfzElementaryFullMatrix A l) := by
  refine ⟨⟨fun v ↦ by exact_mod_cast hs v.color, fun u v ↦ ?_⟩, fun k ↦ k.elim, fun _ k ↦ k.elim⟩
  set k := Sum.elim id id l
  by_cases hu : u.color = k <;> by_cases hv : v.color = k
  · rw [bfzElementaryFullMatrix_apply_of_color_eq A l hu hv,
      bfzElementaryFullMatrix_apply_of_color_eq A l hv hu, hu, hv]
    ring
  · exact bfzElementary_weight_mul_eq_ne A s hAs l hu hv
  · exact neg_eq_iff_eq_neg.mp (bfzElementary_weight_mul_eq_ne A s hAs l hv hu).symm
  · rw [bfzElementaryFullMatrix_apply_of_color_ne A l hu hv,
      bfzElementaryFullMatrix_apply_of_color_ne A l hv hu]
    simp

/-- The all-frozen elementary weighted ice quiver `J_∘(l)` for a single signed letter `l`. -/
noncomputable def bfzElementaryQuiver (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hAs : ∀ i j, s i * A j i = s j * A i j) (l : I ⊕ I) :
    WeightedIceQuiver (Function.Embedding.ofIsEmpty : Empty ↪ [l].BfzVertex) :=
  WeightedIceQuiver.ofFullMatrix (fun v ↦ s v.color) (bfzElementaryFullMatrix A l)
    (isFullMatrix_bfzElementaryFullMatrix A s hs hAs l)

/-- The weight of an elementary quiver vertex is the weight of its colour. -/
@[simp]
theorem weight_bfzElementaryQuiver (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hAs : ∀ i j, s i * A j i = s j * A i j) (l : I ⊕ I) :
    (bfzElementaryQuiver A s hs hAs l).weight = fun v ↦ s v.color :=
  WeightedIceQuiver.weight_ofFullMatrix _ _ _

/-- The full matrix of an elementary quiver is its prescribed elementary matrix. -/
@[simp]
theorem fullMatrix_bfzElementaryQuiver (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hAs : ∀ i j, s i * A j i = s j * A i j) (l : I ⊕ I) :
    (bfzElementaryQuiver A s hs hAs l).fullMatrix = bfzElementaryFullMatrix A l :=
  WeightedIceQuiver.fullMatrix_ofFullMatrix _ _ _

end Matrix

namespace List

open TauCeti

variable {I : Type*} [DecidableEq I]

/-! ### Vertex embeddings and boundary identifications -/

/-- The canonical embedding of exchangeable vertices into all vertices of a double word. -/
def bfzExchangeableEmb (w : List (I ⊕ I)) : w.BfzExchangeable ↪ w.BfzVertex :=
  Function.Embedding.subtype _

@[simp]
theorem bfzExchangeableEmb_apply (w : List (I ⊕ I)) (v : w.BfzExchangeable) :
    w.bfzExchangeableEmb v = v.val :=
  (rfl)

/-- The initial (level-zero) boundary vertex of colour `i` in `w`. -/
def bfzLeftBoundary (w : List (I ⊕ I)) (i : I) : w.BfzVertex :=
  ⟨i, 0, Nat.zero_le _⟩

@[simp]
theorem color_bfzLeftBoundary (w : List (I ⊕ I)) (i : I) :
    (w.bfzLeftBoundary i).color = i := (rfl)

@[simp]
theorem level_bfzLeftBoundary (w : List (I ⊕ I)) (i : I) :
    (w.bfzLeftBoundary i).level = 0 := (rfl)

/-- The final boundary vertex of colour `i` in `w`. -/
def bfzRightBoundary (w : List (I ⊕ I)) (i : I) : w.BfzVertex :=
  ⟨i, w.bfzColorCount i, le_rfl⟩

@[simp]
theorem color_bfzRightBoundary (w : List (I ⊕ I)) (i : I) :
    (w.bfzRightBoundary i).color = i := (rfl)

@[simp]
theorem level_bfzRightBoundary (w : List (I ⊕ I)) (i : I) :
    (w.bfzRightBoundary i).level = w.bfzColorCount i := (rfl)

/-- Embed the vertices of the `a`-th elementary factor `[w[a]]` into the vertices of `w` by
shifting levels by the number of occurrences of that colour to the left of `a`. -/
def bfzLetterVertexEmb (w : List (I ⊕ I)) (a : Fin w.length) :
    [w[a.val]].BfzVertex ↪ w.BfzVertex where
  toFun u := ⟨u.color, (w.take a).bfzColorCount u.color + u.level, by
    have htake : w.take (a.val + 1) <+: w := take_prefix _ _
    have hcnt : (w.take (a.val + 1)).bfzColorCount u.color ≤ w.bfzColorCount u.color :=
      bfzColorCount_le_of_prefix htake u.color
    rw [take_succ_eq_append_getElem a.isLt, bfzColorCount_append] at hcnt
    exact le_trans (Nat.add_le_add_left u.level_le _) hcnt⟩
  inj' u v h := by
    rw [BfzVertex.ext_iff] at h ⊢
    obtain ⟨hc, hl⟩ := h
    dsimp only at hc hl
    rw [hc] at hl
    exact ⟨hc, Nat.add_left_cancel hl⟩

/-- Embedding a factor vertex into `w` preserves its colour. -/
@[simp]
theorem color_bfzLetterVertexEmb (w : List (I ⊕ I)) (a : Fin w.length)
    (u : [w[a.val]].BfzVertex) :
    (w.bfzLetterVertexEmb a u).color = u.color := (rfl)

/-- Embedding a factor vertex into `w` shifts its level by the prefix colour count before `a`. -/
@[simp]
theorem level_bfzLetterVertexEmb (w : List (I ⊕ I)) (a : Fin w.length)
    (u : [w[a.val]].BfzVertex) :
    (w.bfzLetterVertexEmb a u).level = (w.take a).bfzColorCount u.color + u.level := (rfl)

/-- Adjacent elementary factors identify the right boundary of the left letter with the left
boundary of the right letter at every colour. -/
theorem bfzLetterVertexEmb_rightBoundary_eq_leftBoundary (w : List (I ⊕ I)) {a : ℕ}
    (ha : a + 1 < w.length) (i : I) :
    w.bfzLetterVertexEmb ⟨a, Nat.lt_of_succ_lt ha⟩ ([w[a]].bfzRightBoundary i) =
      w.bfzLetterVertexEmb ⟨a + 1, ha⟩ ([w[a + 1]].bfzLeftBoundary i) := by
  rw [BfzVertex.ext_iff]
  refine ⟨rfl, ?_⟩
  rw [level_bfzLetterVertexEmb, level_bfzLetterVertexEmb]
  simp only [color_bfzRightBoundary, level_bfzRightBoundary,
    color_bfzLeftBoundary, level_bfzLeftBoundary, add_zero]
  rw [take_succ_eq_append_getElem (Nat.lt_of_succ_lt ha), bfzColorCount_append]

/-- A factor vertex maps to a word vertex exactly when their colours agree and adding the
prefix colour count before the factor to its level gives the word vertex's level. -/
theorem bfzLetterVertexEmb_eq_iff (w : List (I ⊕ I)) (a : Fin w.length)
    (x : [w[a]].BfzVertex) (u : w.BfzVertex) :
    w.bfzLetterVertexEmb a x = u ↔
      x.color = u.color ∧ (w.take a).bfzColorCount u.color + x.level = u.level := by
  rw [BfzVertex.ext_iff]
  simp only [color_bfzLetterVertexEmb, level_bfzLetterVertexEmb]
  constructor
  · rintro ⟨hc, hl⟩; exact ⟨hc, by rw [← hc]; exact hl⟩
  · rintro ⟨hc, hl⟩; exact ⟨hc, by rw [hc]; exact hl⟩

/-- The elementary factor at `a` covers the levels between the prefix colour counts
immediately before and after that letter, including both endpoints. -/
theorem mem_range_bfzLetterVertexEmb_iff (w : List (I ⊕ I)) (a : Fin w.length)
    (u : w.BfzVertex) :
    u ∈ Set.range (w.bfzLetterVertexEmb a) ↔
      (w.take a).bfzColorCount u.color ≤ u.level ∧
        u.level ≤ (w.take (a.val + 1)).bfzColorCount u.color := by
  have hcount : (w.take (a.val + 1)).bfzColorCount u.color =
      (w.take a).bfzColorCount u.color + [w[a.val]].bfzColorCount u.color := by
    rw [take_succ_eq_append_getElem a.isLt, bfzColorCount_append]
  rw [hcount]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hc, hl⟩ := (bfzLetterVertexEmb_eq_iff w a x u).1 hx
    have hle := x.level_le
    rw [hc] at hle
    omega
  · rintro ⟨hlo, hhi⟩
    refine ⟨⟨u.color, u.level - (w.take a).bfzColorCount u.color, by omega⟩, ?_⟩
    exact (bfzLetterVertexEmb_eq_iff w a _ u).2 ⟨rfl, Nat.add_sub_of_le hlo⟩

private theorem ofPrefix_take_getElem_wordPrefix_length (w : List (I ⊕ I)) (a : Fin w.length) :
    (BfzVertex.ofPrefix (w.take a) w[a]
      ((take_succ_eq_append_getElem a.isLt).symm ▸ take_prefix (a.val + 1) w)).wordPrefix.length =
      a.val + 1 := by
  rw [BfzVertex.wordPrefix_ofPrefix, length_append, length_singleton, length_take,
    Nat.min_eq_left a.isLt.le]

private theorem eq_ofPrefix_of_wordPrefix_length_eq (w : List (I ⊕ I)) {u : w.BfzVertex}
    (hu : 0 < u.level) {a : Fin w.length} (hlen : u.wordPrefix.length = a.val + 1) :
    u = BfzVertex.ofPrefix (w.take a) w[a]
      ((take_succ_eq_append_getElem a.isLt).symm ▸ take_prefix (a.val + 1) w) :=
  BfzVertex.eq_of_wordPrefix_length_eq hu
    (hlen.trans (ofPrefix_take_getElem_wordPrefix_length w a).symm)

/-- The level-`1` vertex of the `a`-th elementary factor maps to the positive-level vertex of `w`
whose prefix ends at index `a`. -/
theorem bfzLetterVertexEmb_level_one_eq_iff (w : List (I ⊕ I)) (a : Fin w.length)
    (x : [w[a]].BfzVertex) (hx : x.color = Sum.elim id id w[a] ∧ x.level = 1) (u : w.BfzVertex) :
    w.bfzLetterVertexEmb a x = u ↔ 0 < u.level ∧ u.wordPrefix.length = a.val + 1 := by
  have hp : w.take a ++ [w[a]] <+: w :=
    (take_succ_eq_append_getElem a.isLt).symm ▸ take_prefix (a.val + 1) w
  let v := BfzVertex.ofPrefix (w.take a) w[a] hp
  have hvx : w.bfzLetterVertexEmb a x = v := by
    rw [BfzVertex.ext_iff]
    simp only [color_bfzLetterVertexEmb, level_bfzLetterVertexEmb, hx.1, hx.2, v,
      BfzVertex.color_ofPrefix, BfzVertex.level_ofPrefix, and_self]
  rw [hvx]
  constructor
  · rintro rfl
    exact ⟨by simp [v], ofPrefix_take_getElem_wordPrefix_length w a⟩
  · rintro ⟨hu, hlen⟩
    exact (eq_ofPrefix_of_wordPrefix_length_eq w hu hlen).symm

/-- The level-`0` vertex of colour `w[a]` in the `a`-th elementary factor maps to the vertex of
`w` whose successor has prefix ending at index `a`. -/
theorem bfzLetterVertexEmb_level_zero_of_color_eq_iff (w : List (I ⊕ I)) (a : Fin w.length)
    (x : [w[a]].BfzVertex) (hx : x.color = Sum.elim id id w[a] ∧ x.level = 0) (u : w.BfzVertex) :
    w.bfzLetterVertexEmb a x = u ↔ u.successorPrefixLength = WithTop.some (a.val + 1) := by
  have hp : w.take a ++ [w[a]] <+: w :=
    (take_succ_eq_append_getElem a.isLt).symm ▸ take_prefix (a.val + 1) w
  let v := BfzVertex.ofPrefix (w.take a) w[a] hp
  have hlen : v.wordPrefix.length = a.val + 1 := ofPrefix_take_getElem_wordPrefix_length w a
  constructor
  · intro heq
    rw [bfzLetterVertexEmb_eq_iff, hx.1, hx.2, add_zero] at heq
    have hsucc : u.successor = some v := BfzVertex.successor_eq_some_iff.mpr
      ⟨by rw [BfzVertex.color_ofPrefix, heq.1],
       by rw [BfzVertex.level_ofPrefix, heq.1, heq.2]⟩
    rw [BfzVertex.successorPrefixLength_of_successor_eq_some hsucc, hlen]
  · intro hsp
    cases hs : u.successor with
    | none =>
      have htop : u.successorPrefixLength = ⊤ :=
        (u.successorPrefixLength_eq_top_iff).2 ((u.successor_eq_none_iff).1 hs)
      rw [htop] at hsp
      exact False.elim (WithTop.top_ne_coe hsp)
    | some u' =>
      rw [BfzVertex.successorPrefixLength_of_successor_eq_some hs] at hsp
      have hsp' : u'.wordPrefix.length = a.val + 1 := WithTop.coe_inj.mp hsp
      have hu' : u' = v := BfzVertex.eq_of_wordPrefix_length_eq
        (BfzVertex.level_pos_of_successor_eq_some hs)
        (hsp'.trans hlen.symm)
      subst u'
      obtain ⟨hc, hl⟩ := BfzVertex.successor_eq_some_iff.mp hs
      rw [bfzLetterVertexEmb_eq_iff, hx.1, hx.2, add_zero]
      simp only [v, BfzVertex.color_ofPrefix, BfzVertex.level_ofPrefix] at hc hl
      refine ⟨hc.symm, ?_⟩
      rw [hc]
      omega

/-- A positive-level vertex whose prefix ends at index `a` is the image of the right boundary
of the letter at `a` in that letter's colour. -/
theorem mem_range_bfzLetterVertexEmb_of_wordPrefix_length_eq (w : List (I ⊕ I))
    (a : Fin w.length) {v : w.BfzVertex} (hv : 0 < v.level)
    (h : v.wordPrefix.length = a.val + 1) :
    v ∈ Set.range (w.bfzLetterVertexEmb a) := by
  refine ⟨[w[a]].bfzRightBoundary (Sum.elim id id w[a]), ?_⟩
  exact (bfzLetterVertexEmb_level_one_eq_iff w a _ (by simp) v).2 ⟨hv, h⟩

/-- A vertex whose successor's prefix ends at index `a` is the image of the left boundary
of the letter at `a` in that letter's colour. -/
theorem mem_range_bfzLetterVertexEmb_of_successor_eq_some (w : List (I ⊕ I))
    (a : Fin w.length) {v v' : w.BfzVertex} (hs : v.successor = some v')
    (h : v'.wordPrefix.length = a.val + 1) :
    v ∈ Set.range (w.bfzLetterVertexEmb a) := by
  refine ⟨[w[a]].bfzLeftBoundary (Sum.elim id id w[a]), ?_⟩
  apply (bfzLetterVertexEmb_level_zero_of_color_eq_iff w a _ (by simp) v).2
  rw [BfzVertex.successorPrefixLength_of_successor_eq_some hs, h]

private theorem bfzLetterVertexEmb_of_color_ne_mp (w : List (I ⊕ I)) (a : Fin w.length)
    {u : w.BfzVertex} (hu : u.color ≠ Sum.elim id id w[a])
    (hp : w.take (a.val + 1) <+: w) (hlen : (w.take (a.val + 1)).length = a.val + 1)
    (hcnt : (w.take (a.val + 1)).bfzColorCount u.color = u.level) :
    u.wordPrefix.length < a.val + 1 ∧
      WithTop.some (a.val + 1) < u.successorPrefixLength := by
  have hle_len : u.wordPrefix.length ≤ a.val + 1 :=
    ((u.wordPrefix_isPrefix_iff hp).mpr hcnt.ge).length_le.trans_eq hlen
  have hu1 : u.wordPrefix.length < a.val + 1 := by
    refine lt_of_le_of_ne hle_len fun heq ↦ ?_
    have hpos := (u.wordPrefix_length_pos_iff).1 (heq.symm ▸ Nat.succ_pos a.val)
    exact hu (u.color_of_wordPrefix_length_eq hpos heq)
  refine ⟨hu1, ?_⟩
  cases hs : u.successor with
  | none =>
    rw [(u.successorPrefixLength_eq_top_iff).2 ((u.successor_eq_none_iff).1 hs)]
    exact WithTop.coe_lt_top _
  | some u' =>
    rw [BfzVertex.successorPrefixLength_of_successor_eq_some hs, WithTop.coe_lt_coe]
    obtain ⟨hc, hl⟩ := BfzVertex.successor_eq_some_iff.mp hs
    by_contra! hle
    have hc' := bfzColorCount_le_of_prefix
      (prefix_of_prefix_length_le u'.wordPrefix_isPrefix hp (hle.trans_eq hlen.symm)) u.color
    rw [hc, u'.bfzColorCount_wordPrefix, ← hc, hcnt] at hc'
    omega

/-- A vertex `u` of colour distinct from `w[a]` lies in the range of the `a`-th elementary
embedding iff index `a` falls strictly between the prefix of `u` and the prefix of its
successor. -/
theorem bfzLetterVertexEmb_of_color_ne_iff (w : List (I ⊕ I)) (a : Fin w.length)
    {u : w.BfzVertex} (hu : u.color ≠ Sum.elim id id w[a]) :
    (∃ x : [w[a]].BfzVertex, w.bfzLetterVertexEmb a x = u) ↔
      u.wordPrefix.length < a.val + 1 ∧
        WithTop.some (a.val + 1) < u.successorPrefixLength := by
  have htake : (w.take (a.val + 1)).bfzColorCount u.color = (w.take a).bfzColorCount u.color := by
    have hne := Ne.symm hu
    rw [Fin.getElem_fin] at hne
    rw [take_succ_eq_append_getElem a.isLt, bfzColorCount_append]
    simp [hne]
  have hp : w.take (a.val + 1) <+: w := take_prefix _ _
  have hlen : (w.take (a.val + 1)).length = a.val + 1 := by
    rw [length_take, Nat.min_eq_left a.isLt]
  have hrange := mem_range_bfzLetterVertexEmb_iff w a u
  rw [htake, ← le_antisymm_iff] at hrange
  rw [← Set.mem_range, hrange, ← htake]
  refine ⟨bfzLetterVertexEmb_of_color_ne_mp w a hu hp hlen, ?_⟩
  rintro ⟨hlt, hgt⟩
  have hle1 : u.level ≤ (w.take a).bfzColorCount u.color := by
    rw [← htake]
    exact (u.wordPrefix_isPrefix_iff hp).mp
      (prefix_of_prefix_length_le u.wordPrefix_isPrefix hp (hlen.symm ▸ hlt.le))
  have hge1 : (w.take a).bfzColorCount u.color ≤ u.level := by
    cases hs : u.successor with
    | none =>
      rw [(BfzVertex.successor_eq_none_iff u).mp hs]
      exact bfzColorCount_le_of_prefix (take_prefix _ _) _
    | some u' =>
      rw [BfzVertex.successorPrefixLength_of_successor_eq_some hs, WithTop.coe_lt_coe] at hgt
      obtain ⟨hc, hl⟩ := BfzVertex.successor_eq_some_iff.mp hs
      by_contra! hlt'
      have hsub := (u'.wordPrefix_isPrefix_iff hp).mpr (by rw [← hc, htake]; omega)
      have := hsub.length_le
      rw [hlen] at this
      omega
  exact htake.trans (le_antisymm hge1 hle1)

/-! ### Amalgamated all-frozen word quiver -/

/-- The all-frozen weighted ice quiver obtained by amalgamating the elementary quivers `J_∘(w[a])`
along `w` in word order, identifying successive boundary vertices of each colour. -/
noncomputable def bfzFrozenQuiver (w : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hAs : ∀ i j, s i * A j i = s j * A i j) :
    WeightedIceQuiver (WeightedIceQuiver.amalgamateRow
      (fun _ : Fin w.length ↦ (Function.Embedding.ofIsEmpty : Empty ↪ _))
      w.bfzLetterVertexEmb (fun _ _ _ k ↦ k.elim)) :=
  WeightedIceQuiver.amalgamate
    (fun _ : Fin w.length ↦ (Function.Embedding.ofIsEmpty : Empty ↪ _))
    w.bfzLetterVertexEmb (fun _ _ _ k ↦ k.elim)
    (fun a ↦ A.bfzElementaryQuiver s hs hAs w[a])
    (fun v ↦ s v.color) (fun v ↦ hs v.color)
    (fun _ _ ↦ by rw [Matrix.weight_bfzElementaryQuiver]; rfl)

/-- Each vertex of the all-frozen BFZ quiver inherits the weight of its colour. -/
@[simp]
theorem weight_bfzFrozenQuiver (w : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hAs : ∀ i j, s i * A j i = s j * A i j) :
    (w.bfzFrozenQuiver A s hs hAs).weight = fun v ↦ s v.color :=
  WeightedIceQuiver.weight_amalgamate _ _ _ _ _ _ _

/-- The all-frozen BFZ quiver's full matrix sums the elementary matrices extended by zero
along the letter vertex embeddings. -/
theorem fullMatrix_bfzFrozenQuiver (w : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hAs : ∀ i j, s i * A j i = s j * A i j) :
    (w.bfzFrozenQuiver A s hs hAs).fullMatrix =
      ∑ a : Fin w.length,
        (A.bfzElementaryFullMatrix w[a]).extendByZero
          (w.bfzLetterVertexEmb a) (w.bfzLetterVertexEmb a) := by
  simp only [bfzFrozenQuiver, WeightedIceQuiver.fullMatrix_amalgamate,
    Matrix.fullMatrix_bfzElementaryQuiver]

end List
