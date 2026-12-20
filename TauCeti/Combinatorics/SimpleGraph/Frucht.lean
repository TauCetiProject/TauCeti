/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Card
import Mathlib.Tactic.DeriveFintype

/-!
# Frucht's theorem

Every finite group is the automorphism group of a finite cubic graph in the same universe.

## Construction

Given a group `Γ` and a family `s : Fin m → Γ`, we build a 3-regular graph on `(20 + 10m)|Γ|`
vertices. Each group element `g : Γ` owns a chain of `L = 6 + 3m` triangles
`T₀(g), …, T_{L-1}(g)` with vertices `a, b, c` linked by `b_i(g) ~ a_{i+1}(g)`, an anchor edge
`a₀(g) ~ c₂(g)`, two auxiliary vertices `z₁(g)` (adjacent to `c₀(g), c₃(g), b_{L-1}(g)`)
and `z₂(g)` (adjacent to `c₁(g), c₄(g), c_{L-1}(g)`), and `m` connector vertices `w_k(g)`
(adjacent to `c_{5+3k}(g)`, `c_{6+3k}(g)`, and `c_{7+3k}(g * s k)`).

Every vertex has degree `3`, and the only triangles are the blocks `T_i(g)`. Because `T₂(g)` is
the unique triangle whose external neighbours all lie in triangles, and its neighbour `T₃(g)` is
adjacent to neither `T₀(g)` nor `T₁(g)`, any automorphism maps each block `g` rigidly to `f g`
along the chain, sending `z₁(g)`, `z₂(g)`, `w_k(g)` to `z₁(f g)`, `z₂(f g)`, `w_k(f g)` and
forcing `f (g * s k) = f g * s k`. When `s` is surjective, `f g = f 1 * g`, so the automorphism
group is isomorphic to `Γ` via left multiplication.

## Main results

* `TauCeti.exists_cubic_aut_mulEquiv`: every finite group is the automorphism group of a
  finite cubic graph in the same universe.
* `TauCeti.exists_aut_mulEquiv`: every finite group is the automorphism group of a finite
  simple graph in the same universe.

## References

* R. Frucht, *Graphs of degree three with a given abstract group*, Canad. J. Math. 1 (1949),
  365–378.
* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press (1993), p. 117.
* P. J. Cameron, *Automorphisms of graphs*, in L. W. Beineke, R. J. Wilson (eds.),
  *Topics in Algebraic Graph Theory*, Cambridge University Press (2004), Theorem 5.1, p. 142.
-/

universe u

namespace TauCeti

open SimpleGraph

namespace Frucht

/-- Position of a vertex inside a triangle block `T_i(g)`. -/
inductive TriPos : Type
  | a | b | c
  deriving DecidableEq, Fintype

/-- Cyclic successor on `TriPos`. -/
def TriPos.next : TriPos → TriPos
  | .a => .b
  | .b => .c
  | .c => .a

/-- Cyclic predecessor on `TriPos`. -/
def TriPos.prev : TriPos → TriPos
  | .a => .c
  | .b => .a
  | .c => .b

lemma TriPos.next_ne (p : TriPos) : p.next ≠ p := by cases p <;> decide

lemma TriPos.prev_ne (p : TriPos) : p.prev ≠ p := by cases p <;> decide

lemma TriPos.next_ne_prev (p : TriPos) : p.next ≠ p.prev := by cases p <;> decide

lemma TriPos.ne_iff (p q : TriPos) : q ≠ p ↔ q = p.next ∨ q = p.prev := by
  cases p <;> cases q <;> decide

lemma TriPos.exists_ne_ne {p q : TriPos} (hpq : p ≠ q) :
    ∃ r : TriPos, r ≠ p ∧ r ≠ q := by
  cases p <;> cases q <;> first
    | exact (hpq rfl).elim
    | exact ⟨.a, by decide, by decide⟩
    | exact ⟨.b, by decide, by decide⟩
    | exact ⟨.c, by decide, by decide⟩

lemma TriPos.eq_of_ne_of_ne {p q r x : TriPos} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hxp : x ≠ p) (hxq : x ≠ q) : x = r := by
  cases p <;> cases q <;> cases r <;> cases x <;> simp_all

/-- Vertices of the cubic Frucht graph for a group `Γ` and `m` indexed elements. -/
inductive Vert (Γ : Type u) (m : ℕ) : Type u
  | tri (i : Fin (6 + 3 * m)) (p : TriPos) (g : Γ)
  | z1 (g : Γ)
  | z2 (g : Γ)
  | w (k : Fin m) (g : Γ)
  deriving DecidableEq, Fintype

/-- Whether a vertex lies in one of the triangle blocks `T_i(g)`. -/
def Vert.isTri {Γ : Type u} {m : ℕ} : Vert Γ m → Prop
  | .tri _ _ _ => True
  | _ => False

@[simp] lemma Vert.isTri_tri {Γ : Type u} {m : ℕ} (i : Fin (6 + 3 * m)) (p : TriPos) (g : Γ) :
    (Vert.tri i p g).isTri := trivial

@[simp] lemma Vert.not_isTri_z1 {Γ : Type u} {m : ℕ} (g : Γ) :
    ¬ (Vert.z1 g : Vert Γ m).isTri := id

@[simp] lemma Vert.not_isTri_z2 {Γ : Type u} {m : ℕ} (g : Γ) :
    ¬ (Vert.z2 g : Vert Γ m).isTri := id

@[simp] lemma Vert.not_isTri_w {Γ : Type u} {m : ℕ} (k : Fin m) (g : Γ) :
    ¬ (Vert.w k g).isTri := id

/-- The group element attached to a vertex. -/
def Vert.grp {Γ : Type u} {m : ℕ} : Vert Γ m → Γ
  | .tri _ _ g => g
  | .z1 g => g
  | .z2 g => g
  | .w _ g => g

section Graph
variable {Γ : Type u} [Group Γ] {m : ℕ} (s : Fin m → Γ)

/-- The unique external neighbour of a triangle vertex `tri i p g`. -/
def extNbr (i : Fin (6 + 3 * m)) (p : TriPos) (g : Γ) : Vert Γ m :=
  match p with
  | .a =>
    match i with
    | ⟨0, _⟩ => .tri ⟨2, by omega⟩ .c g
    | ⟨n + 1, h⟩ => .tri ⟨n, by omega⟩ .b g
  | .b =>
    if h : i.val + 1 < 6 + 3 * m then .tri ⟨i.val + 1, h⟩ .a g
    else .z1 g
  | .c =>
    match i with
    | ⟨0, _⟩ => .z1 g
    | ⟨1, _⟩ => .z2 g
    | ⟨2, _⟩ => .tri ⟨0, by omega⟩ .a g
    | ⟨3, _⟩ => .z1 g
    | ⟨4, _⟩ => .z2 g
    | ⟨n + 5, h⟩ =>
      if _ : n = 3 * m then .z2 g
      else
        let k : Fin m := ⟨n / 3, by omega⟩
        if n % 3 = 2 then .w k (g * (s k)⁻¹)
        else .w k g

lemma extNbr_zero_a (g : Γ) :
    extNbr s ⟨0, by omega⟩ .a g = .tri ⟨2, by omega⟩ .c g := rfl

lemma extNbr_zero_b (g : Γ) :
    extNbr s ⟨0, by omega⟩ .b g = .tri ⟨1, by omega⟩ .a g := by
  simp [extNbr, show 0 + 1 < 6 + 3 * m by omega]

lemma extNbr_zero_c (g : Γ) : extNbr s ⟨0, by omega⟩ .c g = .z1 g := rfl

lemma extNbr_one_a (g : Γ) :
    extNbr s ⟨1, by omega⟩ .a g = .tri ⟨0, by omega⟩ .b g := rfl

lemma extNbr_one_b (g : Γ) :
    extNbr s ⟨1, by omega⟩ .b g = .tri ⟨2, by omega⟩ .a g := by
  simp [extNbr, show 1 + 1 < 6 + 3 * m by omega]

lemma extNbr_one_c (g : Γ) : extNbr s ⟨1, by omega⟩ .c g = .z2 g := rfl

lemma extNbr_two_a (g : Γ) :
    extNbr s ⟨2, by omega⟩ .a g = .tri ⟨1, by omega⟩ .b g := rfl

lemma extNbr_two_b (g : Γ) :
    extNbr s ⟨2, by omega⟩ .b g = .tri ⟨3, by omega⟩ .a g := by
  simp [extNbr, show 2 + 1 < 6 + 3 * m by omega]

lemma extNbr_two_c (g : Γ) :
    extNbr s ⟨2, by omega⟩ .c g = .tri ⟨0, by omega⟩ .a g := rfl

lemma extNbr_three_b (g : Γ) :
    extNbr s ⟨3, by omega⟩ .b g = .tri ⟨4, by omega⟩ .a g := by
  simp [extNbr, show 3 + 1 < 6 + 3 * m by omega]

lemma extNbr_three_c (g : Γ) : extNbr s ⟨3, by omega⟩ .c g = .z1 g := rfl

lemma extNbr_four_c (g : Γ) : extNbr s ⟨4, by omega⟩ .c g = .z2 g := rfl

lemma extNbr_last_b (g : Γ) :
    extNbr s ⟨5 + 3 * m, by omega⟩ .b g = .z1 g := by
  simp [extNbr, show ¬ (5 + 3 * m + 1 < 6 + 3 * m) by omega]

lemma extNbr_last_c (g : Γ) :
    extNbr s ⟨5 + 3 * m, by omega⟩ .c g = .z2 g := by
  have h : (⟨5 + 3 * m, by omega⟩ : Fin (6 + 3 * m)) = ⟨3 * m + 5, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [h]; simp [extNbr]

lemma extNbr_lt_b (n : ℕ) (h : n + 1 < 6 + 3 * m) (g : Γ) :
    extNbr s ⟨n, by omega⟩ .b g = .tri ⟨n + 1, h⟩ .a g := by
  simp [extNbr, h]

lemma extNbr_eq_tri_symm {i j : Fin (6 + 3 * m)} {p q : TriPos} {g h : Γ}
    (heq : extNbr s i p g = .tri j q h) : extNbr s j q h = .tri i p g := by
  rcases i with ⟨n, hn⟩
  cases p
  · cases n with
    | zero => cases heq; exact extNbr_two_c s g
    | succ k => cases heq; exact extNbr_lt_b s k hn g
  · dsimp only [extNbr] at heq
    split_ifs at heq with hlt
    cases heq; rfl
  · match n, hn, heq with
    | 0, _, heq => cases heq
    | 1, _, heq => cases heq
    | 2, _, heq => cases heq; exact extNbr_zero_a s g
    | 3, _, heq => cases heq
    | 4, _, heq => cases heq
    | k + 5, _, heq =>
      dsimp only [extNbr] at heq
      split_ifs at heq

lemma extNbr_ne_same_tri {i j : Fin (6 + 3 * m)} {p q : TriPos} {g h : Γ}
    (heq : extNbr s i p g = .tri j q h) : i ≠ j := by
  intro hij; subst hij
  rcases i with ⟨n, hn⟩
  cases p
  · cases n with
    | zero => simp only [extNbr, Vert.tri.injEq, Fin.ext_iff] at heq; omega
    | succ k => simp only [extNbr, Vert.tri.injEq, Fin.ext_iff] at heq; omega
  · dsimp only [extNbr] at heq
    split_ifs at heq with hlt
    simp only [Vert.tri.injEq, Fin.ext_iff] at heq; omega
  · match n, hn, heq with
    | 0, _, heq => cases heq
    | 1, _, heq => cases heq
    | 2, _, heq => simp only [extNbr, Vert.tri.injEq, Fin.ext_iff] at heq; omega
    | 3, _, heq => cases heq
    | 4, _, heq => cases heq
    | k + 5, _, heq =>
      dsimp only [extNbr] at heq
      split_ifs at heq

/-- Adjacency relation of the cubic Frucht graph. -/
def fruchtAdj (u v : Vert Γ m) : Prop :=
  (∃ i p q g, u = .tri i p g ∧ v = .tri i q g ∧ p ≠ q) ∨
  (∃ i p g, u = .tri i p g ∧ v = extNbr s i p g) ∨
  (∃ i p g, v = .tri i p g ∧ u = extNbr s i p g)

/-- The cubic Frucht graph associated to `s : Fin m → Γ`. -/
def fruchtGraph : SimpleGraph (Vert Γ m) where
  Adj := fruchtAdj s
  symm := ⟨fun _ _ h => by
    rcases h with
      (⟨i, p, q, g, rfl, rfl, hpq⟩ | ⟨i, p, g, rfl, rfl⟩ | ⟨i, p, g, rfl, rfl⟩)
    · exact Or.inl ⟨i, q, p, g, rfl, rfl, hpq.symm⟩
    · exact Or.inr (Or.inr ⟨i, p, g, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨i, p, g, rfl, rfl⟩)⟩
  loopless := ⟨fun _ h => by
    rcases h with
      (⟨i, p, q, g, rfl, h, hpq⟩ | ⟨i, p, g, rfl, h⟩ | ⟨i, p, g, rfl, h⟩)
    · cases h; exact hpq rfl
    · exact extNbr_ne_same_tri s h.symm rfl
    · exact extNbr_ne_same_tri s h.symm rfl⟩

lemma adj_tri_iff (i : Fin (6 + 3 * m)) (p : TriPos) (g : Γ) (v : Vert Γ m) :
    (fruchtGraph s).Adj (.tri i p g) v ↔
      (∃ q, q ≠ p ∧ v = .tri i q g) ∨ v = extNbr s i p g := by
  constructor
  · intro h
    rcases h with
      (⟨i', p', q', g', h1, rfl, hpq⟩ | ⟨i', p', g', h1, rfl⟩ | ⟨j, q, h, rfl, heq⟩)
    · cases h1; exact Or.inl ⟨q', hpq.symm, rfl⟩
    · cases h1; exact Or.inr rfl
    · exact Or.inr (extNbr_eq_tri_symm s heq.symm).symm
  · rintro (⟨q, hqp, rfl⟩ | rfl)
    · exact Or.inl ⟨i, p, q, g, rfl, rfl, hqp.symm⟩
    · exact Or.inr (Or.inl ⟨i, p, g, rfl, rfl⟩)

lemma extNbr_eq_z1_iff (i : Fin (6 + 3 * m)) (p : TriPos) (h g : Γ) :
    extNbr s i p h = .z1 g ↔
      h = g ∧ ((i.val = 0 ∧ p = .c) ∨ (i.val = 3 ∧ p = .c) ∨
        (i.val = 5 + 3 * m ∧ p = .b)) := by
  rcases i with ⟨n, hn⟩
  cases p
  · cases n <;> simp [extNbr]
  · dsimp only [extNbr]
    split_ifs with hlt
    · constructor
      · intro heq; cases heq
      · rintro ⟨_, ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨hi, _⟩⟩
        · cases hc
        · cases hc
        · omega
    · constructor
      · rintro ⟨⟩; exact ⟨rfl, Or.inr (Or.inr ⟨by omega, rfl⟩)⟩
      · rintro ⟨rfl, _⟩; rfl
  · match n, hn with
    | 0, _ => simp [extNbr]
    | 1, _ => simp [extNbr]
    | 2, _ => simp [extNbr]
    | 3, _ => simp [extNbr]
    | 4, _ => simp [extNbr]
    | k + 5, _ =>
      dsimp only [extNbr]
      split_ifs <;> simp

lemma adj_z1_iff (g : Γ) (v : Vert Γ m) :
    (fruchtGraph s).Adj (.z1 g) v ↔
      v = .tri ⟨0, by omega⟩ .c g ∨
      v = .tri ⟨3, by omega⟩ .c g ∨
      v = .tri ⟨5 + 3 * m, by omega⟩ .b g := by
  constructor
  · rintro (⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨i, p, h, rfl, heq⟩)
    · cases h
    · cases h
    · have heq' := (extNbr_eq_z1_iff s i p h g).1 heq.symm
      rcases heq' with ⟨rfl, ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩⟩
      · exact Or.inl (by simp [Fin.ext_iff, hi])
      · exact Or.inr (Or.inl (by simp [Fin.ext_iff, hi]))
      · exact Or.inr (Or.inr (by simp [Fin.ext_iff, hi]))
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (Or.inr ⟨⟨0, by omega⟩, .c, g, rfl, (extNbr_zero_c s g).symm⟩)
    · exact Or.inr (Or.inr ⟨⟨3, by omega⟩, .c, g, rfl, (extNbr_three_c s g).symm⟩)
    · exact Or.inr (Or.inr ⟨⟨5 + 3 * m, by omega⟩, .b, g, rfl, (extNbr_last_b s g).symm⟩)

lemma extNbr_eq_z2_iff (i : Fin (6 + 3 * m)) (p : TriPos) (h g : Γ) :
    extNbr s i p h = .z2 g ↔
      h = g ∧ p = .c ∧ (i.val = 1 ∨ i.val = 4 ∨ i.val = 5 + 3 * m) := by
  rcases i with ⟨n, hn⟩
  cases p
  · cases n <;> simp [extNbr]
  · dsimp only [extNbr]; split_ifs <;> simp
  · match n, hn with
    | 0, _ => simp [extNbr]; omega
    | 1, _ => simp [extNbr]
    | 2, _ => simp [extNbr]; omega
    | 3, _ => simp [extNbr]; omega
    | 4, _ => simp [extNbr]
    | k + 5, hn =>
      dsimp only [extNbr]
      split_ifs with hk
      · constructor
        · rintro ⟨⟩; exact ⟨rfl, rfl, Or.inr (Or.inr (by omega))⟩
        · rintro ⟨rfl, _, _⟩; rfl
      · exact ⟨False.elim, fun ⟨_, _, hi⟩ => by rcases hi with hi | hi | hi <;> omega⟩
      · exact ⟨False.elim, fun ⟨_, _, hi⟩ => by rcases hi with hi | hi | hi <;> omega⟩

lemma adj_z2_iff (g : Γ) (v : Vert Γ m) :
    (fruchtGraph s).Adj (.z2 g) v ↔
      v = .tri ⟨1, by omega⟩ .c g ∨
      v = .tri ⟨4, by omega⟩ .c g ∨
      v = .tri ⟨5 + 3 * m, by omega⟩ .c g := by
  constructor
  · rintro (⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨i, p, h, rfl, heq⟩)
    · cases h
    · cases h
    · have heq' := (extNbr_eq_z2_iff s i p h g).1 heq.symm
      rcases heq' with ⟨rfl, rfl, hi | hi | hi⟩
      · exact Or.inl (by simp [Fin.ext_iff, hi])
      · exact Or.inr (Or.inl (by simp [Fin.ext_iff, hi]))
      · exact Or.inr (Or.inr (by simp [Fin.ext_iff, hi]))
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (Or.inr ⟨⟨1, by omega⟩, .c, g, rfl, (extNbr_one_c s g).symm⟩)
    · exact Or.inr (Or.inr ⟨⟨4, by omega⟩, .c, g, rfl, (extNbr_four_c s g).symm⟩)
    · exact Or.inr (Or.inr ⟨⟨5 + 3 * m, by omega⟩, .c, g, rfl, (extNbr_last_c s g).symm⟩)

lemma extNbr_eq_w_iff (i : Fin (6 + 3 * m)) (p : TriPos) (h : Γ) (k : Fin m) (g : Γ) :
    extNbr s i p h = .w k g ↔
      p = .c ∧
      ((i.val = 5 + 3 * k.val ∧ h = g) ∨
       (i.val = 6 + 3 * k.val ∧ h = g) ∨
       (i.val = 7 + 3 * k.val ∧ h = g * s k)) := by
  rcases i with ⟨n, hn⟩
  cases p
  · cases n <;> simp [extNbr]
  · dsimp only [extNbr]; split_ifs <;> simp
  · match n, hn with
    | 0, _ => simp [extNbr]; omega
    | 1, _ => simp [extNbr]; omega
    | 2, _ => simp [extNbr]; omega
    | 3, _ => simp [extNbr]; omega
    | 4, _ => simp [extNbr]; omega
    | r + 5, hn =>
      dsimp only [extNbr]
      split_ifs with hr hmod
      · simp only [false_iff, not_and, not_or]
        intro _; exact ⟨fun h' => by omega, fun h' => by omega, fun h' => by omega⟩
      · simp only [Vert.w.injEq, Fin.ext_iff, true_and]
        constructor
        · rintro ⟨hk, rfl⟩
          have hk' : (⟨r / 3, by omega⟩ : Fin m) = k := Fin.ext hk
          exact Or.inr (Or.inr ⟨by omega, by rw [hk', inv_mul_cancel_right]⟩)
        · rintro (⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, rfl⟩)
          · omega
          · omega
          · have hk' : (⟨r / 3, by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
            exact ⟨by omega, by rw [hk', mul_inv_cancel_right]⟩
      · simp only [Vert.w.injEq, Fin.ext_iff, true_and]
        constructor
        · rintro ⟨hk, rfl⟩
          by_cases hm0 : r % 3 = 0
          · exact Or.inl ⟨by omega, rfl⟩
          · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
        · rintro (⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, _⟩)
          · exact ⟨by omega, rfl⟩
          · exact ⟨by omega, rfl⟩
          · omega

lemma adj_w_iff (k : Fin m) (g : Γ) (v : Vert Γ m) :
    (fruchtGraph s).Adj (.w k g) v ↔
      v = .tri ⟨5 + 3 * k.val, by omega⟩ .c g ∨
      v = .tri ⟨6 + 3 * k.val, by omega⟩ .c g ∨
      v = .tri ⟨7 + 3 * k.val, by omega⟩ .c (g * s k) := by
  constructor
  · rintro (⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨i, p, h, rfl, heq⟩)
    · cases h
    · cases h
    · have heq' := (extNbr_eq_w_iff s i p h k g).1 heq.symm
      rcases heq' with ⟨rfl, ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩⟩
      · exact Or.inl (by simp [Fin.ext_iff, hi])
      · exact Or.inr (Or.inl (by simp [Fin.ext_iff, hi]))
      · exact Or.inr (Or.inr (by simp [Fin.ext_iff, hi]))
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (Or.inr ⟨⟨5 + 3 * k.val, by omega⟩, .c, g, rfl,
        ((extNbr_eq_w_iff s ⟨5 + 3 * k.val, by omega⟩ .c g k g).2
          ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩).symm⟩)
    · exact Or.inr (Or.inr ⟨⟨6 + 3 * k.val, by omega⟩, .c, g, rfl,
        ((extNbr_eq_w_iff s ⟨6 + 3 * k.val, by omega⟩ .c g k g).2
          ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩).symm⟩)
    · exact Or.inr (Or.inr ⟨⟨7 + 3 * k.val, by omega⟩, .c, g * s k, rfl,
        ((extNbr_eq_w_iff s ⟨7 + 3 * k.val, by omega⟩ .c (g * s k) k g).2
          ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩).symm⟩)


lemma neighborSet_tri (i : Fin (6 + 3 * m)) (p : TriPos) (g : Γ) :
    (fruchtGraph s).neighborSet (.tri i p g) =
      {.tri i p.next g, .tri i p.prev g, extNbr s i p g} := by
  ext v
  simp only [mem_neighborSet, adj_tri_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨q, hq, rfl⟩ | rfl)
    · rcases (TriPos.ne_iff p q).1 hq with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact Or.inl ⟨p.next, p.next_ne, rfl⟩
    · exact Or.inl ⟨p.prev, p.prev_ne, rfl⟩
    · exact Or.inr rfl

lemma ncard_neighborSet_tri (i : Fin (6 + 3 * m)) (p : TriPos) (g : Γ) :
    ((fruchtGraph s).neighborSet (.tri i p g)).ncard = 3 := by
  have hne : ∀ q, extNbr s i p g ≠ .tri i q g := fun q h => extNbr_ne_same_tri s h rfl
  exact Set.ncard_eq_three.2 ⟨.tri i p.next g, .tri i p.prev g, extNbr s i p g,
    by simp [p.next_ne_prev], (hne p.next).symm, (hne p.prev).symm,
    neighborSet_tri s i p g⟩

lemma fruchtGraph_ncard_neighborSet (v : Vert Γ m) :
    ((fruchtGraph s).neighborSet v).ncard = 3 := by
  cases v with
  | tri i p g => exact ncard_neighborSet_tri s i p g
  | z1 g =>
    have hset : (fruchtGraph s).neighborSet (.z1 g) =
        {.tri ⟨0, by omega⟩ .c g, .tri ⟨3, by omega⟩ .c g,
         .tri ⟨5 + 3 * m, by omega⟩ .b g} := by
      ext v; simp [mem_neighborSet, adj_z1_iff]
    exact Set.ncard_eq_three.2 ⟨_, _, _, by simp [Fin.ext_iff], by simp, by simp, hset⟩
  | z2 g =>
    have hset : (fruchtGraph s).neighborSet (.z2 g) =
        {.tri ⟨1, by omega⟩ .c g, .tri ⟨4, by omega⟩ .c g,
         .tri ⟨5 + 3 * m, by omega⟩ .c g} := by
      ext v; simp [mem_neighborSet, adj_z2_iff]
    exact Set.ncard_eq_three.2 ⟨_, _, _, by simp [Fin.ext_iff],
      by simp [Fin.ext_iff]; omega, by simp [Fin.ext_iff]; omega, hset⟩
  | w k g =>
    have hset : (fruchtGraph s).neighborSet (.w k g) =
        {.tri ⟨5 + 3 * k.val, by omega⟩ .c g, .tri ⟨6 + 3 * k.val, by omega⟩ .c g,
         .tri ⟨7 + 3 * k.val, by omega⟩ .c (g * s k)} := by
      ext v; simp [mem_neighborSet, adj_w_iff]
    exact Set.ncard_eq_three.2 ⟨_, _, _, by simp [Fin.ext_iff], by simp [Fin.ext_iff],
      by simp [Fin.ext_iff], hset⟩

lemma fruchtGraph_isRegularOfDegree [Fintype Γ] [DecidableRel (fruchtGraph s).Adj] :
    (fruchtGraph s).IsRegularOfDegree 3 := by
  intro v
  have h := fruchtGraph_ncard_neighborSet s v
  rwa [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    SimpleGraph.card_neighborSet_eq_degree] at h

/-- Left multiplication by `h : Γ` on `Vert Γ m`. -/
def mulLeft (h : Γ) : Vert Γ m → Vert Γ m
  | .tri i p g => .tri i p (h * g)
  | .z1 g => .z1 (h * g)
  | .z2 g => .z2 (h * g)
  | .w k g => .w k (h * g)

@[simp] lemma mulLeft_tri (h : Γ) (i : Fin (6 + 3 * m)) (p : TriPos) (g : Γ) :
    mulLeft h (.tri i p g) = .tri i p (h * g) := rfl

@[simp] lemma mulLeft_z1 (h g : Γ) :
    mulLeft h (.z1 g : Vert Γ m) = .z1 (h * g) := rfl

@[simp] lemma mulLeft_z2 (h g : Γ) :
    mulLeft h (.z2 g : Vert Γ m) = .z2 (h * g) := rfl

@[simp] lemma mulLeft_w (h : Γ) (k : Fin m) (g : Γ) :
    mulLeft h (.w k g) = .w k (h * g) := rfl

lemma mulLeft_inv_mulLeft (h : Γ) (u : Vert Γ m) : mulLeft h⁻¹ (mulLeft h u) = u := by
  cases u <;> simp

lemma mulLeft_injective (h : Γ) : Function.Injective (mulLeft h : Vert Γ m → Vert Γ m) :=
  Function.LeftInverse.injective (mulLeft_inv_mulLeft h)

lemma mulLeft_eq_tri_iff (h : Γ) (u : Vert Γ m) (i : Fin (6 + 3 * m)) (p : TriPos) (g : Γ) :
    mulLeft h u = .tri i p g ↔ u = .tri i p (h⁻¹ * g) := by
  constructor
  · intro heq
    have := congrArg (mulLeft h⁻¹) heq
    rw [mulLeft_inv_mulLeft] at this; exact this
  · rintro rfl; simp

lemma mulLeft_extNbr (h : Γ) (i : Fin (6 + 3 * m)) (p : TriPos) (g : Γ) :
    mulLeft h (extNbr s i p g) = extNbr s i p (h * g) := by
  rcases i with ⟨n, hn⟩
  cases p
  · cases n <;> rfl
  · dsimp only [extNbr]; split_ifs <;> rfl
  · match n, hn with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | r + 5, _ =>
      dsimp only [extNbr]; split_ifs <;> simp [mul_assoc]

/-- Left multiplication by `h : Γ` as an automorphism of `fruchtGraph s`. -/
def mulLeftIso (h : Γ) : fruchtGraph s ≃g fruchtGraph s where
  toFun := mulLeft h
  invFun := mulLeft h⁻¹
  left_inv := mulLeft_inv_mulLeft h
  right_inv := by rintro (_ | _ | _ | _) <;> simp
  map_rel_iff' := by
    intro u v
    dsimp only [Equiv.coe_fn_mk]
    constructor
    · rintro (⟨i, p, q, g, hu, hv, hpq⟩ | ⟨i, p, g, hu, hv⟩ | ⟨i, p, g, hv, hu⟩)
      · rw [mulLeft_eq_tri_iff] at hu hv
        exact Or.inl ⟨i, p, q, h⁻¹ * g, hu, hv, hpq⟩
      · rw [mulLeft_eq_tri_iff] at hu
        have hv' : v = extNbr s i p (h⁻¹ * g) :=
          mulLeft_injective h (by rw [mulLeft_extNbr, mul_inv_cancel_left]; exact hv)
        exact Or.inr (Or.inl ⟨i, p, h⁻¹ * g, hu, hv'⟩)
      · rw [mulLeft_eq_tri_iff] at hv
        have hu' : u = extNbr s i p (h⁻¹ * g) :=
          mulLeft_injective h (by rw [mulLeft_extNbr, mul_inv_cancel_left]; exact hu)
        exact Or.inr (Or.inr ⟨i, p, h⁻¹ * g, hv, hu'⟩)
    · rintro (⟨i, p, q, g, rfl, rfl, hpq⟩ | ⟨i, p, g, rfl, rfl⟩ | ⟨i, p, g, rfl, rfl⟩)
      · exact Or.inl ⟨i, p, q, h * g, rfl, rfl, hpq⟩
      · exact Or.inr (Or.inl ⟨i, p, h * g, rfl, mulLeft_extNbr s h i p g⟩)
      · exact Or.inr (Or.inr ⟨i, p, h * g, rfl, mulLeft_extNbr s h i p g⟩)

@[simp] lemma mulLeftIso_apply (h : Γ) (v : Vert Γ m) :
    mulLeftIso s h v = mulLeft h v := rfl

/-- The left regular action `Γ →* (fruchtGraph s ≃g fruchtGraph s)`. -/
def mulLeftHom : Γ →* (fruchtGraph s ≃g fruchtGraph s) where
  toFun := mulLeftIso s
  map_one' := by ext v; cases v <;> simp
  map_mul' h₁ h₂ := by ext v; cases v <;> simp [mul_assoc]

@[simp] lemma mulLeftHom_apply (h : Γ) (v : Vert Γ m) :
    mulLeftHom s h v = mulLeft h v := rfl

lemma mulLeftHom_injective : Function.Injective (mulLeftHom s) := by
  intro h₁ h₂ heq
  have h := congrArg (fun φ => φ (.z1 1)) heq
  simpa using h

lemma not_adj_of_extNbr_nonTri {i j : Fin (6 + 3 * m)} {p q : TriPos} {g h : Γ}
    (hij : i ≠ j) (he : ¬ (extNbr s i p g).isTri) :
    ¬ (fruchtGraph s).Adj (.tri i p g) (.tri j q h) := by
  rw [adj_tri_iff]
  rintro (⟨_, _, hveq⟩ | hveq)
  · simp only [Vert.tri.injEq] at hveq; exact hij hveq.1.symm
  · rw [← hveq] at he; simp at he

/-- A vertex whose neighbours all lie in three triangle blocks with pairwise distinct indices
and non-triangle external neighbours cannot lie in any triangle. -/
lemma not_exists_isNClique_three_of_tri_neighbors {v : Vert Γ m}
    {i₁ i₂ i₃ : Fin (6 + 3 * m)} {p₁ p₂ p₃ : TriPos} {g₁ g₂ g₃ : Γ}
    (hnbr : ∀ u, (fruchtGraph s).Adj v u →
      u = .tri i₁ p₁ g₁ ∨ u = .tri i₂ p₂ g₂ ∨ u = .tri i₃ p₃ g₃)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (he1 : ¬ (extNbr s i₁ p₁ g₁).isTri)
    (he2 : ¬ (extNbr s i₂ p₂ g₂).isTri)
    (he3 : ¬ (extNbr s i₃ p₃ g₃).isTri) :
    ¬ ∃ t, (fruchtGraph s).IsNClique 3 t ∧ v ∈ t := by
  classical
  rintro ⟨t, ht, hv⟩
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.1 ht
  have ⟨u, w, hvu, hvw, huw⟩ :
      ∃ u w, (fruchtGraph s).Adj v u ∧ (fruchtGraph s).Adj v w ∧ (fruchtGraph s).Adj u w := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨b, c, hab, hac, hbc⟩
    · exact ⟨a, c, hab.symm, hbc, hac⟩
    · exact ⟨a, b, hac.symm, hbc.symm, hab⟩
  have hne : u ≠ w := (fruchtGraph s).ne_of_adj huw
  rcases hnbr u hvu with rfl | rfl | rfl <;> rcases hnbr w hvw with rfl | rfl | rfl
  all_goals try exact (hne rfl).elim
  · exact not_adj_of_extNbr_nonTri s h12 he1 huw
  · exact not_adj_of_extNbr_nonTri s h13 he1 huw
  · exact not_adj_of_extNbr_nonTri s h12.symm he2 huw
  · exact not_adj_of_extNbr_nonTri s h23 he2 huw
  · exact not_adj_of_extNbr_nonTri s h13.symm he3 huw
  · exact not_adj_of_extNbr_nonTri s h23.symm he3 huw

lemma exists_isNClique_three_iff_isTri (v : Vert Γ m) :
    (∃ t, (fruchtGraph s).IsNClique 3 t ∧ v ∈ t) ↔ v.isTri := by
  constructor
  · intro htri
    cases v with
    | tri _ _ _ => simp
    | z1 g =>
      exact (not_exists_isNClique_three_of_tri_neighbors s (fun u hu => (adj_z1_iff s g u).1 hu)
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
        (by rw [extNbr_zero_c]; simp) (by rw [extNbr_three_c]; simp)
        (by rw [extNbr_last_b]; simp) htri).elim
    | z2 g =>
      exact (not_exists_isNClique_three_of_tri_neighbors s (fun u hu => (adj_z2_iff s g u).1 hu)
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
        (by rw [extNbr_one_c]; simp) (by rw [extNbr_four_c]; simp)
        (by rw [extNbr_last_c]; simp) htri).elim
    | w k g =>
      have hw5 : extNbr s ⟨5 + 3 * k.val, by omega⟩ .c g = .w k g :=
        (extNbr_eq_w_iff s _ _ _ _ _).2 ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
      have hw6 : extNbr s ⟨6 + 3 * k.val, by omega⟩ .c g = .w k g :=
        (extNbr_eq_w_iff s _ _ _ _ _).2 ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      have hw7 : extNbr s ⟨7 + 3 * k.val, by omega⟩ .c (g * s k) = .w k g :=
        (extNbr_eq_w_iff s _ _ _ _ _).2 ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      exact (not_exists_isNClique_three_of_tri_neighbors s (fun u hu => (adj_w_iff s k g u).1 hu)
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by rw [hw5]; simp) (by rw [hw6]; simp) (by rw [hw7]; simp) htri).elim
  · intro hv
    classical
    cases v with
    | tri i p g =>
      refine ⟨{.tri i p g, .tri i p.next g, .tri i p.prev g}, ?_, by simp⟩
      rw [is3Clique_triple_iff]
      exact ⟨Or.inl ⟨i, p, p.next, g, rfl, rfl, p.next_ne.symm⟩,
        Or.inl ⟨i, p, p.prev, g, rfl, rfl, p.prev_ne.symm⟩,
        Or.inl ⟨i, p.next, p.prev, g, rfl, rfl, p.next_ne_prev⟩⟩
    | z1 _ => simp at hv
    | z2 _ => simp at hv
    | w _ _ => simp at hv

lemma same_tri_of_common_neighbor {i j : Fin (6 + 3 * m)} {p q : TriPos} {g h : Γ}
    (hadj : (fruchtGraph s).Adj (.tri i p g) (.tri j q h))
    (hcom : ∃ t, (fruchtGraph s).Adj (.tri i p g) t ∧ (fruchtGraph s).Adj (.tri j q h) t) :
    i = j ∧ g = h := by
  rw [adj_tri_iff] at hadj
  rcases hadj with ⟨q', _, hveq⟩ | heq
  · cases hveq; exact ⟨rfl, rfl⟩
  · exfalso
    rcases hcom with ⟨t, h1, h2⟩
    rw [adj_tri_iff] at h1
    rcases h1 with ⟨r, hrp, rfl⟩ | rfl
    · rw [adj_tri_iff] at h2
      rcases h2 with ⟨r', _, hteq⟩ | hteq
      · cases hteq; exact extNbr_ne_same_tri s heq.symm rfl
      · have hback := extNbr_eq_tri_symm s heq.symm
        rw [hback] at hteq; cases hteq; exact hrp rfl
    · exact (fruchtGraph s).loopless.irrefl _ (heq ▸ h2)

/-- A vertex outside the triangles has at most one neighbour in each triangle block. -/
lemma eq_of_adj_tri_of_not_isTri {x : Vert Γ m} {i : Fin (6 + 3 * m)} {p r : TriPos} {g : Γ}
    (hx : ¬ x.isTri) (hp : (fruchtGraph s).Adj x (.tri i p g))
    (hr : (fruchtGraph s).Adj x (.tri i r g)) : p = r := by
  cases x with
  | tri => exact absurd trivial hx
  | z1 g' =>
    rw [adj_z1_iff] at hp hr
    rcases hp with hp | hp | hp <;> rcases hr with hr | hr | hr <;>
      simp only [Vert.tri.injEq, Fin.ext_iff] at hp hr <;>
      first
      | (obtain ⟨-, rfl, -⟩ := hp; obtain ⟨-, rfl, -⟩ := hr; rfl)
      | omega
  | z2 g' =>
    rw [adj_z2_iff] at hp hr
    rcases hp with hp | hp | hp <;> rcases hr with hr | hr | hr <;>
      simp only [Vert.tri.injEq, Fin.ext_iff] at hp hr <;>
      (obtain ⟨-, rfl, -⟩ := hp; obtain ⟨-, rfl, -⟩ := hr; rfl)
  | w k g' =>
    rw [adj_w_iff] at hp hr
    rcases hp with hp | hp | hp <;> rcases hr with hr | hr | hr <;>
      simp only [Vert.tri.injEq, Fin.ext_iff] at hp hr <;>
      (obtain ⟨-, rfl, -⟩ := hp; obtain ⟨-, rfl, -⟩ := hr; rfl)

lemma no_common_neighbor_extNbr (i : Fin (6 + 3 * m)) (p : TriPos) (g : Γ) :
    ¬ ∃ t, (fruchtGraph s).Adj (.tri i p g) t ∧ (fruchtGraph s).Adj (extNbr s i p g) t := by
  rintro ⟨t, h1, h2⟩
  rw [adj_tri_iff] at h1
  rcases h1 with ⟨r, hrp, rfl⟩ | rfl
  · cases heq : extNbr s i p g with
    | tri j q h =>
      rw [heq] at h2
      have hcom : ∃ t, (fruchtGraph s).Adj (.tri i p g) t ∧
          (fruchtGraph s).Adj (.tri j q h) t :=
        ⟨.tri i r g, Or.inl ⟨i, p, r, g, rfl, rfl, hrp.symm⟩, h2⟩
      have ⟨hij, _⟩ := same_tri_of_common_neighbor s
        (Or.inr (Or.inl ⟨i, p, g, rfl, heq.symm⟩)) hcom
      exact extNbr_ne_same_tri s heq hij
    | z1 g' =>
      rw [heq] at h2
      exact hrp (eq_of_adj_tri_of_not_isTri s (by simp [Vert.isTri]) h2
        (Or.inr (Or.inr ⟨i, p, g, rfl, heq.symm⟩)))
    | z2 g' =>
      rw [heq] at h2
      exact hrp (eq_of_adj_tri_of_not_isTri s (by simp [Vert.isTri]) h2
        (Or.inr (Or.inr ⟨i, p, g, rfl, heq.symm⟩)))
    | w k g' =>
      rw [heq] at h2
      exact hrp (eq_of_adj_tri_of_not_isTri s (by simp [Vert.isTri]) h2
        (Or.inr (Or.inr ⟨i, p, g, rfl, heq.symm⟩)))
  · exact (fruchtGraph s).loopless.irrefl _ h2

lemma all_extNbr_isTri_iff (i : Fin (6 + 3 * m)) (g : Γ) :
    (∀ p, (extNbr s i p g).isTri) ↔ i.val = 2 := by
  rcases i with ⟨n, hn⟩
  constructor
  · intro hall
    have hc := hall .c
    match n, hn, hc with
    | 0, _, hc => simp [extNbr] at hc
    | 1, _, hc => simp [extNbr] at hc
    | 2, _, _ => rfl
    | 3, _, hc => simp [extNbr] at hc
    | 4, _, hc => simp [extNbr] at hc
    | r + 5, _, hc =>
      dsimp only [extNbr] at hc
      split_ifs at hc <;> simp at hc
  · rintro rfl p
    cases p
    · simp [extNbr_two_a]
    · simp [extNbr_two_b]
    · simp [extNbr_two_c]

section Aut

variable {s} (φ : fruchtGraph s ≃g fruchtGraph s)

lemma map_isTri (v : Vert Γ m) : (φ v).isTri ↔ v.isTri := by
  rw [← exists_isNClique_three_iff_isTri s, ← exists_isNClique_three_iff_isTri s]
  refine ⟨fun ⟨t, ht, hv⟩ => ⟨t.map φ.symm.toEquiv.toEmbedding,
      (ht.map (f := φ.symm.toEquiv.toEmbedding)).mono φ.symm.toHom.map_le,
      Finset.mem_map.2 ⟨φ v, hv, φ.symm_apply_apply v⟩⟩,
    fun ⟨t, ht, hv⟩ => ⟨t.map φ.toEquiv.toEmbedding,
      (ht.map (f := φ.toEquiv.toEmbedding)).mono φ.toHom.map_le,
      Finset.mem_map.2 ⟨v, hv, rfl⟩⟩⟩

lemma map_tri_exists (i : Fin (6 + 3 * m)) (p : TriPos) (g : Γ) :
    ∃ j q h, φ (.tri i p g) = .tri j q h := by
  have h : (φ (.tri i p g)).isTri := (map_isTri φ _).2 (by simp)
  cases hφ : φ (.tri i p g) with
  | tri j q h' => exact ⟨j, q, h', rfl⟩
  | z1 _ => simp [hφ] at h
  | z2 _ => simp [hφ] at h
  | w _ _ => simp [hφ] at h

lemma map_extNbr {i j : Fin (6 + 3 * m)} {p q : TriPos} {g h : Γ}
    (hφ : φ (.tri i p g) = .tri j q h) :
    φ (extNbr s i p g) = extNbr s j q h := by
  have hadj : (fruchtGraph s).Adj (.tri j q h) (φ (extNbr s i p g)) := by
    rw [← hφ]; exact φ.map_rel_iff.2 (Or.inr (Or.inl ⟨i, p, g, rfl, rfl⟩))
  rw [adj_tri_iff] at hadj
  rcases hadj with ⟨r, hrq, hveq⟩ | hveq
  · exfalso
    obtain ⟨r', hr'q, hr'r⟩ := TriPos.exists_ne_ne hrq.symm
    refine no_common_neighbor_extNbr s i p g ⟨φ.symm (.tri j r' h), ?_, ?_⟩
    · have : (fruchtGraph s).Adj (φ (.tri i p g)) (.tri j r' h) := by
        rw [hφ]; exact Or.inl ⟨j, q, r', h, rfl, rfl, hr'q.symm⟩
      simpa using φ.symm.map_rel_iff.2 this
    · have : (fruchtGraph s).Adj (φ (extNbr s i p g)) (.tri j r' h) := by
        rw [hveq]; exact Or.inl ⟨j, r, r', h, rfl, rfl, hr'r.symm⟩
      simpa using φ.symm.map_rel_iff.2 this
  · exact hveq

lemma map_tri_same_block {i j₁ j₂ : Fin (6 + 3 * m)} {p₁ p₂ q₁ q₂ : TriPos}
    {g h₁ h₂ : Γ}
    (h1 : φ (.tri i p₁ g) = .tri j₁ q₁ h₁)
    (h2 : φ (.tri i p₂ g) = .tri j₂ q₂ h₂) :
    j₁ = j₂ ∧ h₁ = h₂ := by
  by_cases hp : p₁ = p₂
  · subst hp; rw [h1] at h2; cases h2; exact ⟨rfl, rfl⟩
  · obtain ⟨p₃, hp₃1, hp₃2⟩ := TriPos.exists_ne_ne hp
    apply same_tri_of_common_neighbor s
    · rw [← h1, ← h2]; exact φ.map_rel_iff.2 (Or.inl ⟨i, p₁, p₂, g, rfl, rfl, hp⟩)
    · refine ⟨φ (.tri i p₃ g), ?_, ?_⟩
      · rw [← h1]; exact φ.map_rel_iff.2 (Or.inl ⟨i, p₁, p₃, g, rfl, rfl, hp₃1.symm⟩)
      · rw [← h2]; exact φ.map_rel_iff.2 (Or.inl ⟨i, p₂, p₃, g, rfl, rfl, hp₃2.symm⟩)

lemma map_tri_second {i : Fin (6 + 3 * m)} {p₁ p₂ p₃ : TriPos} {g h : Γ}
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hφ1 : φ (.tri i p₁ g) = .tri i p₁ h)
    (hne : φ (.tri i p₂ g) ≠ .tri i p₃ h) :
    φ (.tri i p₂ g) = .tri i p₂ h := by
  obtain ⟨j, q, h', hφ⟩ := map_tri_exists φ i p₂ g
  have ⟨hj, hh⟩ := map_tri_same_block φ hφ hφ1
  subst j; subst h'
  have hq1 : q ≠ p₁ := by
    intro hq; subst hq; rw [← hφ1] at hφ
    exact h12 (by simpa using (φ.injective hφ).symm)
  have hq3 : q ≠ p₃ := by intro hq; subst hq; exact hne hφ
  have hq : q = p₂ := TriPos.eq_of_ne_of_ne h13 h12 h23.symm hq1 hq3
  subst hq; exact hφ

lemma map_tri_third {i : Fin (6 + 3 * m)} {p₁ p₂ p₃ : TriPos} {g h : Γ}
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hφ1 : φ (.tri i p₁ g) = .tri i p₁ h)
    (hφ2 : φ (.tri i p₂ g) = .tri i p₂ h) :
    φ (.tri i p₃ g) = .tri i p₃ h := by
  refine map_tri_second φ h13 h12 h23.symm hφ1 ?_
  intro h3
  rw [← hφ2] at h3
  exact h23 (by simpa using (φ.injective h3).symm)

/-- The permutation of `Γ` induced by `φ` on the anchor triangle `T₂(g)`. -/
def grpMap (g : Γ) : Γ := (φ (.tri ⟨2, by omega⟩ .b g)).grp

lemma map_tri_two_idx (p : TriPos) (g : Γ) :
    ∃ q, φ (.tri ⟨2, by omega⟩ p g) = .tri ⟨2, by omega⟩ q (grpMap φ g) := by
  obtain ⟨j, q, h, hφ⟩ := map_tri_exists φ ⟨2, by omega⟩ p g
  obtain ⟨j₂, q₂, h₂, hφ₂⟩ := map_tri_exists φ ⟨2, by omega⟩ .b g
  have ⟨hjj, hhh⟩ := map_tri_same_block φ hφ hφ₂
  subst hjj; subst hhh
  have hgrp : grpMap φ g = h := by simp [grpMap, hφ₂, Vert.grp]
  have hall : ∀ r, (extNbr s j r h).isTri := by
    intro r
    rcases map_tri_exists φ.symm j r h with ⟨i', p', g', hpre⟩
    have hφ' : φ (.tri i' p' g') = .tri j r h := by
      have := congrArg φ hpre; simpa using this.symm
    have ⟨hi', hg'⟩ := map_tri_same_block φ.symm
      (show φ.symm (.tri j q h) = .tri ⟨2, by omega⟩ p g by simp [← hφ]) hpre
    subst hi'; subst hg'
    rw [← map_extNbr φ hφ', map_isTri]
    exact (all_extNbr_isTri_iff s ⟨2, by omega⟩ g).2 rfl p'
  have hj2 : j = ⟨2, by omega⟩ := Fin.ext ((all_extNbr_isTri_iff s j h).1 hall)
  subst hj2; rw [hgrp]; exact ⟨q, hφ⟩

/-- No automorphism `φ` sends `T₃(g).a` to a vertex `tri i₁ p₁ (grpMap φ g)` such that a
different position `p₁'` of `T_{i₁}(grpMap φ g)` has an external step to some
`T_{i₀}(grpMap φ g)`, which in turn has an external step into `T₂(grpMap φ g)`. -/
lemma false_of_map_tri_three_a_eq_of_extNbr_eq {g : Γ}
    {i₁ i₀ : Fin (6 + 3 * m)} {p₁ p₁' p₀ p₀' q₂ : TriPos}
    (hp₁ : p₁' ≠ p₁)
    (he1 : φ (.tri ⟨3, by omega⟩ .a g) = .tri i₁ p₁ (grpMap φ g))
    (hext1 : extNbr s i₁ p₁' (grpMap φ g) = .tri i₀ p₀ (grpMap φ g))
    (hext0 : extNbr s i₀ p₀' (grpMap φ g) = .tri ⟨2, by omega⟩ q₂ (grpMap φ g)) :
    False := by
  -- Pull the two-step path back along `φ⁻¹`: `T₃(g)` must exit via `.b` to `T₄(g)` (`.a` is
  -- already used and `extNbr T₃.c = z₁` is not a triangle vertex), and then `T₄(g)` would need
  -- an external neighbour in `T₂`, but `T₄` only connects to `T₃`, `T₅`, and `z₂`.
  obtain ⟨j, r, h, hφ'⟩ := map_tri_exists φ.symm i₁ p₁' (grpMap φ g)
  have ⟨hj, hh⟩ := map_tri_same_block φ.symm hφ'
    (show φ.symm (.tri i₁ p₁ (grpMap φ g)) = .tri ⟨3, by omega⟩ .a g by simp [← he1])
  subst j; subst h
  have he2 : φ.symm (.tri i₀ p₀ (grpMap φ g)) = extNbr s ⟨3, by omega⟩ r g := by
    have := map_extNbr φ.symm hφ'; rwa [hext1] at this
  obtain ⟨j₀, r₀, h₀, hφ₀⟩ := map_tri_exists φ.symm i₀ p₀' (grpMap φ g)
  cases r with
  | a =>
    have heq : φ.symm (.tri i₁ p₁' (grpMap φ g)) = φ.symm (.tri i₁ p₁ (grpMap φ g)) := by
      rw [hφ']; simp [← he1]
    exact hp₁ (by simpa using φ.symm.injective heq)
  | b =>
    rw [extNbr_three_b] at he2
    have ⟨hj0, hh0⟩ := map_tri_same_block φ.symm hφ₀ he2
    subst j₀; subst h₀
    have he3 : φ.symm (.tri ⟨2, by omega⟩ q₂ (grpMap φ g)) =
        extNbr s ⟨4, by omega⟩ r₀ g := by
      have := map_extNbr φ.symm hφ₀; rwa [hext0] at this
    obtain ⟨q', hq'⟩ := map_tri_two_idx φ.symm q₂ (grpMap φ g)
    rw [he3] at hq'
    cases r₀
    · simp only [extNbr, Vert.tri.injEq, Fin.ext_iff] at hq'; omega
    · rw [extNbr_lt_b s 4 (by omega)] at hq'
      simp only [Vert.tri.injEq, Fin.ext_iff] at hq'; omega
    · rw [extNbr_four_c] at hq'; cases hq'
  | c =>
    rw [extNbr_three_c] at he2
    have htri : (φ.symm (.tri i₀ p₀ (grpMap φ g))).isTri := (map_isTri φ.symm _).2 (by simp)
    rw [he2] at htri; simp at htri

lemma map_tri_two_b (g : Γ) :
    φ (.tri ⟨2, by omega⟩ .b g) = .tri ⟨2, by omega⟩ .b (grpMap φ g) := by
  obtain ⟨q, hφ⟩ := map_tri_two_idx φ .b g
  cases q with
  | a =>
    have he1 : φ (.tri ⟨3, by omega⟩ .a g) = .tri ⟨1, by omega⟩ .b (grpMap φ g) := by
      have := map_extNbr φ hφ; rwa [extNbr_two_b, extNbr_two_a] at this
    exact (false_of_map_tri_three_a_eq_of_extNbr_eq φ (by decide) he1
      (extNbr_one_a s _) (extNbr_zero_a s _)).elim
  | b => exact hφ
  | c =>
    have he1 : φ (.tri ⟨3, by omega⟩ .a g) = .tri ⟨0, by omega⟩ .a (grpMap φ g) := by
      have := map_extNbr φ hφ; rwa [extNbr_two_b, extNbr_two_c] at this
    exact (false_of_map_tri_three_a_eq_of_extNbr_eq φ (by decide) he1
      (extNbr_zero_b s _) (extNbr_one_b s _)).elim

lemma not_isTri_extNbr_c {n : ℕ} (hn3 : 3 ≤ n) (hn : n < 6 + 3 * m) (g : Γ) :
    ¬ (extNbr s ⟨n, hn⟩ .c g).isTri := by
  match n, hn with
  | 0, _ => omega
  | 1, _ => omega
  | 2, _ => omega
  | 3, _ => simp [extNbr_three_c]
  | 4, _ => simp [extNbr_four_c]
  | r + 5, _ =>
    dsimp only [extNbr]; split_ifs <;> simp

lemma map_tri_step {n : ℕ} (hn3 : 3 ≤ n) (hn : n < 5 + 3 * m) (g : Γ)
    (ha : φ (.tri ⟨n, by omega⟩ .a g) = .tri ⟨n, by omega⟩ .a (grpMap φ g)) :
    φ (.tri ⟨n, by omega⟩ .b g) = .tri ⟨n, by omega⟩ .b (grpMap φ g) ∧
    φ (.tri ⟨n, by omega⟩ .c g) = .tri ⟨n, by omega⟩ .c (grpMap φ g) ∧
    φ (.tri ⟨n + 1, by omega⟩ .a g) = .tri ⟨n + 1, by omega⟩ .a (grpMap φ g) := by
  have hφb : φ (.tri ⟨n, by omega⟩ .b g) = .tri ⟨n, by omega⟩ .b (grpMap φ g) := by
    refine map_tri_second φ (p₃ := .c) (by decide) (by decide) (by decide) ha fun hbc => ?_
    have htri : (extNbr s ⟨n, by omega⟩ .b g).isTri := by
      simp [extNbr_lt_b s n (by omega)]
    have htri' : (extNbr s ⟨n, by omega⟩ .c (grpMap φ g)).isTri := by
      rw [← map_extNbr φ hbc, map_isTri]; exact htri
    exact not_isTri_extNbr_c (s := s) hn3 (by omega) (grpMap φ g) htri'
  have hφc : φ (.tri ⟨n, by omega⟩ .c g) = .tri ⟨n, by omega⟩ .c (grpMap φ g) :=
    map_tri_third φ (by decide) (by decide) (by decide) ha hφb
  have hnext : φ (.tri ⟨n + 1, by omega⟩ .a g) = .tri ⟨n + 1, by omega⟩ .a (grpMap φ g) := by
    have := map_extNbr φ hφb
    rwa [extNbr_lt_b s n (by omega), extNbr_lt_b s n (by omega)] at this
  exact ⟨hφb, hφc, hnext⟩

lemma map_tri_chain_a (n : ℕ) (hn3 : 3 ≤ n) (hn : n < 6 + 3 * m) (g : Γ) :
    φ (.tri ⟨n, hn⟩ .a g) = .tri ⟨n, hn⟩ .a (grpMap φ g) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 2
    · subst hk
      have := map_extNbr φ (map_tri_two_b φ g)
      rwa [extNbr_two_b, extNbr_two_b] at this
    · exact (map_tri_step φ (by omega) (by omega) g (ih (by omega) (by omega))).2.2

lemma map_tri_chain_b (n : ℕ) (hn3 : 3 ≤ n) (hn : n < 5 + 3 * m) (g : Γ) :
    φ (.tri ⟨n, by omega⟩ .b g) = .tri ⟨n, by omega⟩ .b (grpMap φ g) :=
  (map_tri_step φ hn3 hn g (map_tri_chain_a φ n hn3 (by omega) g)).1

lemma map_tri_chain_c (n : ℕ) (hn3 : 3 ≤ n) (hn : n < 5 + 3 * m) (g : Γ) :
    φ (.tri ⟨n, by omega⟩ .c g) = .tri ⟨n, by omega⟩ .c (grpMap φ g) :=
  (map_tri_step φ hn3 hn g (map_tri_chain_a φ n hn3 (by omega) g)).2.1

lemma map_z1 (g : Γ) : φ (.z1 g) = .z1 (grpMap φ g) := by
  have := map_extNbr φ (map_tri_chain_c φ 3 (by omega) (by omega) g)
  rwa [extNbr_three_c, extNbr_three_c] at this

lemma map_z2 (g : Γ) : φ (.z2 g) = .z2 (grpMap φ g) := by
  have := map_extNbr φ (map_tri_chain_c φ 4 (by omega) (by omega) g)
  rwa [extNbr_four_c, extNbr_four_c] at this

lemma map_w (k : Fin m) (g : Γ) : φ (.w k g) = .w k (grpMap φ g) := by
  have h5 := map_tri_chain_c φ (5 + 3 * k.val) (by omega) (by omega) g
  have := map_extNbr φ h5
  have he1 : extNbr s ⟨5 + 3 * k.val, by omega⟩ .c g = .w k g :=
    (extNbr_eq_w_iff s _ _ _ _ _).2 ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  have he2 : extNbr s ⟨5 + 3 * k.val, by omega⟩ .c (grpMap φ g) = .w k (grpMap φ g) :=
    (extNbr_eq_w_iff s _ _ _ _ _).2 ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  rwa [he1, he2] at this

lemma grpMap_mul_s (k : Fin m) (g : Γ) : grpMap φ (g * s k) = grpMap φ g * s k := by
  have h7 := map_tri_chain_c φ (7 + 3 * k.val) (by omega) (by omega) (g * s k)
  have hadj : (fruchtGraph s).Adj (.w k g) (.tri ⟨7 + 3 * k.val, by omega⟩ .c (g * s k)) :=
    (adj_w_iff s k g _).2 (Or.inr (Or.inr rfl))
  have hadj' := φ.map_rel_iff.2 hadj
  rw [map_w, h7, adj_w_iff] at hadj'
  rcases hadj' with h | h | h
  · simp only [Vert.tri.injEq, Fin.ext_iff] at h; omega
  · simp only [Vert.tri.injEq, Fin.ext_iff] at h; omega
  · obtain ⟨-, -, h⟩ := Vert.tri.inj h
    exact h

lemma map_tri_last_bc (g : Γ) :
    φ (.tri ⟨5 + 3 * m, by omega⟩ .b g) = .tri ⟨5 + 3 * m, by omega⟩ .b (grpMap φ g) ∧
    φ (.tri ⟨5 + 3 * m, by omega⟩ .c g) = .tri ⟨5 + 3 * m, by omega⟩ .c (grpMap φ g) := by
  have ha := map_tri_chain_a φ (5 + 3 * m) (by omega) (by omega) g
  have hφb : φ (.tri ⟨5 + 3 * m, by omega⟩ .b g) = .tri ⟨5 + 3 * m, by omega⟩ .b (grpMap φ g) := by
    refine map_tri_second φ (p₃ := .c) (by decide) (by decide) (by decide) ha fun hbc => ?_
    have he := map_extNbr φ hbc
    rw [extNbr_last_b, extNbr_last_c, map_z1] at he; cases he
  exact ⟨hφb, map_tri_third φ (by decide) (by decide) (by decide) ha hφb⟩

lemma map_tri_zero_c (g : Γ) :
    φ (.tri ⟨0, by omega⟩ .c g) = .tri ⟨0, by omega⟩ .c (grpMap φ g) := by
  have hadj : (fruchtGraph s).Adj (.z1 g) (.tri ⟨0, by omega⟩ .c g) :=
    (adj_z1_iff s g _).2 (Or.inl rfl)
  have hadj' := φ.map_rel_iff.2 hadj
  rw [map_z1, adj_z1_iff] at hadj'
  rcases hadj' with h | h | h
  · exact h
  · rw [← map_tri_chain_c φ 3 (by omega) (by omega) g] at h
    have := φ.injective h; simp only [Vert.tri.injEq, Fin.ext_iff] at this; omega
  · rw [← (map_tri_last_bc φ g).1] at h
    have := φ.injective h; simp only [Vert.tri.injEq, Fin.ext_iff] at this; omega

lemma map_tri_one_c (g : Γ) :
    φ (.tri ⟨1, by omega⟩ .c g) = .tri ⟨1, by omega⟩ .c (grpMap φ g) := by
  have hadj : (fruchtGraph s).Adj (.z2 g) (.tri ⟨1, by omega⟩ .c g) :=
    (adj_z2_iff s g _).2 (Or.inl rfl)
  have hadj' := φ.map_rel_iff.2 hadj
  rw [map_z2, adj_z2_iff] at hadj'
  rcases hadj' with h | h | h
  · exact h
  · rw [← map_tri_chain_c φ 4 (by omega) (by omega) g] at h
    have := φ.injective h; simp only [Vert.tri.injEq, Fin.ext_iff] at this; omega
  · rw [← (map_tri_last_bc φ g).2] at h
    have := φ.injective h; simp only [Vert.tri.injEq, Fin.ext_iff] at this; omega

lemma map_tri_zero_ab (g : Γ) :
    φ (.tri ⟨0, by omega⟩ .a g) = .tri ⟨0, by omega⟩ .a (grpMap φ g) ∧
    φ (.tri ⟨0, by omega⟩ .b g) = .tri ⟨0, by omega⟩ .b (grpMap φ g) := by
  have hc := map_tri_zero_c φ g
  have hφa : φ (.tri ⟨0, by omega⟩ .a g) = .tri ⟨0, by omega⟩ .a (grpMap φ g) := by
    refine map_tri_second φ (p₃ := .b) (by decide) (by decide) (by decide) hc fun hab => ?_
    have he := map_extNbr φ hab
    rw [extNbr_zero_a, extNbr_zero_b] at he
    obtain ⟨q2, hq2⟩ := map_tri_two_idx φ .c g
    rw [hq2] at he; simp only [Vert.tri.injEq, Fin.ext_iff] at he; omega
  exact ⟨hφa, map_tri_third φ (by decide) (by decide) (by decide) hc hφa⟩

lemma map_tri_one_two_rest (g : Γ) :
    φ (.tri ⟨2, by omega⟩ .c g) = .tri ⟨2, by omega⟩ .c (grpMap φ g) ∧
    φ (.tri ⟨2, by omega⟩ .a g) = .tri ⟨2, by omega⟩ .a (grpMap φ g) ∧
    φ (.tri ⟨1, by omega⟩ .a g) = .tri ⟨1, by omega⟩ .a (grpMap φ g) ∧
    φ (.tri ⟨1, by omega⟩ .b g) = .tri ⟨1, by omega⟩ .b (grpMap φ g) := by
  have h2c : φ (.tri ⟨2, by omega⟩ .c g) = .tri ⟨2, by omega⟩ .c (grpMap φ g) := by
    have := map_extNbr φ (map_tri_zero_ab φ g).1; rwa [extNbr_zero_a, extNbr_zero_a] at this
  have h1a : φ (.tri ⟨1, by omega⟩ .a g) = .tri ⟨1, by omega⟩ .a (grpMap φ g) := by
    have := map_extNbr φ (map_tri_zero_ab φ g).2; rwa [extNbr_zero_b, extNbr_zero_b] at this
  have h2a : φ (.tri ⟨2, by omega⟩ .a g) = .tri ⟨2, by omega⟩ .a (grpMap φ g) :=
    map_tri_third φ (by decide) (by decide) (by decide) (map_tri_two_b φ g) h2c
  have h1b : φ (.tri ⟨1, by omega⟩ .b g) = .tri ⟨1, by omega⟩ .b (grpMap φ g) := by
    have := map_extNbr φ h2a; rwa [extNbr_two_a, extNbr_two_a] at this
  exact ⟨h2c, h2a, h1a, h1b⟩

lemma map_tri_all (i : Fin (6 + 3 * m)) (p : TriPos) (g : Γ) :
    φ (.tri i p g) = .tri i p (grpMap φ g) := by
  rcases i with ⟨n, hn⟩
  by_cases h0 : n = 0
  · subst h0; cases p
    · exact (map_tri_zero_ab φ g).1
    · exact (map_tri_zero_ab φ g).2
    · exact map_tri_zero_c φ g
  · by_cases h1 : n = 1
    · subst h1; cases p
      · exact (map_tri_one_two_rest φ g).2.2.1
      · exact (map_tri_one_two_rest φ g).2.2.2
      · exact map_tri_one_c φ g
    · by_cases h2 : n = 2
      · subst h2; cases p
        · exact (map_tri_one_two_rest φ g).2.1
        · exact map_tri_two_b φ g
        · exact (map_tri_one_two_rest φ g).1
      · by_cases hl : n = 5 + 3 * m
        · subst hl; cases p
          · exact map_tri_chain_a φ (5 + 3 * m) (by omega) hn g
          · exact (map_tri_last_bc φ g).1
          · exact (map_tri_last_bc φ g).2
        · cases p
          · exact map_tri_chain_a φ n (by omega) hn g
          · exact map_tri_chain_b φ n (by omega) (by omega) g
          · exact map_tri_chain_c φ n (by omega) (by omega) g

lemma eq_mulLeftHom (hs : Function.Surjective s) :
    φ = mulLeftHom s (grpMap φ 1) := by
  have hgrp : ∀ g : Γ, grpMap φ g = grpMap φ 1 * g := by
    intro g
    obtain ⟨k, rfl⟩ := hs g
    simpa using grpMap_mul_s φ k 1
  ext v
  cases v with
  | tri i p g => rw [map_tri_all, hgrp]; simp
  | z1 g => rw [map_z1, hgrp]; simp
  | z2 g => rw [map_z2, hgrp]; simp
  | w k g => rw [map_w, hgrp]; simp

end Aut

lemma mulLeftHom_bijective (hs : Function.Surjective s) :
    Function.Bijective (mulLeftHom s) :=
  ⟨mulLeftHom_injective s, fun φ => ⟨grpMap φ 1, (eq_mulLeftHom φ hs).symm⟩⟩

end Graph

end Frucht

end TauCeti

public section

namespace TauCeti

open SimpleGraph

/-- **Frucht's theorem (cubic version).** Every finite group is the automorphism group of a finite
cubic graph in the same universe. -/
theorem exists_cubic_aut_mulEquiv (Γ' : Type u) [Group Γ'] [Finite Γ'] :
    ∃ (V : Type u) (_ : Fintype V) (X : SimpleGraph V) (_ : DecidableRel X.Adj),
      X.IsRegularOfDegree 3 ∧ Nonempty ((X ≃g X) ≃* Γ') := by
  let _ : Fintype Γ' := Fintype.ofFinite Γ'
  let e : Fin (Fintype.card Γ') ≃ Γ' := (Fintype.equivFin Γ').symm
  classical
  refine ⟨Frucht.Vert Γ' (Fintype.card Γ'), inferInstance, Frucht.fruchtGraph e, inferInstance,
    Frucht.fruchtGraph_isRegularOfDegree e,
    ⟨(MulEquiv.ofBijective (Frucht.mulLeftHom e)
      (Frucht.mulLeftHom_bijective e e.surjective)).symm⟩⟩

/-- **Frucht's theorem.** Every finite group is the automorphism group of a finite simple graph in
the same universe. -/
theorem exists_aut_mulEquiv (Γ' : Type u) [Group Γ'] [Finite Γ'] :
    ∃ (V : Type u) (_ : Fintype V) (X : SimpleGraph V),
      Nonempty ((X ≃g X) ≃* Γ') := by
  obtain ⟨V, hV, X, _, _, hIso⟩ := exists_cubic_aut_mulEquiv Γ'
  exact ⟨V, hV, X, hIso⟩

end TauCeti

end
