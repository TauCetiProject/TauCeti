/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Frucht's theorem

Every finite group is the automorphism group of a finite cubic graph in the same universe.

## Construction

Given a group `Γ` and a family `s : Fin m → Γ`, we build a 3-regular graph on `(18 + 10m)|Γ|`
vertices. Each group element `g : Γ` owns a chain of `L = 6 + 3m` triangles `T₀(g), …, T_{L-1}(g)`
(with vertices `a, b, c`, linked by `b_i(g) ~ a_{i+1}(g)`), an anchor edge `a₀(g) ~ c₂(g)`, two
auxiliary vertices `z₁(g)` (adjacent to `c₀(g), c₃(g), b_{L-1}(g)`) and `z₂(g)` (adjacent to
`c₁(g), c₄(g), c_{L-1}(g)`), and `m` connector vertices `w_k(g)` (adjacent to `c_{5+3k}(g)`,
`c_{6+3k}(g)`, and `c_{7+3k}(g * s k)`).

Every vertex has degree `3`, and the only triangles are the blocks `T_i(g)`. Because `T₂(g)` is
the unique triangle whose three external neighbours all lie in triangles, and its neighbour `T₃(g)`
is not adjacent to `T₀(g)` or `T₁(g)`, any automorphism maps each block `g` rigidly to `f g` along
the chain, fixing `z₁, z₂, w_k` and forcing `f (g * s k) = f g * s k`. When `s` is surjective,
`f g = f 1 * g`, so the automorphism group is isomorphic to `Γ` via the left regular action.

## Main results

* `SimpleGraph.exists_cubic_aut_mulEquiv`: every finite group is the automorphism group of a
  finite cubic graph in the same universe.
* `SimpleGraph.exists_aut_mulEquiv`: every finite group is the automorphism group of a finite
  simple graph in the same universe.

## References

* R. Frucht, *Graphs of degree three with a given abstract group*, Canad. J. Math. 1 (1949),
  365–378.
* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press (1993), p. 117.
* P. J. Cameron, *Automorphisms of graphs*, in L. W. Beineke, R. J. Wilson (eds.),
  *Topics in Algebraic Graph Theory*, Cambridge University Press (2004), Theorem 5.1, p. 142.
-/

universe u

namespace SimpleGraph

namespace Frucht

/-- Position of a vertex inside a triangle block `T_i(g)`. -/
inductive TriPos : Type
  | a | b | c
  deriving DecidableEq

/-- Equivalence between `TriPos` and `Fin 3`. -/
def triPosEquivFin : TriPos ≃ Fin 3 where
  toFun
    | .a => 0
    | .b => 1
    | .c => 2
  invFun
    | ⟨0, _⟩ => .a
    | ⟨1, _⟩ => .b
    | ⟨2, _⟩ => .c
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro ⟨_ | _ | _ | _, h⟩ <;> first | rfl | omega

instance : Fintype TriPos := Fintype.ofEquiv (Fin 3) triPosEquivFin.symm

/-- Vertices of the cubic Frucht graph for a group `Γ` and `m` indexed elements. -/
inductive Vert (Γ : Type u) (m : ℕ) : Type u
  | tri (i : Fin (6 + 3 * m)) (p : TriPos) (g : Γ)
  | z1 (g : Γ)
  | z2 (g : Γ)
  | w (k : Fin m) (g : Γ)
  deriving DecidableEq

/-- Equivalence identifying `Vert Γ m` with a finite sum of products. -/
def vertEquiv (Γ : Type u) (m : ℕ) :
    Vert Γ m ≃ (Fin (6 + 3 * m) × TriPos × Γ) ⊕ Γ ⊕ Γ ⊕ (Fin m × Γ) where
  toFun
    | .tri i p g => .inl (i, p, g)
    | .z1 g => .inr (.inl g)
    | .z2 g => .inr (.inr (.inl g))
    | .w k g => .inr (.inr (.inr (k, g)))
  invFun
    | .inl (i, p, g) => .tri i p g
    | .inr (.inl g) => .z1 g
    | .inr (.inr (.inl g)) => .z2 g
    | .inr (.inr (.inr (k, g))) => .w k g
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _) <;> rfl

instance {Γ : Type u} [Fintype Γ] {m : ℕ} : Fintype (Vert Γ m) :=
  Fintype.ofEquiv _ (vertEquiv Γ m).symm

/-- Whether a vertex lies in one of the triangle blocks `T_i(g)`. -/
def Vert.isTri {Γ : Type u} {m : ℕ} : Vert Γ m → Prop
  | .tri _ _ _ => True
  | _ => False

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
    if _ : i.1 = 0 then .tri ⟨2, by omega⟩ .c g
    else .tri ⟨i.1 - 1, by omega⟩ .b g
  | .b =>
    if h : i.1 + 1 < 6 + 3 * m then .tri ⟨i.1 + 1, h⟩ .a g
    else .z1 g
  | .c =>
    if i.1 = 0 then .z1 g
    else if i.1 = 1 then .z2 g
    else if i.1 = 2 then .tri ⟨0, by omega⟩ .a g
    else if i.1 = 3 then .z1 g
    else if i.1 = 4 then .z2 g
    else if i.1 = 5 + 3 * m then .z2 g
    else
      let k : Fin m := ⟨(i.1 - 5) / 3, by omega⟩
      if (i.1 - 5) % 3 = 2 then .w k (g * (s k)⁻¹)
      else .w k g

lemma extNbr_eq_tri_symm {i j : Fin (6 + 3 * m)} {p q : TriPos} {g h : Γ}
    (heq : extNbr s i p g = .tri j q h) : extNbr s j q h = .tri i p g := by
  cases p <;> simp only [extNbr] at heq
  · split_ifs at heq with h0
    · cases heq; simp [extNbr, Fin.ext_iff, h0]
    · cases heq; simp only [extNbr]; split_ifs <;> [simp [Fin.ext_iff]; omega]
      omega
  · split_ifs at heq with hlt
    · cases heq; simp only [extNbr]; split_ifs <;> [omega; simp [Fin.ext_iff]]
    · cases heq
  · split_ifs at heq <;> try cases heq
    simp [extNbr, Fin.ext_iff, ‹i.1 = 2›]

lemma extNbr_ne_same_tri {i j : Fin (6 + 3 * m)} {p q : TriPos} {g h : Γ}
    (heq : extNbr s i p g = .tri j q h) : i ≠ j := by
  cases p <;> simp only [extNbr] at heq
  · split_ifs at heq with h0
    · cases heq; intro hij; have := congrArg Fin.val hij; omega
    · cases heq; intro hij; have := congrArg Fin.val hij; omega
  · split_ifs at heq with hlt
    · cases heq; intro hij; have := congrArg Fin.val hij; omega
    · cases heq
  · split_ifs at heq <;> try cases heq
    intro hij; have := congrArg Fin.val hij; omega

/-- Adjacency relation of the cubic Frucht graph. -/
def fruchtAdj (u v : Vert Γ m) : Prop :=
  (∃ i p q g, u = .tri i p g ∧ v = .tri i q g ∧ p ≠ q) ∨
  (∃ i p g, u = .tri i p g ∧ v = extNbr s i p g) ∨
  (∃ i p g, v = .tri i p g ∧ u = extNbr s i p g)

/-- The cubic Frucht graph associated to `s : Fin m → Γ`. -/
def fruchtGraph : SimpleGraph (Vert Γ m) where
  Adj := fruchtAdj s
  symm := by
    rintro u v (⟨i, p, q, g, rfl, rfl, hpq⟩ | ⟨i, p, g, rfl, rfl⟩ | ⟨i, p, g, rfl, rfl⟩)
    · exact Or.inl ⟨i, q, p, g, rfl, rfl, hpq.symm⟩
    · exact Or.inr (Or.inr ⟨i, p, g, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨i, p, g, rfl, rfl⟩)
  loopless := by
    rintro u (⟨i, p, q, g, rfl, h, hpq⟩ | ⟨i, p, g, rfl, h⟩ | ⟨i, p, g, rfl, h⟩)
    · cases h; exact hpq rfl
    · exact extNbr_ne_same_tri s h.symm rfl
    · exact extNbr_ne_same_tri s h.symm rfl

lemma adj_tri_iff (i : Fin (6 + 3 * m)) (p : TriPos) (g : Γ) (v : Vert Γ m) :
    (fruchtGraph s).Adj (.tri i p g) v ↔
      (∃ q, q ≠ p ∧ v = .tri i q g) ∨ v = extNbr s i p g := by
  constructor
  · rintro (⟨i', p', q', g', h1, rfl, hpq⟩ | ⟨i', p', g', h1, rfl⟩ | ⟨j, q, h, rfl, heq⟩)
    · cases h1; exact Or.inl ⟨q', hpq.symm, rfl⟩
    · cases h1; exact Or.inr rfl
    · exact Or.inr (extNbr_eq_tri_symm s heq.symm)
  · rintro (⟨q, hqp, rfl⟩ | rfl)
    · exact Or.inl ⟨i, p, q, g, rfl, rfl, hqp.symm⟩
    · exact Or.inr (Or.inl ⟨i, p, g, rfl, rfl⟩)

lemma extNbr_eq_z1_iff (i : Fin (6 + 3 * m)) (p : TriPos) (h g : Γ) :
    extNbr s i p h = .z1 g ↔
      h = g ∧ ((i.1 = 0 ∧ p = .c) ∨ (i.1 = 3 ∧ p = .c) ∨ (i.1 = 5 + 3 * m ∧ p = .b)) := by
  cases p <;> simp only [extNbr]
  · split_ifs <;> simp
  · split_ifs with hlt
    · simp; omega
    · constructor
      · rintro ⟨⟩; exact ⟨rfl, Or.inr (Or.inr ⟨by omega, rfl⟩)⟩
      · rintro ⟨rfl, _⟩; rfl
  · split_ifs <;> simp <;> try omega
    all_goals constructor
    · rintro rfl; exact ⟨rfl, by omega⟩
    · rintro ⟨rfl, _⟩; rfl

lemma adj_z1_iff (g : Γ) (v : Vert Γ m) :
    (fruchtGraph s).Adj (.z1 g) v ↔
      v = .tri ⟨0, by omega⟩ .c g ∨
      v = .tri ⟨3, by omega⟩ .c g ∨
      v = .tri ⟨5 + 3 * m, by omega⟩ .b g := by
  constructor
  · rintro (⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨i, p, h, rfl, heq⟩)
    · cases h
    · cases h
    · rw [eq_comm, extNbr_eq_z1_iff] at heq
      rcases heq with ⟨rfl, ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩⟩
      · exact Or.inl (by simp [Fin.ext_iff, hi])
      · exact Or.inr (Or.inl (by simp [Fin.ext_iff, hi]))
      · exact Or.inr (Or.inr (by simp [Fin.ext_iff, hi]))
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (Or.inr ⟨⟨0, by omega⟩, .c, g, rfl, by simp [extNbr]⟩)
    · exact Or.inr (Or.inr ⟨⟨3, by omega⟩, .c, g, rfl, by simp [extNbr]⟩)
    · exact Or.inr (Or.inr ⟨⟨5 + 3 * m, by omega⟩, .b, g, rfl, by simp [extNbr]⟩)

lemma extNbr_eq_z2_iff (i : Fin (6 + 3 * m)) (p : TriPos) (h g : Γ) :
    extNbr s i p h = .z2 g ↔
      h = g ∧ p = .c ∧ (i.1 = 1 ∨ i.1 = 4 ∨ i.1 = 5 + 3 * m) := by
  cases p <;> simp only [extNbr]
  · split_ifs <;> simp
  · split_ifs <;> simp
  · split_ifs <;> simp <;> try omega
    all_goals constructor
    · rintro rfl; exact ⟨rfl, by omega⟩
    · rintro ⟨rfl, _⟩; rfl

lemma adj_z2_iff (g : Γ) (v : Vert Γ m) :
    (fruchtGraph s).Adj (.z2 g) v ↔
      v = .tri ⟨1, by omega⟩ .c g ∨
      v = .tri ⟨4, by omega⟩ .c g ∨
      v = .tri ⟨5 + 3 * m, by omega⟩ .c g := by
  constructor
  · rintro (⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨i, p, h, rfl, heq⟩)
    · cases h
    · cases h
    · rw [eq_comm, extNbr_eq_z2_iff] at heq
      rcases heq with ⟨rfl, rfl, hi | hi | hi⟩
      · exact Or.inl (by simp [Fin.ext_iff, hi])
      · exact Or.inr (Or.inl (by simp [Fin.ext_iff, hi]))
      · exact Or.inr (Or.inr (by simp [Fin.ext_iff, hi]))
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (Or.inr ⟨⟨1, by omega⟩, .c, g, rfl, by simp [extNbr]⟩)
    · exact Or.inr (Or.inr ⟨⟨4, by omega⟩, .c, g, rfl, by simp [extNbr]⟩)
    · exact Or.inr (Or.inr ⟨⟨5 + 3 * m, by omega⟩, .c, g, rfl, by simp [extNbr]; split_ifs <;> omega⟩)

lemma extNbr_eq_w_iff (i : Fin (6 + 3 * m)) (p : TriPos) (h : Γ) (k : Fin m) (g : Γ) :
    extNbr s i p h = .w k g ↔
      p = .c ∧
      ((i.1 = 5 + 3 * k.1 ∧ h = g) ∨
       (i.1 = 6 + 3 * k.1 ∧ h = g) ∨
       (i.1 = 7 + 3 * k.1 ∧ h = g * s k)) := by
  cases p <;> simp only [extNbr]
  · split_ifs <;> simp
  · split_ifs <;> simp
  · split_ifs with h0 h1 h2 h3 h4 hl hmod
    all_goals try (simp; omega)
    · simp only [Vert.w.injEq, Fin.ext_iff, true_and]
      constructor
      · rintro ⟨hk, rfl⟩
        exact Or.inr (Or.inr ⟨by omega, by simp⟩)
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, rfl⟩)
        · omega
        · omega
        · exact ⟨by omega, by simp⟩
    · simp only [Vert.w.injEq, Fin.ext_iff, true_and]
      constructor
      · rintro ⟨hk, rfl⟩
        by_cases hm0 : (i.1 - 5) % 3 = 0
        · exact Or.inl ⟨by omega, rfl⟩
        · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
      · rintro (⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, _⟩)
        · exact ⟨by omega, rfl⟩
        · exact ⟨by omega, rfl⟩
        · omega

lemma adj_w_iff (k : Fin m) (g : Γ) (v : Vert Γ m) :
    (fruchtGraph s).Adj (.w k g) v ↔
      v = .tri ⟨5 + 3 * k.1, by omega⟩ .c g ∨
      v = .tri ⟨6 + 3 * k.1, by omega⟩ .c g ∨
      v = .tri ⟨7 + 3 * k.1, by omega⟩ .c (g * s k) := by
  constructor
  · rintro (⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨i, p, h, rfl, heq⟩)
    · cases h
    · cases h
    · rw [eq_comm, extNbr_eq_w_iff] at heq
      rcases heq with ⟨rfl, ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩⟩
      · exact Or.inl (by simp [Fin.ext_iff, hi])
      · exact Or.inr (Or.inl (by simp [Fin.ext_iff, hi]))
      · exact Or.inr (Or.inr (by simp [Fin.ext_iff, hi]))
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (Or.inr ⟨⟨5 + 3 * k.1, by omega⟩, .c, g, rfl,
        (extNbr_eq_w_iff s _ _ _ _ _).2 ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩)
    · exact Or.inr (Or.inr ⟨⟨6 + 3 * k.1, by omega⟩, .c, g, rfl,
        (extNbr_eq_w_iff s _ _ _ _ _).2 ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩)
    · exact Or.inr (Or.inr ⟨⟨7 + 3 * k.1, by omega⟩, .c, g * s k, rfl,
        (extNbr_eq_w_iff s _ _ _ _ _).2 ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩⟩)

lemma ncard_triple {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Set α).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac]),
      Set.ncard_insert_of_notMem (by simp [hbc]), Set.ncard_singleton]

lemma neighborSet_tri (i : Fin (6 + 3 * m)) (p : TriPos) (g : Γ) :
    ((fruchtGraph s).neighborSet (.tri i p g)).ncard = 3 := by
  have hne : ∀ q, extNbr s i p g ≠ .tri i q g := fun q h => extNbr_ne_same_tri s h rfl
  cases p
  · have hset : (fruchtGraph s).neighborSet (.tri i .a g) =
        {.tri i .b g, .tri i .c g, extNbr s i .a g} := by
      ext v; simp only [mem_neighborSet, adj_tri_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨q, hq, rfl⟩ | rfl)
        · cases q with | a => exact (hq rfl).elim | b => exact Or.inl rfl | c => exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact Or.inl ⟨.b, by decide, rfl⟩
        · exact Or.inl ⟨.c, by decide, rfl⟩
        · exact Or.inr rfl
    rw [hset]
    exact ncard_triple (by simp) (hne .b).symm (hne .c).symm
  · have hset : (fruchtGraph s).neighborSet (.tri i .b g) =
        {.tri i .a g, .tri i .c g, extNbr s i .b g} := by
      ext v; simp only [mem_neighborSet, adj_tri_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨q, hq, rfl⟩ | rfl)
        · cases q with | a => exact Or.inl rfl | b => exact (hq rfl).elim | c => exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact Or.inl ⟨.a, by decide, rfl⟩
        · exact Or.inl ⟨.c, by decide, rfl⟩
        · exact Or.inr rfl
    rw [hset]
    exact ncard_triple (by simp) (hne .a).symm (hne .c).symm
  · have hset : (fruchtGraph s).neighborSet (.tri i .c g) =
        {.tri i .a g, .tri i .b g, extNbr s i .c g} := by
      ext v; simp only [mem_neighborSet, adj_tri_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨q, hq, rfl⟩ | rfl)
        · cases q with | a => exact Or.inl rfl | b => exact Or.inr (Or.inl rfl) | c => exact (hq rfl).elim
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact Or.inl ⟨.a, by decide, rfl⟩
        · exact Or.inl ⟨.b, by decide, rfl⟩
        · exact Or.inr rfl
    rw [hset]
    exact ncard_triple (by simp) (hne .a).symm (hne .b).symm

lemma fruchtGraph_ncard_neighborSet (v : Vert Γ m) :
    ((fruchtGraph s).neighborSet v).ncard = 3 := by
  cases v with
  | tri i p g => exact neighborSet_tri s i p g
  | z1 g =>
    have hset : (fruchtGraph s).neighborSet (.z1 g) =
        {.tri ⟨0, by omega⟩ .c g, .tri ⟨3, by omega⟩ .c g, .tri ⟨5 + 3 * m, by omega⟩ .b g} := by
      ext v; simp [mem_neighborSet, adj_z1_iff]
    rw [hset]
    exact ncard_triple (by simp [Fin.ext_iff]) (by simp) (by simp)
  | z2 g =>
    have hset : (fruchtGraph s).neighborSet (.z2 g) =
        {.tri ⟨1, by omega⟩ .c g, .tri ⟨4, by omega⟩ .c g, .tri ⟨5 + 3 * m, by omega⟩ .c g} := by
      ext v; simp [mem_neighborSet, adj_z2_iff]
    rw [hset]
    exact ncard_triple (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega)
      (by simp [Fin.ext_iff]; omega)
  | w k g =>
    have hset : (fruchtGraph s).neighborSet (.w k g) =
        {.tri ⟨5 + 3 * k.1, by omega⟩ .c g, .tri ⟨6 + 3 * k.1, by omega⟩ .c g,
         .tri ⟨7 + 3 * k.1, by omega⟩ .c (g * s k)} := by
      ext v; simp [mem_neighborSet, adj_w_iff]
    rw [hset]
    exact ncard_triple (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])

/-- Left multiplication by `h : Γ` on `Vert Γ m`. -/
def mulLeft (h : Γ) : Vert Γ m → Vert Γ m
  | .tri i p g => .tri i p (h * g)
  | .z1 g => .z1 (h * g)
  | .z2 g => .z2 (h * g)
  | .w k g => .w k (h * g)

lemma mulLeft_extNbr (h : Γ) (i : Fin (6 + 3 * m)) (p : TriPos) (g : Γ) :
    mulLeft h (extNbr s i p g) = extNbr s i p (h * g) := by
  cases p <;> simp only [extNbr]
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · split_ifs <;> simp [mulLeft, mul_assoc]

/-- Left multiplication by `h : Γ` as an automorphism of `fruchtGraph s`. -/
def mulLeftIso (h : Γ) : fruchtGraph s ≃g fruchtGraph s where
  toFun := mulLeft h
  invFun := mulLeft h⁻¹
  left_inv := by rintro (_ | _ | _ | _) <;> simp [mulLeft]
  right_inv := by rintro (_ | _ | _ | _) <;> simp [mulLeft]
  map_rel_iff' := by
    intro u v
    constructor
    · intro hadj
      rcases hadj with (⟨i, p, q, g, hu, hv, hpq⟩ | ⟨i, p, g, hu, hv⟩ | ⟨i, p, g, hv, hu⟩)
      · cases u <;> cases v <;> simp only [mulLeft] at hu hv <;> try cases hu <;> try cases hv
        exact Or.inl ⟨_, _, _, _, rfl, mul_left_cancel (by assumption) ▸ rfl, hpq⟩
      · cases u <;> simp only [mulLeft] at hu <;> try cases hu
        have hv' : mulLeft h v = mulLeft h (extNbr s _ _ _) := by
          rw [mulLeft_extNbr]; exact hv
        have hveq : v = extNbr s _ _ _ := by
          have := congrArg (mulLeft h⁻¹) hv'
          cases v <;> cases extNbr s _ _ _ <;> simp [mulLeft] at this ⊢ <;> exact this
        exact Or.inr (Or.inl ⟨_, _, _, rfl, hveq⟩)
      · cases v <;> simp only [mulLeft] at hv <;> try cases hv
        have hu' : mulLeft h u = mulLeft h (extNbr s _ _ _) := by
          rw [mulLeft_extNbr]; exact hu
        have hueq : u = extNbr s _ _ _ := by
          have := congrArg (mulLeft h⁻¹) hu'
          cases u <;> cases extNbr s _ _ _ <;> simp [mulLeft] at this ⊢ <;> exact this
        exact Or.inr (Or.inr ⟨_, _, _, rfl, hueq⟩)
    · rintro (⟨i, p, q, g, rfl, rfl, hpq⟩ | ⟨i, p, g, rfl, rfl⟩ | ⟨i, p, g, rfl, rfl⟩)
      · exact Or.inl ⟨i, p, q, h * g, rfl, rfl, hpq⟩
      · exact Or.inr (Or.inl ⟨i, p, h * g, rfl, mulLeft_extNbr s h i p g⟩)
      · exact Or.inr (Or.inr ⟨i, p, h * g, rfl, mulLeft_extNbr s h i p g⟩)

/-- The left regular action `Γ →* (fruchtGraph s ≃g fruchtGraph s)`. -/
def mulLeftHom : Γ →* (fruchtGraph s ≃g fruchtGraph s) where
  toFun := mulLeftIso s
  map_one' := by ext v; cases v <;> simp [mulLeftIso, mulLeft]
  map_mul' h₁ h₂ := by ext v; cases v <;> simp [mulLeftIso, mulLeft, mul_assoc]

lemma mulLeftHom_injective : Function.Injective (mulLeftHom s) := by
  intro h₁ h₂ heq
  have h := congrArg (fun φ => φ (.z1 1)) heq
  simpa [mulLeftHom, mulLeftIso, mulLeft] using h

/-- A vertex lies in a triangle of `X`. -/
def InTriangle {V : Type*} (X : SimpleGraph V) (v : V) : Prop :=
  ∃ u w, X.Adj v u ∧ X.Adj v w ∧ X.Adj u w

lemma not_adj_of_extNbr_eq {u v w : Vert Γ m} (hu : ¬ w.isTri)
    (h1 : ∃ i p g, u = .tri i p g ∧ extNbr s i p g = w)
    (h2 : ∃ j q h, v = .tri j q h ∧ extNbr s j q h = w)
    (hne : ∀ i p q g, u = .tri i p g → v = .tri i q g → False) :
    ¬ (fruchtGraph s).Adj u v := by
  rcases h1 with ⟨i, p, g, rfl, he1⟩
  rcases h2 with ⟨j, q, h, rfl, he2⟩
  rw [adj_tri_iff]
  rintro (⟨q', _, hveq⟩ | hveq)
  · cases hveq; exact hne i p q' g rfl rfl
  · rw [he1] at hveq; subst hveq; exact hu trivial

lemma inTriangle_iff_isTri (v : Vert Γ m) :
    InTriangle (fruchtGraph s) v ↔ v.isTri := by
  constructor
  · rintro ⟨u, w, hvu, hvw, huw⟩
    cases v with
    | tri _ _ _ => trivial
    | z1 g =>
      rw [adj_z1_iff] at hvu hvw
      have hne : u ≠ w := (fruchtGraph s).ne_of_adj huw
      rcases hvu with rfl | rfl | rfl <;> rcases hvw with rfl | rfl | rfl
      all_goals try exact (hne rfl).elim
      all_goals
        rw [adj_tri_iff] at huw
        rcases huw with ⟨_, _, h⟩ | h <;> simp [extNbr, Fin.ext_iff] at h <;> omega
    | z2 g =>
      rw [adj_z2_iff] at hvu hvw
      have hne : u ≠ w := (fruchtGraph s).ne_of_adj huw
      rcases hvu with rfl | rfl | rfl <;> rcases hvw with rfl | rfl | rfl
      all_goals try exact (hne rfl).elim
      all_goals
        rw [adj_tri_iff] at huw
        rcases huw with ⟨_, _, h⟩ | h
        · simp [Fin.ext_iff] at h; omega
        · simp only [extNbr] at h; split_ifs at h <;> cases h
    | w k g =>
      rw [adj_w_iff] at hvu hvw
      have hne : u ≠ w := (fruchtGraph s).ne_of_adj huw
      rcases hvu with rfl | rfl | rfl <;> rcases hvw with rfl | rfl | rfl
      all_goals try exact (hne rfl).elim
      all_goals
        rw [adj_tri_iff] at huw
        rcases huw with ⟨_, _, h⟩ | h
        · simp [Fin.ext_iff] at h; omega
        · simp only [extNbr] at h; split_ifs at h <;> cases h
  · intro hv
    cases v with
    | tri i p g =>
      cases p
      · exact ⟨.tri i .b g, .tri i .c g,
          Or.inl ⟨i, .a, .b, g, rfl, rfl, by decide⟩,
          Or.inl ⟨i, .a, .c, g, rfl, rfl, by decide⟩,
          Or.inl ⟨i, .b, .c, g, rfl, rfl, by decide⟩⟩
      · exact ⟨.tri i .a g, .tri i .c g,
          Or.inl ⟨i, .b, .a, g, rfl, rfl, by decide⟩,
          Or.inl ⟨i, .b, .c, g, rfl, rfl, by decide⟩,
          Or.inl ⟨i, .a, .c, g, rfl, rfl, by decide⟩⟩
      · exact ⟨.tri i .a g, .tri i .b g,
          Or.inl ⟨i, .c, .a, g, rfl, rfl, by decide⟩,
          Or.inl ⟨i, .c, .b, g, rfl, rfl, by decide⟩,
          Or.inl ⟨i, .a, .b, g, rfl, rfl, by decide⟩⟩
    | z1 _ => exact hv.elim
    | z2 _ => exact hv.elim
    | w _ _ => exact hv.elim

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
    · exact (fruchtGraph s).loopless _ (heq ▸ h2)

lemma no_common_neighbor_extNbr (i : Fin (6 + 3 * m)) (p : TriPos) (g : Γ) :
    ¬ ∃ t, (fruchtGraph s).Adj (.tri i p g) t ∧ (fruchtGraph s).Adj (extNbr s i p g) t := by
  rintro ⟨t, h1, h2⟩
  rw [adj_tri_iff] at h1
  rcases h1 with ⟨r, hrp, rfl⟩ | rfl
  · cases heq : extNbr s i p g with
    | tri j q h =>
      rw [heq] at h2
      have ⟨hij, _⟩ := same_tri_of_common_neighbor s
        (Or.inr (Or.inl ⟨i, p, g, rfl, heq⟩)) ⟨.tri i r g, Or.inl ⟨i, p, r, g, rfl, rfl, hrp.symm⟩, h2⟩
      exact extNbr_ne_same_tri s heq hij
    | z1 g' =>
      rw [heq] at h2
      have h1' : (fruchtGraph s).Adj (.z1 g') (.tri i p g) :=
        Or.inr (Or.inr ⟨i, p, g, rfl, heq.symm⟩)
      rw [adj_z1_iff] at h1' h2
      rcases h1' with h1' | h1' | h1' <;> rcases h2 with h2 | h2 | h2 <;>
        cases h1' <;> cases h2 <;> first | exact hrp rfl | (simp [Fin.ext_iff] at *; omega)
    | z2 g' =>
      rw [heq] at h2
      have h1' : (fruchtGraph s).Adj (.z2 g') (.tri i p g) :=
        Or.inr (Or.inr ⟨i, p, g, rfl, heq.symm⟩)
      rw [adj_z2_iff] at h1' h2
      rcases h1' with h1' | h1' | h1' <;> rcases h2 with h2 | h2 | h2 <;>
        cases h1' <;> cases h2 <;> first | exact hrp rfl | (simp [Fin.ext_iff] at *; omega)
    | w k g' =>
      rw [heq] at h2
      have h1' : (fruchtGraph s).Adj (.w k g') (.tri i p g) :=
        Or.inr (Or.inr ⟨i, p, g, rfl, heq.symm⟩)
      rw [adj_w_iff] at h1' h2
      rcases h1' with h1' | h1' | h1' <;> rcases h2 with h2 | h2 | h2 <;>
        cases h1' <;> cases h2 <;> first | exact hrp rfl | (simp [Fin.ext_iff] at *; omega)
  · exact (fruchtGraph s).loopless _ h2

lemma all_extNbr_isTri_iff (i : Fin (6 + 3 * m)) (g : Γ) :
    (∀ p, (extNbr s i p g).isTri) ↔ i.1 = 2 := by
  constructor
  · intro hall
    have hc := hall .c
    simp only [extNbr] at hc
    split_ifs at hc <;> first | assumption | exact hc.elim
  · intro hi p
    cases p <;> simp only [extNbr]
    · split_ifs <;> trivial
    · split_ifs with hlt
      · trivial
      · omega
    · split_ifs <;> first | trivial | omega

section Aut

variable {s} (φ : fruchtGraph s ≃g fruchtGraph s)

lemma map_inTriangle (v : Vert Γ m) :
    InTriangle (fruchtGraph s) (φ v) ↔ InTriangle (fruchtGraph s) v := by
  constructor
  · rintro ⟨u, w, h1, h2, h3⟩
    exact ⟨φ.symm u, φ.symm w, by simpa using φ.symm.map_rel_iff.2 h1,
      by simpa using φ.symm.map_rel_iff.2 h2, φ.symm.map_rel_iff.2 h3⟩
  · rintro ⟨u, w, h1, h2, h3⟩
    exact ⟨φ u, φ w, φ.map_rel_iff.2 h1, φ.map_rel_iff.2 h2, φ.map_rel_iff.2 h3⟩

lemma map_isTri (v : Vert Γ m) : (φ v).isTri ↔ v.isTri := by
  rw [← inTriangle_iff_isTri s, ← inTriangle_iff_isTri s, map_inTriangle]

lemma map_tri_exists (i : Fin (6 + 3 * m)) (p : TriPos) (g : Γ) :
    ∃ j q h, φ (.tri i p g) = .tri j q h := by
  have h : (φ (.tri i p g)).isTri := (map_isTri φ _).2 trivial
  cases hφ : φ (.tri i p g) with
  | tri j q h' => exact ⟨j, q, h', rfl⟩
  | z1 _ => rw [hφ] at h; exact h.elim
  | z2 _ => rw [hφ] at h; exact h.elim
  | w _ _ => rw [hφ] at h; exact h.elim

lemma map_extNbr {i j : Fin (6 + 3 * m)} {p q : TriPos} {g h : Γ}
    (hφ : φ (.tri i p g) = .tri j q h) :
    φ (extNbr s i p g) = extNbr s j q h := by
  have hadj : (fruchtGraph s).Adj (.tri j q h) (φ (extNbr s i p g)) := by
    rw [← hφ]; exact φ.map_rel_iff.2 (Or.inr (Or.inl ⟨i, p, g, rfl, rfl⟩))
  rw [adj_tri_iff] at hadj
  rcases hadj with ⟨r, hrq, hveq⟩ | hveq
  · exfalso
    obtain ⟨r', hr'q, hr'r⟩ : ∃ r' : TriPos, r' ≠ q ∧ r' ≠ r := by
      cases q <;> cases r <;> first | exact (hrq rfl).elim | exact ⟨.a, by decide, by decide⟩
        | exact ⟨.b, by decide, by decide⟩ | exact ⟨.c, by decide, by decide⟩
    refine no_common_neighbor_extNbr s i p g ⟨φ.symm (.tri j r' h), ?_, ?_⟩
    · have : (fruchtGraph s).Adj (φ (.tri i p g)) (.tri j r' h) := by
        rw [hφ]; exact Or.inl ⟨j, q, r', h, rfl, rfl, hr'q.symm⟩
      simpa using φ.symm.map_rel_iff.2 this
    · have : (fruchtGraph s).Adj (φ (extNbr s i p g)) (.tri j r' h) := by
        rw [hveq]; exact Or.inl ⟨j, r, r', h, rfl, rfl, hr'r.symm⟩
      simpa using φ.symm.map_rel_iff.2 this
  · exact hveq

lemma map_tri_same_block {i j₁ j₂ : Fin (6 + 3 * m)} {p₁ p₂ q₁ q₂ : TriPos} {g h₁ h₂ : Γ}
    (h1 : φ (.tri i p₁ g) = .tri j₁ q₁ h₁) (h2 : φ (.tri i p₂ g) = .tri j₂ q₂ h₂) :
    j₁ = j₂ ∧ h₁ = h₂ := by
  by_cases hp : p₁ = p₂
  · subst hp; rw [h1] at h2; cases h2; exact ⟨rfl, rfl⟩
  · obtain ⟨p₃, hp₃1, hp₃2⟩ : ∃ p₃ : TriPos, p₃ ≠ p₁ ∧ p₃ ≠ p₂ := by
      cases p₁ <;> cases p₂ <;> first | exact (hp rfl).elim | exact ⟨.a, by decide, by decide⟩
        | exact ⟨.b, by decide, by decide⟩ | exact ⟨.c, by decide, by decide⟩
    apply same_tri_of_common_neighbor s
    · rw [← h1, ← h2]; exact φ.map_rel_iff.2 (Or.inl ⟨i, p₁, p₂, g, rfl, rfl, hp⟩)
    · refine ⟨φ (.tri i p₃ g), ?_, ?_⟩
      · rw [← h1]; exact φ.map_rel_iff.2 (Or.inl ⟨i, p₁, p₃, g, rfl, rfl, hp₃1.symm⟩)
      · rw [← h2]; exact φ.map_rel_iff.2 (Or.inl ⟨i, p₂, p₃, g, rfl, rfl, hp₃2.symm⟩)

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
    have hpre := map_tri_exists φ.symm j r h
    rcases hpre with ⟨i', p', g', hpre⟩
    have hφ' : φ (.tri i' p' g') = .tri j r h := by
      have := congrArg φ hpre; simpa using this
    have ⟨hi', hg'⟩ := map_tri_same_block φ.symm
      (show φ.symm (.tri j q h) = .tri ⟨2, by omega⟩ p g by simp [← hφ]) hpre
    subst hi'; subst hg'
    rw [← map_extNbr φ hφ', map_isTri]
    exact (all_extNbr_isTri_iff s ⟨2, by omega⟩ g).2 rfl p'
  have hj2 : j = ⟨2, by omega⟩ := Fin.ext ((all_extNbr_isTri_iff s j h).1 hall)
  subst hj2; rw [hgrp]; exact ⟨q, hφ⟩

/-- Helper: `T₀(g)` and `T₁(g)` are adjacent, whereas `T₃(g)` is adjacent to neither. -/
lemma map_tri_two_b (g : Γ) :
    φ (.tri ⟨2, by omega⟩ .b g) = .tri ⟨2, by omega⟩ .b (grpMap φ g) := by
  obtain ⟨q, hφ⟩ := map_tri_two_idx φ .b g
  have hne_a : q ≠ .a := by
    intro hqa; subst hqa
    -- `extNbr 2 .a = tri 1 .b`, and `T₁` is adjacent to `T₀` via `tri 1 .a ~ tri 0 .b`
    -- Pull back the edge `tri 1 .a (grpMap φ g) ~ tri 0 .b (grpMap φ g)` via `φ.symm`
    have he1 : φ (.tri ⟨3, by omega⟩ .a g) = .tri ⟨1, by omega⟩ .b (grpMap φ g) := by
      have := map_extNbr φ hφ; simpa [extNbr] using this
    obtain ⟨j, r, h, hφ'⟩ := map_tri_exists φ.symm ⟨1, by omega⟩ .a (grpMap φ g)
    have ⟨hj, hh⟩ := map_tri_same_block φ.symm
      (show φ.symm (.tri ⟨1, by omega⟩ .b (grpMap φ g)) = .tri ⟨3, by omega⟩ .a g by
        simp [← he1]) hφ'
    subst hj; subst hh
    have he2 : φ.symm (.tri ⟨0, by omega⟩ .b (grpMap φ g)) = extNbr s ⟨3, by omega⟩ r g := by
      have := map_extNbr φ.symm hφ'; simpa [extNbr] using this
    -- `tri 0 .a (grpMap φ g)` is in the same triangle as `tri 0 .b (grpMap φ g)`,
    -- and `extNbr 0 .a = tri 2 .c`, so `φ.symm (tri 0 .a (grpMap φ g))` has `extNbr` in `T₂(g)`
    obtain ⟨j₀, r₀, h₀, hφ₀⟩ := map_tri_exists φ.symm ⟨0, by omega⟩ .a (grpMap φ g)
    have ⟨hj₀, hh₀⟩ : j₀ = ⟨3, by omega⟩ ∧ h₀ = g := by
      -- Actually `extNbr 3 r g` must be in `T_{j₀}(h₀)`, and `extNbr j₀ r₀ h₀` is in `T₂(g)`
      -- Simpler: check all 3 cases for `r : TriPos`!
      exfalso
      cases r with
      | a =>
        have : φ.symm (.tri ⟨1, by omega⟩ .b (grpMap φ g)) = φ.symm (.tri ⟨1, by omega⟩ .a (grpMap φ g)) := by
          rw [hφ']; simp [← he1]
        have := φ.symm.injective this; cases this
      | b =>
        simp only [extNbr] at he2
        have ⟨hj0, hh0⟩ := map_tri_same_block φ.symm hφ₀
          (show φ.symm (.tri ⟨0, by omega⟩ .b (grpMap φ g)) = .tri ⟨4, by omega⟩ .a g by
            simpa using he2)
        subst hj0; subst hh0
        have he3 : φ.symm (.tri ⟨2, by omega⟩ .c (grpMap φ g)) = extNbr s ⟨4, by omega⟩ r₀ g := by
          have := map_extNbr φ.symm hφ₀; simpa [extNbr] using this
        obtain ⟨q', hq'⟩ := map_tri_two_idx φ.symm .c (grpMap φ g)
        -- `φ.symm (tri 2 .c (grpMap φ g))` is in `T₂(g)`!
        have heq : φ.symm (.tri ⟨2, by omega⟩ .c (grpMap φ g)) =
            .tri ⟨2, by omega⟩ q' (grpMap φ.symm (grpMap φ g)) := hq'
        rw [he3] at heq
        cases r₀ <;> simp only [extNbr] at heq <;>
          first | cases heq | (split_ifs at heq <;> cases heq <;> omega)
      | c =>
        simp only [extNbr] at he2
        have : (φ.symm (.tri ⟨0, by omega⟩ .b (grpMap φ g))).isTri := (map_isTri φ.symm _).2 trivial
        rw [he2] at this; exact this
    exact (by omega : (3 : ℕ) ≠ 0) (by cases hj₀; rfl)
  have hne_c : q ≠ .c := by
    intro hqc; subst hqc
    have he1 : φ (.tri ⟨3, by omega⟩ .a g) = .tri ⟨0, by omega⟩ .a (grpMap φ g) := by
      have := map_extNbr φ hφ; simpa [extNbr] using this
    obtain ⟨j, r, h, hφ'⟩ := map_tri_exists φ.symm ⟨0, by omega⟩ .b (grpMap φ g)
    have ⟨hj, hh⟩ := map_tri_same_block φ.symm
      (show φ.symm (.tri ⟨0, by omega⟩ .a (grpMap φ g)) = .tri ⟨3, by omega⟩ .a g by
        simp [← he1]) hφ'
    subst hj; subst hh
    have he2 : φ.symm (.tri ⟨1, by omega⟩ .a (grpMap φ g)) = extNbr s ⟨3, by omega⟩ r g := by
      have := map_extNbr φ.symm hφ'; simpa [extNbr] using this
    obtain ⟨j₁, r₁, h₁, hφ₁⟩ := map_tri_exists φ.symm ⟨1, by omega⟩ .b (grpMap φ g)
    cases r with
    | a =>
      have : φ.symm (.tri ⟨0, by omega⟩ .a (grpMap φ g)) = φ.symm (.tri ⟨0, by omega⟩ .b (grpMap φ g)) := by
        rw [hφ']; simp [← he1]
      have := φ.symm.injective this; cases this
    | b =>
      simp only [extNbr] at he2
      have ⟨hj1, hh1⟩ := map_tri_same_block φ.symm hφ₁
        (show φ.symm (.tri ⟨1, by omega⟩ .a (grpMap φ g)) = .tri ⟨4, by omega⟩ .a g by
          simpa using he2)
      subst hj1; subst hh1
      have he3 : φ.symm (.tri ⟨2, by omega⟩ .a (grpMap φ g)) = extNbr s ⟨4, by omega⟩ r₁ g := by
        have := map_extNbr φ.symm hφ₁; simpa [extNbr] using this
      obtain ⟨q', hq'⟩ := map_tri_two_idx φ.symm .a (grpMap φ g)
      rw [he3] at hq'
      cases r₁ <;> simp only [extNbr] at hq' <;>
        first | cases hq' | (split_ifs at hq' <;> cases hq' <;> omega)
    | c =>
      simp only [extNbr] at he2
      have : (φ.symm (.tri ⟨1, by omega⟩ .a (grpMap φ g))).isTri := (map_isTri φ.symm _).2 trivial
      rw [he2] at this; exact this
  cases q with
  | a => exact (hne_a rfl).elim
  | b => exact hφ
  | c => exact (hne_c rfl).elim

lemma map_tri_step {n : ℕ} (hn3 : 3 ≤ n) (hn : n < 5 + 3 * m) (g : Γ)
    (ha : φ (.tri ⟨n, by omega⟩ .a g) = .tri ⟨n, by omega⟩ .a (grpMap φ g)) :
    φ (.tri ⟨n, by omega⟩ .b g) = .tri ⟨n, by omega⟩ .b (grpMap φ g) ∧
    φ (.tri ⟨n, by omega⟩ .c g) = .tri ⟨n, by omega⟩ .c (grpMap φ g) ∧
    φ (.tri ⟨n + 1, by omega⟩ .a g) = .tri ⟨n + 1, by omega⟩ .a (grpMap φ g) := by
  obtain ⟨jb, qb, hb, hφb⟩ := map_tri_exists φ ⟨n, by omega⟩ .b g
  have ⟨hjb, hhb⟩ := map_tri_same_block φ hφb ha
  subst hjb; subst hhb
  have hqb_a : qb ≠ .a := by
    intro h; subst h; rw [← ha] at hφb; cases φ.injective hφb
  have hqb_c : qb ≠ .c := by
    intro h; subst h
    have htri : (extNbr s ⟨n, by omega⟩ .b g).isTri := by
      simp only [extNbr]; split_ifs <;> [trivial; omega]
    have htri' : (extNbr s ⟨n, by omega⟩ .c (grpMap φ g)).isTri := by
      rw [← map_extNbr φ hφb, map_isTri]; exact htri
    simp only [extNbr] at htri'
    split_ifs at htri' <;> first | omega | exact htri'
  have hqb : qb = .b := by cases qb <;> first | rfl | exact (hqb_a rfl).elim | exact (hqb_c rfl).elim
  subst hqb
  obtain ⟨jc, qc, hc, hφc⟩ := map_tri_exists φ ⟨n, by omega⟩ .c g
  have ⟨hjc, hhc⟩ := map_tri_same_block φ hφc ha
  subst hjc; subst hhc
  have hqc_a : qc ≠ .a := by
    intro h; subst h; rw [← ha] at hφc; cases φ.injective hφc
  have hqc_b : qc ≠ .b := by
    intro h; subst h; rw [← hφb] at hφc; cases φ.injective hφc
  have hqc : qc = .c := by cases qc <;> first | rfl | exact (hqc_a rfl).elim | exact (hqc_b rfl).elim
  subst hqc
  have hnext : φ (.tri ⟨n + 1, by omega⟩ .a g) = .tri ⟨n + 1, by omega⟩ .a (grpMap φ g) := by
    have := map_extNbr φ hφb
    simpa [extNbr, show n + 1 < 6 + 3 * m by omega] using this
  exact ⟨hφb, hφc, hnext⟩

lemma map_tri_chain_a (n : ℕ) (hn3 : 3 ≤ n) (hn : n < 6 + 3 * m) (g : Γ) :
    φ (.tri ⟨n, hn⟩ .a g) = .tri ⟨n, hn⟩ .a (grpMap φ g) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 2
    · subst hk
      have := map_extNbr φ (map_tri_two_b φ g)
      simpa [extNbr] using this
    · exact (map_tri_step φ (by omega) (by omega) g (ih (by omega) (by omega))).2.2

lemma map_tri_chain_b (n : ℕ) (hn3 : 3 ≤ n) (hn : n < 5 + 3 * m) (g : Γ) :
    φ (.tri ⟨n, by omega⟩ .b g) = .tri ⟨n, by omega⟩ .b (grpMap φ g) :=
  (map_tri_step φ hn3 hn g (map_tri_chain_a φ n hn3 (by omega) g)).1

lemma map_tri_chain_c (n : ℕ) (hn3 : 3 ≤ n) (hn : n < 5 + 3 * m) (g : Γ) :
    φ (.tri ⟨n, by omega⟩ .c g) = .tri ⟨n, by omega⟩ .c (grpMap φ g) :=
  (map_tri_step φ hn3 hn g (map_tri_chain_a φ n hn3 (by omega) g)).2.1

lemma map_z1 (g : Γ) : φ (.z1 g) = .z1 (grpMap φ g) := by
  have := map_extNbr φ (map_tri_chain_c φ 3 (by omega) (by omega) g)
  simpa [extNbr] using this

lemma map_z2 (g : Γ) : φ (.z2 g) = .z2 (grpMap φ g) := by
  have := map_extNbr φ (map_tri_chain_c φ 4 (by omega) (by omega) g)
  simpa [extNbr] using this

lemma map_w (k : Fin m) (g : Γ) : φ (.w k g) = .w k (grpMap φ g) := by
  have h5 := map_tri_chain_c φ (5 + 3 * k.1) (by omega) (by omega) g
  have := map_extNbr φ h5
  have he1 : extNbr s ⟨5 + 3 * k.1, by omega⟩ .c g = .w k g :=
    (extNbr_eq_w_iff s _ _ _ _ _).2 ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  have he2 : extNbr s ⟨5 + 3 * k.1, by omega⟩ .c (grpMap φ g) = .w k (grpMap φ g) :=
    (extNbr_eq_w_iff s _ _ _ _ _).2 ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  rwa [he1, he2] at this

lemma grpMap_mul_s (k : Fin m) (g : Γ) : grpMap φ (g * s k) = grpMap φ g * s k := by
  have h7 := map_tri_chain_c φ (7 + 3 * k.1) (by omega) (by omega) (g * s k)
  have hadj : (fruchtGraph s).Adj (.w k g) (.tri ⟨7 + 3 * k.1, by omega⟩ .c (g * s k)) :=
    (adj_w_iff s k g _).2 (Or.inr (Or.inr rfl))
  have hadj' := φ.map_rel_iff.2 hadj
  rw [map_w, h7, adj_w_iff] at hadj'
  rcases hadj' with h | h | h
  · simp [Fin.ext_iff] at h
  · simp [Fin.ext_iff] at h
  · cases h; rfl

lemma map_tri_last_bc (g : Γ) :
    φ (.tri ⟨5 + 3 * m, by omega⟩ .b g) = .tri ⟨5 + 3 * m, by omega⟩ .b (grpMap φ g) ∧
    φ (.tri ⟨5 + 3 * m, by omega⟩ .c g) = .tri ⟨5 + 3 * m, by omega⟩ .c (grpMap φ g) := by
  have ha := map_tri_chain_a φ (5 + 3 * m) (by omega) (by omega) g
  obtain ⟨jb, qb, hb, hφb⟩ := map_tri_exists φ ⟨5 + 3 * m, by omega⟩ .b g
  have ⟨hjb, hhb⟩ := map_tri_same_block φ hφb ha
  subst hjb; subst hhb
  have hqb_a : qb ≠ .a := by
    intro h; subst h; rw [← ha] at hφb; cases φ.injective hφb
  have hqb_c : qb ≠ .c := by
    intro h; subst h
    have he := map_extNbr φ hφb
    have h1 : extNbr s ⟨5 + 3 * m, by omega⟩ .b g = .z1 g := by simp [extNbr]
    have h2 : extNbr s ⟨5 + 3 * m, by omega⟩ .c (grpMap φ g) = .z2 (grpMap φ g) := by
      simp only [extNbr]; split_ifs <;> first | rfl | omega
    rw [h1, h2, map_z1] at he; cases he
  have hqb : qb = .b := by cases qb <;> first | rfl | exact (hqb_a rfl).elim | exact (hqb_c rfl).elim
  subst hqb
  obtain ⟨jc, qc, hc, hφc⟩ := map_tri_exists φ ⟨5 + 3 * m, by omega⟩ .c g
  have ⟨hjc, hhc⟩ := map_tri_same_block φ hφc ha
  subst hjc; subst hhc
  have hqc_a : qc ≠ .a := by
    intro h; subst h; rw [← ha] at hφc; cases φ.injective hφc
  have hqc_b : qc ≠ .b := by
    intro h; subst h; rw [← hφb] at hφc; cases φ.injective hφc
  have hqc : qc = .c := by cases qc <;> first | rfl | exact (hqc_a rfl).elim | exact (hqc_b rfl).elim
  subst hqc
  exact ⟨hφb, hφc⟩

lemma map_tri_zero_c (g : Γ) :
    φ (.tri ⟨0, by omega⟩ .c g) = .tri ⟨0, by omega⟩ .c (grpMap φ g) := by
  have hadj : (fruchtGraph s).Adj (.z1 g) (.tri ⟨0, by omega⟩ .c g) :=
    (adj_z1_iff s g _).2 (Or.inl rfl)
  have hadj' := φ.map_rel_iff.2 hadj
  rw [map_z1, adj_z1_iff] at hadj'
  rcases hadj' with h | h | h
  · exact h
  · rw [← map_tri_chain_c φ 3 (by omega) (by omega) g] at h
    cases φ.injective h
  · rw [← (map_tri_last_bc φ g).1] at h
    cases φ.injective h

lemma map_tri_one_c (g : Γ) :
    φ (.tri ⟨1, by omega⟩ .c g) = .tri ⟨1, by omega⟩ .c (grpMap φ g) := by
  have hadj : (fruchtGraph s).Adj (.z2 g) (.tri ⟨1, by omega⟩ .c g) :=
    (adj_z2_iff s g _).2 (Or.inl rfl)
  have hadj' := φ.map_rel_iff.2 hadj
  rw [map_z2, adj_z2_iff] at hadj'
  rcases hadj' with h | h | h
  · exact h
  · rw [← map_tri_chain_c φ 4 (by omega) (by omega) g] at h
    cases φ.injective h
  · rw [← (map_tri_last_bc φ g).2] at h
    cases φ.injective h

lemma map_tri_zero_ab (g : Γ) :
    φ (.tri ⟨0, by omega⟩ .a g) = .tri ⟨0, by omega⟩ .a (grpMap φ g) ∧
    φ (.tri ⟨0, by omega⟩ .b g) = .tri ⟨0, by omega⟩ .b (grpMap φ g) := by
  have hc := map_tri_zero_c φ g
  obtain ⟨ja, qa, ha, hφa⟩ := map_tri_exists φ ⟨0, by omega⟩ .a g
  have ⟨hja, hha⟩ := map_tri_same_block φ hφa hc
  subst hja; subst hha
  have hqa_c : qa ≠ .c := by
    intro h; subst h; rw [← hc] at hφa; cases φ.injective hφa
  have hqa_b : qa ≠ .b := by
    intro h; subst h
    have he := map_extNbr φ hφa
    have h1 : extNbr s ⟨0, by omega⟩ .a g = .tri ⟨2, by omega⟩ .c g := by simp [extNbr]
    have h2 : extNbr s ⟨0, by omega⟩ .b (grpMap φ g) = .tri ⟨1, by omega⟩ .a (grpMap φ g) := by
      simp [extNbr]
    rw [h1, h2] at he
    obtain ⟨q2, hq2⟩ := map_tri_two_idx φ .c g
    rw [hq2] at he; cases he
  have hqa : qa = .a := by cases qa <;> first | rfl | exact (hqa_b rfl).elim | exact (hqa_c rfl).elim
  subst hqa
  obtain ⟨jb, qb, hb, hφb⟩ := map_tri_exists φ ⟨0, by omega⟩ .b g
  have ⟨hjb, hhb⟩ := map_tri_same_block φ hφb hc
  subst hjb; subst hhb
  have hqb_a : qb ≠ .a := by
    intro h; subst h; rw [← hφa] at hφb; cases φ.injective hφb
  have hqb_c : qb ≠ .c := by
    intro h; subst h; rw [← hc] at hφb; cases φ.injective hφb
  have hqb : qb = .b := by cases qb <;> first | rfl | exact (hqb_a rfl).elim | exact (hqb_c rfl).elim
  subst hqb
  exact ⟨hφa, hφb⟩

lemma map_tri_one_two_rest (g : Γ) :
    φ (.tri ⟨2, by omega⟩ .c g) = .tri ⟨2, by omega⟩ .c (grpMap φ g) ∧
    φ (.tri ⟨2, by omega⟩ .a g) = .tri ⟨2, by omega⟩ .a (grpMap φ g) ∧
    φ (.tri ⟨1, by omega⟩ .a g) = .tri ⟨1, by omega⟩ .a (grpMap φ g) ∧
    φ (.tri ⟨1, by omega⟩ .b g) = .tri ⟨1, by omega⟩ .b (grpMap φ g) := by
  have h2c : φ (.tri ⟨2, by omega⟩ .c g) = .tri ⟨2, by omega⟩ .c (grpMap φ g) := by
    have := map_extNbr φ (map_tri_zero_ab φ g).1; simpa [extNbr] using this
  have h1a : φ (.tri ⟨1, by omega⟩ .a g) = .tri ⟨1, by omega⟩ .a (grpMap φ g) := by
    have := map_extNbr φ (map_tri_zero_ab φ g).2; simpa [extNbr] using this
  obtain ⟨q2a, h2a⟩ := map_tri_two_idx φ .a g
  have hq2a_b : q2a ≠ .b := by
    intro h; subst h; rw [← map_tri_two_b φ g] at h2a; cases φ.injective h2a
  have hq2a_c : q2a ≠ .c := by
    intro h; subst h; rw [← h2c] at h2a; cases φ.injective h2a
  have hq2a : q2a = .a := by
    cases q2a <;> first | rfl | exact (hq2a_b rfl).elim | exact (hq2a_c rfl).elim
  subst hq2a
  have h1b : φ (.tri ⟨1, by omega⟩ .b g) = .tri ⟨1, by omega⟩ .b (grpMap φ g) := by
    have := map_extNbr φ h2a; simpa [extNbr] using this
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
  | tri i p g => simp [mulLeftHom, mulLeftIso, mulLeft, map_tri_all, hgrp]
  | z1 g => simp [mulLeftHom, mulLeftIso, mulLeft, map_z1, hgrp]
  | z2 g => simp [mulLeftHom, mulLeftIso, mulLeft, map_z2, hgrp]
  | w k g => simp [mulLeftHom, mulLeftIso, mulLeft, map_w, hgrp]

end Aut

lemma mulLeftHom_bijective (hs : Function.Surjective s) :
    Function.Bijective (mulLeftHom s) :=
  ⟨mulLeftHom_injective s, fun φ => ⟨grpMap φ 1, (eq_mulLeftHom φ hs).symm⟩⟩

end Graph

end Frucht

public section

/-- **Frucht's theorem (cubic version).** Every finite group is the automorphism group of a finite
cubic graph in the same universe. -/
theorem exists_cubic_aut_mulEquiv (Γ' : Type u) [Group Γ'] [Finite Γ'] :
    ∃ (V : Type u) (_ : Fintype V) (X : _root_.SimpleGraph V),
      (∀ v, (X.neighborSet v).ncard = 3) ∧ Nonempty ((X ≃g X) ≃* Γ') := by
  letI : Fintype Γ' := Fintype.ofFinite Γ'
  let e : Fin (Fintype.card Γ') ≃ Γ' := (Fintype.equivFin Γ').symm
  refine ⟨Frucht.Vert Γ' (Fintype.card Γ'), inferInstance, Frucht.fruchtGraph e,
    Frucht.fruchtGraph_ncard_neighborSet e,
    ⟨(MulEquiv.ofBijective (Frucht.mulLeftHom e)
      (Frucht.mulLeftHom_bijective e e.surjective)).symm⟩⟩

/-- **Frucht's theorem.** Every finite group is the automorphism group of a finite simple graph in
the same universe. -/
theorem exists_aut_mulEquiv (Γ' : Type u) [Group Γ'] [Finite Γ'] :
    ∃ (V : Type u) (_ : Fintype V) (X : _root_.SimpleGraph V),
      Nonempty ((X ≃g X) ≃* Γ') := by
  obtain ⟨V, hV, X, _, hIso⟩ := exists_cubic_aut_mulEquiv Γ'
  exact ⟨V, hV, X, hIso⟩

end SimpleGraph
