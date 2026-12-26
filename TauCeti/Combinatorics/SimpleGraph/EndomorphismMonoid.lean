/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Order.Preorder.Finite
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.Coloring.IndepNum
import TauCeti.Combinatorics.SimpleGraph.Core.Coloring

/-!
# Finite monoids as graph endomorphism monoids

Every finite monoid is isomorphic to the endomorphism monoid of a finite simple graph
(`TauCeti.exists_mulEquiv_hom`). This realizes multiplication by composition even when
left multiplication by an element is not injective.

The starting point is the labelled right Cayley digraph, as in U. Knauer and K. Knauer,
*Algebraic Graph Theory: Morphisms, Monoids and Matrices*, 2nd ed., §7.4, Theorem 7.4.4.
We encode all its labels using just two directed relations. Each element gets a finite
chain with one position per label and one extra position. From the position for label
`a` in the chain of `x`, an arrow points to the extra position in the chain of `x * a`.

To forget both the directions and the distinction between the relations, replace each
position by a copy of the same nine-vertex graph. Every endomorphism takes each copy
to a copy, preserving all nine vertex names. We can therefore encode the two relations
by joining two different ordered pairs of vertices across copies. The induced map on
chains preserves each label, since a strictly increasing self-map of a finite chain
is the identity. The induced map `g` on elements thus satisfies `g (x * a) = g x * a`,
so it is left multiplication by `g 1`.
-/

open SimpleGraph

namespace TauCeti

namespace EndomorphismMonoid

/-! ### A rigid core

Take the complement of a nine-cycle with three extra chords. The cycle pairs off all
vertices except any prescribed one, and the chords break the symmetries without creating
a triangle in the graph being complemented.
-/

private abbrev missing : SimpleGraph (Fin 9) :=
  fromRel fun i j ↦ j = i + 1 ∨ (i = 0 ∧ (j = 4 ∨ j = 6)) ∨ (i = 2 ∧ j = 8)

local instance : DecidableRel missing.Adj := fun i j ↦ by
  simp only [missing, fromRel_adj]
  infer_instance

private abbrev block : SimpleGraph (Fin 9) := missingᶜ

-- Pair consecutive vertices starting just after the deleted vertex.
private def pairColor (v i : Fin 9) : Fin 4 :=
  ⟨((i - v).val - 1) / 2, by omega⟩

private theorem block_isCore : block.IsCore := by
  apply isCore_of_forall_colorable_induce_compl (n := 4)
  · have ht : missing.CliqueFree 3 := cliqueFree_three_iff.mpr (by decide +kernel)
    intro hc
    have h := hc.card_le_mul_indepNum
    rw [Fintype.card_fin, indepNum_compl] at h
    have := ht.cliqueNum_lt
    omega
  · have h : ∀ v i j, i ≠ v → j ≠ v → block.Adj i j → pairColor v i ≠ pairColor v j := by
      decide +kernel
    intro v
    refine ⟨Coloring.mk (fun i ↦ pairColor v i.val) ?_⟩
    exact fun {i j} hij ↦ h v i j i.property j.property (induce_adj.mp hij)

-- Degrees single out vertex 0. Adjacency to previously identified vertices then
-- singles out 2, 3 and 4 in turn and finally distinguishes all remaining vertices.
private theorem block_iso_eq (e : block ≃g block) (i : Fin 9) : e i = i := by
  have adj {a : Fin 9} (ha : e a = a) (x : Fin 9) : block.Adj (e x) a ↔ block.Adj x a := by
    simpa only [ha] using e.map_adj_iff (v := x) (w := a)
  have h₀ : e 0 = 0 :=
    (by decide +kernel : ∀ x, block.degree x = block.degree 0 → x = 0) _ (e.degree_eq 0)
  have h₂ : e 2 = 2 :=
    (by decide +kernel : ∀ x, block.degree x = block.degree 2 →
      (block.Adj x 0 ↔ block.Adj 2 0) → x = 2) _ (e.degree_eq 2) (adj h₀ 2)
  have h₃ : e 3 = 3 :=
    (by decide +kernel : ∀ x, block.degree x = block.degree 3 →
      (block.Adj x 0 ↔ block.Adj 3 0) → (block.Adj x 2 ↔ block.Adj 3 2) → x = 3)
      _ (e.degree_eq 3) (adj h₀ 3) (adj h₂ 3)
  have h₄ : e 4 = 4 :=
    (by decide +kernel : ∀ x, block.degree x = block.degree 4 →
      (block.Adj x 0 ↔ block.Adj 4 0) → (block.Adj x 2 ↔ block.Adj 4 2) →
      (block.Adj x 3 ↔ block.Adj 4 3) → x = 4)
      _ (e.degree_eq 4) (adj h₀ 4) (adj h₂ 4) (adj h₃ 4)
  have unique : ∀ x y, block.degree x = block.degree y →
      (block.Adj x 0 ↔ block.Adj y 0) → (block.Adj x 2 ↔ block.Adj y 2) →
      (block.Adj x 3 ↔ block.Adj y 3) → (block.Adj x 4 ↔ block.Adj y 4) → x = y := by
    decide +kernel
  exact unique _ _ (e.degree_eq i) (adj h₀ i) (adj h₂ i) (adj h₃ i) (adj h₄ i)

/-! ### Encoding the chains and the right action

The order on `Option M` is arbitrary. The positions `(x, some a)` carry labels, while
`(x, none)` receives arrows. Edges between blocks at vertices 0 and 1 encode the chain
order, and edges at 2 and 3 encode right multiplication.
-/

variable {M : Type*} [Mul M] [LinearOrder (Option M)]

private def arrow (p q : M × Option M) (i j : Fin 9) : Prop :=
  (i = 0 ∧ j = 1 ∧ p.1 = q.1 ∧ p.2 < q.2) ∨
  (i = 2 ∧ j = 3 ∧ ∃ a, p.2 = some a ∧ q = (p.1 * a, none))

private theorem arrow_ne {p q : M × Option M} {i j : Fin 9} (h : arrow p q i j) : p ≠ q := by
  rintro rfl
  rcases h with ⟨_, _, _, hlt⟩ | ⟨_, _, a, ha, he⟩
  · exact lt_irrefl _ hlt
  · exact Option.some_ne_none a (ha.symm.trans (congrArg Prod.snd he))

private def graph (M : Type*) [Mul M] [LinearOrder (Option M)] :
    SimpleGraph ((M × Option M) × Fin 9) where
  Adj u v := (u.1 = v.1 ∧ block.Adj u.2 v.2) ∨ arrow u.1 v.1 u.2 v.2 ∨ arrow v.1 u.1 v.2 u.2
  symm := by
    constructor
    rintro u v (⟨h, ha⟩ | h | h)
    · exact .inl ⟨h.symm, ha.symm⟩
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  loopless := by
    constructor
    rintro u (⟨_, ha⟩ | h | h)
    · exact ha.ne rfl
    · exact arrow_ne h rfl
    · exact arrow_ne h rfl

private theorem adj_same (p : M × Option M) (i j : Fin 9) :
    (graph M).Adj (p, i) (p, j) ↔ block.Adj i j := by
  refine ⟨?_, fun h ↦ .inl ⟨rfl, h⟩⟩
  rintro (⟨_, h⟩ | h | h)
  · exact h
  · exact (arrow_ne h rfl).elim
  · exact (arrow_ne h rfl).elim

private theorem adj_chain (p q : M × Option M) :
    (graph M).Adj (p, 0) (q, 1) ↔ p.1 = q.1 ∧ p.2 < q.2 := by
  simp [graph, arrow]

private theorem adj_action (p q : M × Option M) :
    (graph M).Adj (p, 2) (q, 3) ↔ ∃ a, p.2 = some a ∧ q = (p.1 * a, none) := by
  simp [graph, arrow]

/-! ### Recovering the blocks

Every edge of the nine-vertex graph belongs to a triangle. Outside a block, all neighbours
of a vertex have the same second coordinate, so no edge leaving a block lies in a triangle.
-/

variable {u v w : (M × Option M) × Fin 9}

private theorem adj_snd_ne (h : (graph M).Adj u v) : u.2 ≠ v.2 := by
  rcases h with ⟨_, h⟩ | h | h
  · exact h.ne
  all_goals grind [arrow]

private theorem external_snd_eq (h : (graph M).Adj u v) (hne : u.1 ≠ v.1) :
    v.2 = ![1, 0, 3, 2, 4, 5, 6, 7, 8] u.2 := by
  rcases h with ⟨he, _⟩ | h | h
  · exact (hne he).elim
  all_goals
    rcases h with ⟨hi, hj, _⟩ | ⟨hi, hj, _⟩ <;> rw [hi, hj] <;> decide

private theorem fst_eq_of_triangle (huv : (graph M).Adj u v) (huw : (graph M).Adj u w)
    (hvw : (graph M).Adj v w) : u.1 = v.1 := by
  by_contra h
  by_cases h' : u.1 = w.1
  · have hvw' : v.1 ≠ w.1 := fun he ↦ h (h'.trans he.symm)
    exact adj_snd_ne huw
      ((external_snd_eq huv.symm (Ne.symm h)).trans (external_snd_eq hvw hvw').symm)
  · exact adj_snd_ne hvw ((external_snd_eq huv h).trans (external_snd_eq huw h').symm)

variable (f : graph M →g graph M)

private theorem map_fst (p : M × Option M) (i : Fin 9) :
    (f (p, i)).1 = (f (p, 0)).1 := by
  have edge (j k : Fin 9) (h : block.Adj j k) : (f (p, j)).1 = (f (p, k)).1 := by
    have tri : ∀ a b, block.Adj a b → ∃ c, block.Adj a c ∧ block.Adj b c := by decide +kernel
    obtain ⟨c, hc, hc'⟩ := tri j k h
    exact fst_eq_of_triangle (f.map_adj ((adj_same p j k).mpr h))
      (f.map_adj ((adj_same p j c).mpr hc)) (f.map_adj ((adj_same p k c).mpr hc'))
  have common : ∀ a, ∃ b, block.Adj a b ∧ block.Adj 0 b := by decide +kernel
  obtain ⟨b, hb, hb'⟩ := common i
  exact (edge i b hb).trans (edge 0 b hb').symm

private def onBlocks (p : M × Option M) : M × Option M := (f (p, 0)).1

private theorem map_vertex (p : M × Option M) (i : Fin 9) :
    f (p, i) = (onBlocks f p, i) := by
  have pair (j : Fin 9) : f (p, j) = (onBlocks f p, (f (p, j)).2) :=
    Prod.ext (map_fst f p j) rfl
  let g : block →g block :=
    ⟨fun j ↦ (f (p, j)).2, fun {j k} h ↦ by
      have ha := f.map_adj ((adj_same p j k).mpr h)
      rw [pair j, pair k, adj_same] at ha
      exact ha⟩
  have hg := block_iso_eq (g.isoOfBijective (block_isCore.bijective g)) i
  rw [Hom.coe_isoOfBijective] at hg
  exact Prod.ext (map_fst f p i) hg

/-! ### Recovering the labels -/

private theorem map_chain (x : M) {a b : Option M} (hab : a < b) :
    (onBlocks f (x, a)).1 = (onBlocks f (x, b)).1 ∧
    (onBlocks f (x, a)).2 < (onBlocks f (x, b)).2 := by
  have h := f.map_adj ((adj_chain (x, a) (x, b)).mpr ⟨rfl, hab⟩)
  rwa [map_vertex, map_vertex, adj_chain] at h

private def onElements (x : M) : M := (onBlocks f (x, none)).1

private theorem onBlocks_eq [Finite M] (x : M) (a : Option M) :
    onBlocks f (x, a) = (onElements f x, a) := by
  have mono : StrictMono fun b ↦ (onBlocks f (x, b)).2 :=
    fun _ _ hab ↦ (map_chain f x hab).2
  refine Prod.ext ?_ mono.apply_eq
  rcases lt_trichotomy a none with h | rfl | h
  · exact (map_chain f x h).1
  · rfl
  · exact (map_chain f x h).1.symm

private theorem onElements_mul [Finite M] (x a : M) :
    onElements f (x * a) = onElements f x * a := by
  have h := f.map_adj ((adj_action (x, some a) (x * a, none)).mpr ⟨a, rfl, rfl⟩)
  rw [map_vertex, map_vertex, adj_action, onBlocks_eq, onBlocks_eq] at h
  simpa using h

/-! ### Left translations -/

section
variable {N : Type*} [Semigroup N] [LinearOrder (Option N)]

private theorem arrow_mul_left (b : N) {p q : N × Option N} {i j : Fin 9}
    (h : arrow p q i j) : arrow (b * p.1, p.2) (b * q.1, q.2) i j := by
  rcases h with ⟨hi, hj, he, hlt⟩ | ⟨hi, hj, a, ha, rfl⟩
  · exact .inl ⟨hi, hj, congrArg (b * ·) he, hlt⟩
  · exact .inr ⟨hi, hj, a, ha, by simp [mul_assoc]⟩

private def left (b : N) : graph N →g graph N where
  toFun u := ((b * u.1.1, u.1.2), u.2)
  map_rel' := by
    rintro u v (⟨h, ha⟩ | h | h)
    · exact .inl ⟨congrArg (fun p : N × Option N ↦ (b * p.1, p.2)) h, ha⟩
    · exact .inr (.inl (arrow_mul_left b h))
    · exact .inr (.inr (arrow_mul_left b h))

private theorem left_apply (b x : N) (a : Option N) (i : Fin 9) :
    left b ((x, a), i) = ((b * x, a), i) := (rfl)

end

private def leftEquiv {N : Type*} [Monoid N] [LinearOrder (Option N)] [Finite N] :
    N ≃* (graph N →g graph N) where
  toFun := left
  invFun g := onElements g 1
  left_inv b := by simp [onElements, onBlocks, left_apply]
  right_inv g := by
    apply RelHom.ext
    rintro ⟨⟨x, a⟩, i⟩
    rw [left_apply, map_vertex g, onBlocks_eq, ← onElements_mul, one_mul]
  map_mul' b c := by
    apply RelHom.ext
    rintro ⟨⟨x, a⟩, i⟩
    simp only [RelHom.mul_apply, left_apply, mul_assoc]

end EndomorphismMonoid

universe u

/-- Every finite monoid is the endomorphism monoid of a finite simple graph
(Knauer–Knauer, Theorem 7.4.4). Multiplication of endomorphisms is composition. -/
public theorem exists_mulEquiv_hom (M : Type u) [Monoid M] [Finite M] :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W), Nonempty (M ≃* (H →g H)) := by
  classical
  let := Fintype.ofFinite M
  let : LinearOrder (Option M) := (Fintype.equivFin (Option M)).linearOrder
  exact ⟨(M × Option M) × Fin 9, inferInstance, EndomorphismMonoid.graph M,
    ⟨EndomorphismMonoid.leftEquiv⟩⟩

end TauCeti
