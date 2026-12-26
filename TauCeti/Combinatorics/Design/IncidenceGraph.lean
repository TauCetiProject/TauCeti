/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import TauCeti.Combinatorics.Design.Determinant
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
public import TauCeti.Data.Matrix.SupportGraph
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.LinearAlgebra.Charpoly.CyclicBlock

/-!
# The incidence graph of a design and its spectrum

The incidence graph of a relation `inc : P → L → Prop` (`TauCeti.Design.incidenceGraph`) is the
bipartite graph on `P ⊕ L` in which a point and a block are adjacent when they are incident. Its
adjacency matrix is `[[0, N], [Nᵀ, 0]]`, for `N` the incidence matrix, and its square is
`diag(N Nᵀ, Nᵀ N)`.

For a `2`-`(v, k, ℓ)` design with replication number `r`, the Gram identity
`N Nᵀ = (r - ℓ) I + ℓ J` gives the characteristic polynomial
`(X - r k) (X - (r - ℓ))^(v - 1)` of `N Nᵀ`. A symmetric design has `r = k` and as many points as
blocks, and since `A` exchanges the points and the blocks, the cyclic block
identity gives `χ_A(X) = χ_{N Nᵀ}(X²)`: the incidence graph of a symmetric `2`-`(v, k, ℓ)` design
has spectrum `k¹ (-k)¹ (√(k - ℓ))^(v - 1) (-√(k - ℓ))^(v - 1)`.

## Main definitions

* `TauCeti.Design.incidenceGraph`: the incidence graph of `inc` on `P ⊕ L`.

## Main results

* `TauCeti.Design.supportGraph_incMatrix`: the incidence graph is the support graph of the
  incidence matrix over any nontrivial coefficients.
* `TauCeti.Design.isBipartite_incidenceGraph`: the incidence graph is bipartite.
* `TauCeti.Design.incidenceGraphFlipIso`: the incidence graph of the dual relation `flip inc` is
  isomorphic to that of `inc`.
* `TauCeti.Design.edgeSet_incidenceGraph`: the edges of the incidence graph are the pairs `{p, l}`
  with `p` and `l` incident.
* `TauCeti.Design.incidenceGraph_le_incidenceGraph`: one incidence graph is contained in another
  exactly when the first relation implies the second.
* `TauCeti.Design.incidenceGraph_relationMap`, `TauCeti.Design.incidenceGraph_flip`: relabelling the
  points and the blocks, or exchanging them, does the same to the vertices of the incidence graph.
* `TauCeti.Design.IsTwoDesign.dist_incidenceGraph_inl_inl`: two distinct points of a `2`-design
  are at distance `2`.
* `TauCeti.Design.IsTwoDesign.dist_incidenceGraph_inl_inr`: a point and a block not through it are
  at distance `3`.
* `TauCeti.Design.IsSymmetricDesign.dist_incidenceGraph_inr_inr`: two distinct blocks of a
  symmetric design are at distance `2`.
* `TauCeti.Design.IsTwoDesign.connected_incidenceGraph`: the incidence graph of a `2`-design is
  connected.
* `TauCeti.Design.adjMatrix_incidenceGraph`: its adjacency matrix is `[[0, N], [Nᵀ, 0]]`.
* `TauCeti.Design.IsSymmetricDesign.charpoly_adjMatrix_incidenceGraph`: the characteristic
  polynomial `(X² - k²) (X² - (k - ℓ))^(v - 1)` of the incidence graph of a symmetric design,
  over any commutative ring.
* `TauCeti.Design.IsSymmetricDesign.adjSpectrum_incidenceGraph`: its adjacency spectrum
  `k¹ (-k)¹ (√(k - ℓ))^(v - 1) (-√(k - ℓ))^(v - 1)`.

## References

* B. Nica, *A Brief Introduction to Spectral Graph Theory*, EMS Textbooks in Mathematics,
  European Mathematical Society, 2018, Theorem 8.18, p. 80.

The definition of `incidenceGraph` and its decidability instance are adapted from B. Braams,
`lean-ASGT`, `ASGT/StronglyRegularGraphsAndDesigns/Design.lean`
(<https://github.com/bjbraams/lean-ASGT>).
-/

public section

open Matrix Polynomial

namespace TauCeti.Design

variable {P L : Type*} {inc : P → L → Prop} {v k ℓ : ℕ}

/-! ### The incidence graph -/

variable (inc) in
/-- The incidence graph of `inc`: the bipartite graph on `P ⊕ L` in which `p` and `l` are
adjacent when they are incident. -/
def incidenceGraph : SimpleGraph (P ⊕ L) where
  Adj x y := Sum.elim (fun p ↦ Sum.elim (fun _ ↦ False) (inc p))
    (fun l ↦ Sum.elim (fun p ↦ inc p l) (fun _ ↦ False)) x y
  symm := ⟨by rintro (p | l) (q | m) h <;> exact h⟩
  loopless := ⟨by rintro (p | l) h <;> exact h⟩

/-- Decidable incidence gives decidable adjacency in the incidence graph. -/
instance instDecidableRelIncidenceGraph [DecidableRel inc] :
    DecidableRel (incidenceGraph inc).Adj
  | .inl _, .inl _ => inferInstanceAs (Decidable False)
  | .inl p, .inr l => inferInstanceAs (Decidable (inc p l))
  | .inr l, .inl p => inferInstanceAs (Decidable (inc p l))
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

/-- A point and a block are adjacent in the incidence graph exactly when they are incident. -/
@[simp]
theorem incidenceGraph_adj_inl_inr (p : P) (l : L) :
    (incidenceGraph inc).Adj (.inl p) (.inr l) ↔ inc p l := (Iff.rfl)

/-- A block and a point are adjacent in the incidence graph exactly when they are incident. -/
@[simp]
theorem incidenceGraph_adj_inr_inl (l : L) (p : P) :
    (incidenceGraph inc).Adj (.inr l) (.inl p) ↔ inc p l := (Iff.rfl)

/-- No two points are adjacent in the incidence graph. -/
@[simp]
theorem incidenceGraph_not_adj_inl_inl (p q : P) : ¬(incidenceGraph inc).Adj (.inl p) (.inl q) :=
  id

/-- No two blocks are adjacent in the incidence graph. -/
@[simp]
theorem incidenceGraph_not_adj_inr_inr (l m : L) : ¬(incidenceGraph inc).Adj (.inr l) (.inr m) :=
  id

variable (inc) in
/-- The incidence graph of the dual relation `flip inc` is isomorphic to the incidence graph of
`inc`, by exchanging the two sides. -/
def incidenceGraphFlipIso : incidenceGraph (flip inc) ≃g incidenceGraph inc where
  toEquiv := Equiv.sumComm L P
  map_rel_iff' := by rintro (l | p) (m | q) <;> exact Iff.rfl

/-- The isomorphism `incidenceGraphFlipIso` sends a dual point to the original block. -/
@[simp]
theorem incidenceGraphFlipIso_inl (l : L) : incidenceGraphFlipIso inc (.inl l) = .inr l := (rfl)

/-- The isomorphism `incidenceGraphFlipIso` sends a dual block to the original point. -/
@[simp]
theorem incidenceGraphFlipIso_inr (p : P) : incidenceGraphFlipIso inc (.inr p) = .inl p := (rfl)

/-- The inverse is the same exchange of sides for the dual relation. -/
@[simp]
theorem incidenceGraphFlipIso_symm :
    (incidenceGraphFlipIso inc).symm = incidenceGraphFlipIso (flip inc) := (rfl)

variable (inc) in
/-- The incidence graph is the support graph of the incidence matrix, over any coefficients in
which `1 ≠ 0`. -/
@[simp]
theorem supportGraph_incMatrix (R : Type*) [Zero R] [One R] [NeZero (1 : R)] [DecidableRel inc] :
    (incMatrix R inc).supportGraph = incidenceGraph inc := by
  ext (p | l) (q | m) <;> simp

variable (inc) in
/-- The incidence graph is bipartite, with the points and the blocks as its two sides. -/
theorem isBipartite_incidenceGraph : (incidenceGraph inc).IsBipartite :=
  (SimpleGraph.IsBipartite.completeBipartiteGraph P L).mono_left <| by
    rintro (p | l) (q | m) h <;> simp_all

variable (inc) in
/-- The edges of the incidence graph join the point and the block of each incident pair. -/
theorem edgeSet_incidenceGraph :
    (incidenceGraph inc).edgeSet =
      (fun c : P × L ↦ s(.inl c.1, .inr c.2)) '' {c | inc c.1 c.2} := by
  ext e
  induction e with
  | _ x y => rcases x with p | l <;> rcases y with q | m <;> simp

/-- One incidence graph is contained in another exactly when the first relation implies the
second. -/
@[simp]
theorem incidenceGraph_le_incidenceGraph {inc' : P → L → Prop} :
    incidenceGraph inc ≤ incidenceGraph inc' ↔ ∀ p l, inc p l → inc' p l := by
  refine ⟨fun h p l hpl ↦ incidenceGraph_adj_inl_inr p l |>.1 <|
    h (incidenceGraph_adj_inl_inr p l |>.2 hpl), fun h ↦ ?_⟩
  rintro (p | l) (q | m)
  · simp
  · simpa using h p m
  · simpa using h q l
  · simp

/-- A relation is determined by its incidence graph. -/
@[simp]
theorem incidenceGraph_inj {inc' : P → L → Prop} :
    incidenceGraph inc = incidenceGraph inc' ↔ inc = inc' := by
  simp only [le_antisymm_iff, incidenceGraph_le_incidenceGraph, Pi.le_def, le_Prop_eq]

/-- The incidence graph of the empty relation has no edges. -/
@[simp]
theorem incidenceGraph_bot : incidenceGraph (⊥ : P → L → Prop) = ⊥ := by
  ext (p | l) (q | m) <;> simp

/-- The incidence graph of the full relation is the complete bipartite graph. -/
@[simp]
theorem incidenceGraph_top :
    incidenceGraph (⊤ : P → L → Prop) = completeBipartiteGraph P L := by
  ext (p | l) (q | m) <;> simp

variable (inc) in
/-- Mapping the points by `f` and the blocks by `g` maps the vertices of the incidence graph
accordingly. -/
theorem incidenceGraph_relationMap {P' L' : Type*} (f : P → P') (g : L → L') :
    incidenceGraph (Relation.Map inc f g) = (incidenceGraph inc).map (Sum.map f g) := by
  ext (p | l) (q | m)
  · simp [SimpleGraph.map_adj']
  · simp [SimpleGraph.map_adj', Relation.Map]
  · -- Read the edge from the point to the block, as in the previous case.
    rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (SimpleGraph.map _ _)]
    simp [SimpleGraph.map_adj', Relation.Map]
  · simp [SimpleGraph.map_adj']

variable (inc) in
/-- The incidence graph of the dual relation `flip inc` is that of `inc` with the two sides
exchanged. -/
theorem incidenceGraph_flip :
    incidenceGraph (flip inc) = (incidenceGraph inc).map Sum.swap := by
  ext (l | p) (m | q) <;> simp [SimpleGraph.map_adj', flip]

variable (inc) in
/-- The adjacency matrix of the incidence graph is `[[0, N], [Nᵀ, 0]]`, for `N` the incidence
matrix. -/
theorem adjMatrix_incidenceGraph [DecidableRel inc] (R : Type*) [Zero R] [One R] :
    (incidenceGraph inc).adjMatrix R = fromBlocks 0 (incMatrix R inc) (incMatrix R inc)ᵀ 0 := by
  ext (p | l) (q | m) <;> simp [SimpleGraph.adjMatrix_apply]

/-! ### Distances and connectivity -/

section
open SimpleGraph

/-- In the incidence graph of a `2`-design, two distinct points are at distance `2`. -/
theorem IsTwoDesign.dist_incidenceGraph_inl_inl (h : IsTwoDesign inc v k ℓ) {p q : P}
    (hpq : p ≠ q) : (incidenceGraph inc).dist (.inl p) (.inl q) = 2 := by
  obtain ⟨l, hp, hq⟩ := h.exists_inc_inc p q
  have hd : (incidenceGraph inc).edist (.inl p) (.inl q) = 2 :=
    edist_eq_two_iff.2 ⟨by simpa using hpq, incidenceGraph_not_adj_inl_inl p q,
      ⟨.inr l, by simp [mem_commonNeighbors, hp, hq]⟩⟩
  simp [SimpleGraph.dist, hd]

/-- In the incidence graph of a `2`-design, a point and a block not through it are at
distance `3`. -/
theorem IsTwoDesign.dist_incidenceGraph_inl_inr (h : IsTwoDesign inc v k ℓ) {p : P} {l : L}
    (hpl : ¬inc p l) : (incidenceGraph inc).dist (.inl p) (.inr l) = 3 := by
  obtain ⟨q, hq⟩ := h.exists_inc l
  obtain ⟨m, hpm, hqm⟩ := h.exists_inc_inc p q
  have h1 := (incidenceGraph_adj_inl_inr (inc := inc) p m).2 hpm
  have h2 := (incidenceGraph_adj_inr_inl (inc := inc) m q).2 hqm
  have h3 := (incidenceGraph_adj_inl_inr (inc := inc) q l).2 hq
  have hle := dist_le (.cons h1 (.cons h2 (.cons h3 .nil)))
  simp only [Walk.length_cons, Walk.length_nil] at hle
  have hlt : 2 < (incidenceGraph inc).edist (.inl p) (.inr l) :=
    two_lt_edist_iff.2 ⟨Sum.inl_ne_inr, hpl, by ext z; cases z <;> simp [mem_commonNeighbors]⟩
  rw [← (h1.reachable.trans (h2.reachable.trans h3.reachable)).coe_dist_eq_edist] at hlt
  have : 2 < (incidenceGraph inc).dist (.inl p) (.inr l) := by exact_mod_cast hlt
  omega

/-- In the incidence graph of a symmetric design, two distinct blocks are at distance `2`. -/
theorem IsSymmetricDesign.dist_incidenceGraph_inr_inr (h : IsSymmetricDesign inc v k ℓ)
    {l m : L} (hlm : l ≠ m) : (incidenceGraph inc).dist (.inr l) (.inr m) = 2 := by
  have he := (incidenceGraphFlipIso inc).dist_eq (.inl l) (.inl m)
  rw [incidenceGraphFlipIso_inl, incidenceGraphFlipIso_inl] at he
  rw [he]
  exact h.flip.toIsTwoDesign.dist_incidenceGraph_inl_inl hlm

/-- The incidence graph of a `2`-design is connected. -/
theorem IsTwoDesign.connected_incidenceGraph (h : IsTwoDesign inc v k ℓ) :
    (incidenceGraph inc).Connected := by
  have := h.nontrivial_points
  obtain ⟨p₀⟩ := (inferInstance : Nonempty P)
  refine (connected_iff_exists_forall_reachable _).2 ⟨.inl p₀, ?_⟩
  rintro (q | l)
  · rcases eq_or_ne p₀ q with rfl | hpq
    · exact Reachable.refl _
    · exact Reachable.of_dist_ne_zero (by rw [h.dist_incidenceGraph_inl_inl hpq]; omega)
  · by_cases hpl : inc p₀ l
    · exact ((incidenceGraph_adj_inl_inr p₀ l).2 hpl).reachable
    · exact Reachable.of_dist_ne_zero (by rw [h.dist_incidenceGraph_inl_inr hpl]; omega)

end

/-! ### Characteristic polynomials -/

/-- **The characteristic polynomial of the incidence graph** of a symmetric `2`-`(v, k, ℓ)` design
is `(X² - k²) (X² - (k - ℓ))^(v - 1)`, over any commutative ring. -/
theorem IsSymmetricDesign.charpoly_adjMatrix_incidenceGraph [Fintype P] [Fintype L]
    [DecidableEq P] [DecidableEq L] [DecidableRel inc] (R : Type*) [CommRing R]
    (h : IsSymmetricDesign inc v k ℓ) :
    ((incidenceGraph inc).adjMatrix R).charpoly =
      (X ^ 2 - C ((k : R) ^ 2)) * (X ^ 2 - C ((k : R) - ℓ)) ^ (v - 1) := by
  -- the identity has integer coefficients, so it suffices to prove it over `ℤ`
  suffices hZ : ((incidenceGraph inc).adjMatrix ℤ).charpoly =
      (X ^ 2 - C ((k : ℤ) ^ 2)) * (X ^ 2 - C ((k : ℤ) - ℓ)) ^ (v - 1) by
    rw [← SimpleGraph.adjMatrix_map (Int.castRingHom R), charpoly_map, hZ]
    simp
  set N := incMatrix ℤ inc
  set q : ℤ[X] := (X - C ((k : ℤ) ^ 2)) * (X - C ((k : ℤ) - ℓ)) ^ (v - 1)
  have hcard : Fintype.card L = Fintype.card P := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, h.card_blocks_eq, h.card_points]
  have hNN : (N * Nᵀ).charpoly = q := by
    rw [h.toIsTwoDesign.charpoly_incMatrix_mul_transpose, h.replication_eq, ← sq]
    simp only [q, Nat.cast_pow]
  have hA := X_pow_mul_charpoly_fromBlocks_zero₁₁_zero₂₂ N Nᵀ
  rw [hcard, hNN] at hA
  rw [adjMatrix_incidenceGraph, (isRegular_X_pow _).left.eq_iff.mp hA]
  simp [q]

/-- **The spectrum of the incidence graph** of a symmetric `2`-`(v, k, ℓ)` design: `±k` once
each and `±√(k - ℓ)` each `v - 1` times. -/
theorem IsSymmetricDesign.adjSpectrum_incidenceGraph [Fintype P] [Fintype L] [DecidableEq P]
    [DecidableEq L] [DecidableRel inc] (h : IsSymmetricDesign inc v k ℓ) :
    (incidenceGraph inc).adjSpectrum = (k : ℝ) ::ₘ (-(k : ℝ)) ::ₘ
      (Multiset.replicate (v - 1) (Real.sqrt ((k : ℝ) - ℓ)) +
        Multiset.replicate (v - 1) (-Real.sqrt ((k : ℝ) - ℓ))) := by
  set s := Real.sqrt ((k : ℝ) - ℓ)
  have hs : (k : ℝ) - ℓ = s ^ 2 :=
    (Real.sq_sqrt (sub_nonneg.mpr (Nat.cast_le.mpr h.lt.le))).symm
  rw [SimpleGraph.adjSpectrum_eq_roots_charpoly, h.charpoly_adjMatrix_incidenceGraph ℝ, hs,
    ← roots_multiset_prod_X_sub_C (_ ::ₘ _)]
  congr 1
  simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.map_add, Multiset.prod_add,
    Multiset.map_replicate, Multiset.prod_replicate, map_pow, map_neg, sub_neg_eq_add]
  rw [show (X ^ 2 - C s ^ 2 : ℝ[X]) = (X - C s) * (X + C s) by ring, mul_pow]
  ring

end TauCeti.Design
