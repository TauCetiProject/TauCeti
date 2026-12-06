/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Design.Basic
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
public import TauCeti.Data.Matrix.SupportGraph
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.BipartiteSpectrum
import TauCeti.LinearAlgebra.Charpoly.CyclicBlock

/-!
# The incidence graph of a design and its spectrum

The incidence graph of a relation `inc : P → L → Prop` (`TauCeti.Design.incidenceGraph`) is the
bipartite graph on `P ⊕ L` in which a point and a block are adjacent when they are incident. Its
adjacency matrix is `[[0, N], [Nᵀ, 0]]`, for `N` the incidence matrix, and its square is
`diag(N Nᵀ, Nᵀ N)`.

For a `2`-`(v, k, ℓ)` design with replication number `r`, the Gram identity
`N Nᵀ = (r - ℓ) I + ℓ J` gives the characteristic polynomial
`(X - r k) (X - (r - ℓ))^(v - 1)` of `N Nᵀ`. For a symmetric design `r = k`, `Nᵀ N` has the same
characteristic polynomial, and since a bipartite graph has the same characteristic polynomial as
its negative, `χ_A(X)² = χ_{A²}(X²)` determines `χ_A`: the incidence graph of a symmetric
`2`-`(v, k, ℓ)` design has spectrum `k¹ (-k)¹ (√(k - ℓ))^(v - 1) (-√(k - ℓ))^(v - 1)`.

## Main definitions

* `TauCeti.Design.incidenceGraph`: the incidence graph of `inc` on `P ⊕ L`.

## Main results

* `TauCeti.Design.supportGraph_incMatrix`: the incidence graph is the support graph of the
  incidence matrix over any nontrivial coefficients.
* `TauCeti.Design.isBipartite_incidenceGraph`: the incidence graph is bipartite.
* `TauCeti.Design.adjMatrix_incidenceGraph`: its adjacency matrix is `[[0, N], [Nᵀ, 0]]`.
* `TauCeti.Design.IsTwoDesign.charpoly_incMatrix_mul_transpose`: the characteristic polynomial
  `(X - r k) (X - (r - ℓ))^(v - 1)` of `N Nᵀ` for a `2`-design.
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
/-- The adjacency matrix of the incidence graph is `[[0, N], [Nᵀ, 0]]`, for `N` the incidence
matrix. -/
theorem adjMatrix_incidenceGraph [DecidableRel inc] (R : Type*) [Zero R] [One R] :
    (incidenceGraph inc).adjMatrix R = fromBlocks 0 (incMatrix R inc) (incMatrix R inc)ᵀ 0 := by
  ext (p | l) (q | m) <;> simp [SimpleGraph.adjMatrix_apply]

/-! ### Characteristic polynomials -/

/-- **The characteristic polynomial of `N Nᵀ`** for a `2`-`(v, k, ℓ)` design with replication
number `r`: by the Gram identity `N Nᵀ = (r - ℓ) I + ℓ J` it is `(X - r k) (X - (r - ℓ))^(v - 1)`,
over any commutative ring. -/
theorem IsTwoDesign.charpoly_incMatrix_mul_transpose [Fintype P] [Fintype L] [DecidableEq P]
    [DecidableRel inc] {R : Type*} [CommRing R] (h : IsTwoDesign inc v k ℓ) :
    (incMatrix R inc * (incMatrix R inc)ᵀ).charpoly =
      (X - C ((replication v k ℓ * k : ℕ) : R)) *
        (X - C ((replication v k ℓ : R) - ℓ)) ^ (v - 1) := by
  obtain ⟨v, rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by have := h.lt_card; omega⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := h.two_le; omega⟩
  set r := replication (v + 1) (k + 1) ℓ
  have hv : Fintype.card P = v + 1 := by rw [← Nat.card_eq_fintype_card, h.card_points]
  have hrk : ((r * (k + 1) : ℕ) : R) = (r : R) - ℓ + (v + 1 : ℕ) * ℓ := by
    have h' := h.replication_mul_sub_one
    simp only [add_tsub_cancel_right] at h'
    rw [Nat.mul_add_one, h']
    push_cast
    ring
  have hM : incMatrix R inc * (incMatrix R inc)ᵀ =
      vecMulVec (fun _ ↦ (ℓ : R)) 1 - scalar P (-((r : R) - ℓ)) := by
    rw [h.incMatrix_mul_transpose]
    ext p q
    by_cases hpq : p = q <;> simp [hpq, add_comm, r]
  rw [hM, charpoly_sub_scalar, charpoly_vecMulVec, hv, add_tsub_cancel_right, hrk]
  simp only [dotProduct_one, Finset.sum_const, Finset.card_univ, hv, sub_comp, pow_comp, X_comp,
    smul_eq_C_mul, mul_comp, C_comp, map_neg, ← sub_eq_add_neg]
  rw [pow_succ, nsmul_eq_mul, map_add]
  ring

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
  have hNtN : (Nᵀ * N).charpoly = q := by
    have h' := charpoly_mul_comm' N Nᵀ
    rw [hcard, hNN] at h'
    exact ((isRegular_X_pow _).left.eq_iff.mp h').symm
  have hA2 : (incidenceGraph inc).adjMatrix ℤ ^ 2 = fromBlocks (N * Nᵀ) 0 0 (Nᵀ * N) := by
    rw [adjMatrix_incidenceGraph, sq, fromBlocks_multiply]
    simp only [N, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  -- `χ_A(X)² = χ_{A²}(X²)`, since `A` and `-A` have the same characteristic polynomial
  have hsq : ((incidenceGraph inc).adjMatrix ℤ).charpoly ^ 2 = (expand ℤ 2 q) ^ 2 := by
    rw [sq]
    nth_rw 2 [← (isBipartite_incidenceGraph inc).charpoly_neg_adjMatrix ℤ]
    rw [← expand_charpoly_sq, hA2, charpoly_fromBlocks_zero₁₂, hNN, hNtN, ← sq, map_pow]
  have hq : (expand ℤ 2 q).Monic := ((monic_X_sub_C _).mul ((monic_X_sub_C _).pow _)).expand
    two_pos
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h' | h'
  · rw [h']
    simp [q]
  · have hlc := congrArg leadingCoeff h'
    rw [(charpoly_monic _).leadingCoeff, leadingCoeff_neg, hq.leadingCoeff] at hlc
    norm_num at hlc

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
