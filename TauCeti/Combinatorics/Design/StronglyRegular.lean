/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Design.Basic
public import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Basic

import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Designs and strongly regular graphs

The *block graph* of an incidence relation `inc : P → L → Prop` for an intersection size `x`
(`TauCeti.Design.blockGraph`) has the blocks as vertices, two distinct blocks being adjacent when
they have exactly `x` common points. If any two distinct blocks of a `2`-design meet in `x` or in
`y` points (a quasi-symmetric design), then the block graph for `x` is strongly regular: with
`N` the incidence matrix and `A` the adjacency matrix of the block graph,
`Nᵀ N = (k - y) I + (x - y) A + y J`, and the Gram identity `N Nᵀ = (r - ℓ) I + ℓ J` turns
`(Nᵀ N)²` into a combination of `Nᵀ N`, `I` and `J`.

Conversely, a strongly regular graph with `ℓ = μ` is the incidence relation of a symmetric design
whose blocks are the neighbourhoods, and one with `μ = ℓ + 2` gives a symmetric design whose
blocks are the closed neighbourhoods.

## Main definitions

* `TauCeti.Design.blockGraph inc x`: the block graph for intersection size `x`.

## Main results

* `TauCeti.Design.IsTwoDesign.exists_isSRGWith_blockGraph`: the block graph of a quasi-symmetric
  `2`-design is strongly regular.
* `SimpleGraph.IsSRGWith.isSymmetricDesign`: a strongly regular graph with parameters
  `(n, k, ℓ, ℓ)`, `2 ≤ k < n`, is a symmetric `2`-`(n, k, ℓ)` design under adjacency.
* `SimpleGraph.IsSRGWith.isSymmetricDesign_eq_or_adj`: a strongly regular graph with parameters
  `(n, k, ℓ, ℓ + 2)`, `k + 1 < n`, is a symmetric `2`-`(n, k + 1, ℓ + 2)` design under
  "equal or adjacent".

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  §9.1.10, pp. 121–122, and §9.1.11, p. 122.
* A. E. Brouwer and H. Van Maldeghem, *Strongly Regular Graphs*, Cambridge University Press,
  2022, §8.3.1, p. 201.

The proof for `ℓ = μ` is adapted from `ASGT/StronglyRegularGraphsAndDesigns/Design.lean` of the
project [lean-ASGT](https://github.com/bjbraams/lean-ASGT).
-/

@[expose] public section

open Matrix Finset

namespace TauCeti.Design

variable {P L : Type*} {inc : P → L → Prop} {v k ℓ : ℕ}

/-! ### The block graph -/

variable (inc) in
/-- The block graph of `inc` for an intersection size `x`: distinct blocks are adjacent when
they have exactly `x` common points. -/
def blockGraph [Fintype P] [DecidableRel inc] (x : ℕ) : SimpleGraph L :=
  SimpleGraph.fromRel fun l l' ↦ #{p | inc p l ∧ inc p l'} = x

instance instDecidableRelBlockGraph [Fintype P] [DecidableRel inc] [DecidableEq L] (x : ℕ) :
    DecidableRel (blockGraph inc x).Adj :=
  fun l l' ↦ inferInstanceAs (Decidable (l ≠ l' ∧ (_ ∨ _)))

/-- Two blocks are adjacent in the block graph for `x` exactly when they are distinct and have
exactly `x` common points. -/
@[simp]
theorem blockGraph_adj [Fintype P] [DecidableRel inc] {x : ℕ} {l l' : L} :
    (blockGraph inc x).Adj l l' ↔ l ≠ l' ∧ #{p | inc p l ∧ inc p l'} = x := by
  simp only [blockGraph, SimpleGraph.fromRel_adj, and_comm (a := inc _ l'), or_self]

/-- The `(l, l')` entry of `Nᵀ * N` counts the points incident with both `l` and `l'`. -/
theorem transpose_incMatrix_mul_apply [Fintype P] [DecidableRel inc] {R : Type*}
    [NonAssocSemiring R] (l l' : L) :
    ((incMatrix R inc)ᵀ * incMatrix R inc) l l' = #{p | inc p l ∧ inc p l'} := by
  simp only [Matrix.mul_apply, transpose_apply, incMatrix_apply, boole_mul, ← ite_and,
    Finset.sum_boole]

/-- In a `2`-`(v, k, ℓ)` design, multiplying the transposed incidence matrix on the right by an
all-ones matrix multiplies it by the block size `k`. -/
theorem IsTwoDesign.transpose_incMatrix_mul_ones [Fintype P] [DecidableRel inc] {R α : Type*}
    [NonAssocSemiring R] (h : IsTwoDesign inc v k ℓ) :
    (incMatrix R inc)ᵀ * (Matrix.of fun _ _ ↦ 1 : Matrix P α R) =
      (k : R) • Matrix.of fun _ _ ↦ 1 := by
  ext l a
  simp only [Matrix.mul_apply, transpose_apply, incMatrix_apply, Matrix.of_apply, mul_one,
    Finset.sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    h.card_points_of_block, Matrix.smul_apply, smul_eq_mul]

/-- In a `2`-`(v, k, ℓ)` design, multiplying the transposed incidence matrix on the left by an
all-ones matrix multiplies it by the replication number `r`. -/
theorem IsTwoDesign.ones_mul_transpose_incMatrix [Fintype L] [DecidableRel inc] {R α : Type*}
    [NonAssocSemiring R] (h : IsTwoDesign inc v k ℓ) :
    (Matrix.of fun _ _ ↦ 1 : Matrix α L R) * (incMatrix R inc)ᵀ =
      (replication v k ℓ : R) • Matrix.of fun _ _ ↦ 1 := by
  ext a p
  simp only [Matrix.mul_apply, transpose_apply, incMatrix_apply, Matrix.of_apply, one_mul,
    Finset.sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    h.card_blocks_through_eq_replication, Matrix.smul_apply, smul_eq_mul, mul_one]

/-- For a `2`-`(v, k, ℓ)` design with replication number `r`, the matrix `M = Nᵀ * N` of block
intersection sizes satisfies `M * M = (r - ℓ) M + ℓ k² J`. -/
theorem IsTwoDesign.transpose_incMatrix_mul_mul_self [Fintype P] [Fintype L] [DecidableRel inc]
    {R : Type*} [Ring R] (h : IsTwoDesign inc v k ℓ) :
    (incMatrix R inc)ᵀ * incMatrix R inc * ((incMatrix R inc)ᵀ * incMatrix R inc) =
      ((replication v k ℓ : R) - ℓ) • ((incMatrix R inc)ᵀ * incMatrix R inc) +
        ((ℓ : R) * k ^ 2) • Matrix.of fun _ _ ↦ 1 := by
  classical
  -- Over `ℤ`, where scalars commute with matrices, expand `Nᵀ (N Nᵀ) N` by the Gram identity.
  have hZ : (incMatrix ℤ inc)ᵀ * incMatrix ℤ inc * ((incMatrix ℤ inc)ᵀ * incMatrix ℤ inc) =
      ((replication v k ℓ : ℤ) - ℓ) • ((incMatrix ℤ inc)ᵀ * incMatrix ℤ inc) +
        ((ℓ : ℤ) * k ^ 2) • Matrix.of fun _ _ ↦ 1 := by
    calc _ = (incMatrix ℤ inc)ᵀ * (incMatrix ℤ inc * (incMatrix ℤ inc)ᵀ) * incMatrix ℤ inc := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [h.incMatrix_mul_transpose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
          Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
          h.ones_mul_incMatrix, Matrix.mul_smul, h.transpose_incMatrix_mul_ones, smul_smul]
        module
  have := congrArg (Int.castRingHom R).mapMatrix hZ
  simp only [map_mul, map_add, map_zsmul, RingHom.mapMatrix_apply, Matrix.map_mul, transpose_map,
    incMatrix_map, ← Int.cast_smul_eq_zsmul R] at this
  have hJ : (Matrix.of fun _ _ ↦ (1 : ℤ) : Matrix L L ℤ).map (Int.castRingHom R) =
      Matrix.of fun _ _ ↦ 1 := by
    ext
    simp
  rw [hJ] at this
  push_cast at this
  exact this

/-- If any two distinct blocks meet in `x` or in `y` points, then the intersection matrix
`Nᵀ * N` is `(k - y) I + (x - y) A + y J`, for `A` the adjacency matrix of the block graph for
`x`. -/
theorem IsTwoDesign.transpose_incMatrix_mul_eq [Fintype P] [DecidableEq L] [DecidableRel inc]
    {R : Type*} [NonAssocRing R] (h : IsTwoDesign inc v k ℓ) {x y : ℕ}
    (hq : ∀ l l', l ≠ l' → #{p | inc p l ∧ inc p l'} = x ∨ #{p | inc p l ∧ inc p l'} = y) :
    (incMatrix R inc)ᵀ * incMatrix R inc =
      ((k : R) - y) • (1 : Matrix L L R) + ((x : R) - y) • (blockGraph inc x).adjMatrix R +
        (y : R) • Matrix.of fun _ _ ↦ 1 := by
  ext l l'
  rw [transpose_incMatrix_mul_apply]
  rcases eq_or_ne l l' with rfl | hne
  · have hk : #{p | inc p l} = k := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, h.card_points_of_block]
    simp [hk]
  · rcases hq l l' hne with hx | hy
    · simp [hne, hx]
    · rcases eq_or_ne x y with rfl | hxy
      · simp [hne, hy]
      · simp [hne, hy, Ne.symm hxy]

/-- **Quasi-symmetric designs give strongly regular graphs.** If any two distinct blocks of a
`2`-design meet in `x` or in `y` points, then the block graph for `x` is strongly regular. -/
theorem IsTwoDesign.exists_isSRGWith_blockGraph [Fintype P] [Fintype L] [DecidableEq L]
    [DecidableRel inc] (h : IsTwoDesign inc v k ℓ) {x y : ℕ}
    (hq : ∀ l l', l ≠ l' → #{p | inc p l ∧ inc p l'} = x ∨ #{p | inc p l ∧ inc p l'} = y) :
    ∃ a b c : ℕ, (blockGraph inc x).IsSRGWith (Fintype.card L) a b c := by
  classical
  rcases eq_or_ne x y with rfl | hxy
  · have htop : blockGraph inc x = ⊤ := by
      ext l l'
      simpa [blockGraph_adj] using fun hne ↦ (hq l l' hne).elim id id
    refine ⟨Fintype.card L - 1, Fintype.card L - 2, 0, ?_⟩
    convert SimpleGraph.IsSRGWith.top (V := L) (μ := 0)
  set N := incMatrix ℚ inc
  set M := Nᵀ * N
  set A := (blockGraph inc x).adjMatrix ℚ
  set J : Matrix L L ℚ := Matrix.of fun _ _ ↦ 1
  set r : ℚ := (replication v k ℓ : ℚ)
  set β : ℚ := (x : ℚ) - y
  have hβ : β ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne hxy)
  have hM : M = ((k : ℚ) - y) • 1 + β • A + (y : ℚ) • J := h.transpose_incMatrix_mul_eq hq
  have hβA : β • A = M - ((k : ℚ) - y) • 1 - (y : ℚ) • J := by
    rw [hM]
    module
  have hMM : M * M = (r - ℓ) • M + ((ℓ : ℚ) * k ^ 2) • J := h.transpose_incMatrix_mul_mul_self
  have hMJ : M * J = (r * k) • J := by
    rw [Matrix.mul_assoc, h.incMatrix_mul_ones, Matrix.mul_smul, h.transpose_incMatrix_mul_ones,
      smul_smul]
  have hJM : J * M = (r * k) • J := by
    rw [← Matrix.mul_assoc, h.ones_mul_transpose_incMatrix, Matrix.smul_mul,
      h.ones_mul_incMatrix, smul_smul]
  have hJJ : J * J = (Fintype.card L : ℚ) • J := by
    ext
    simp [J, Matrix.mul_apply]
  have hX : (β • A) * (β • A) = ((r - ℓ) - 2 * ((k : ℚ) - y)) • (β • A) +
      ((r - ℓ - ((k : ℚ) - y)) * ((k : ℚ) - y)) • 1 +
      ((r - ℓ) * y + ℓ * k ^ 2 - 2 * y * (r * k) +
        y ^ 2 * Fintype.card L) • J := by
    rw [hβA]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hMM, hMJ, hJM, hJJ]
    module
  refine (SimpleGraph.exists_isSRGWith_iff_exists_adjMatrix_sq_eq (R := ℚ)).2
    ⟨β⁻¹ ^ 2 * ((r - ℓ) - 2 * ((k : ℚ) - y)) * β,
      β⁻¹ ^ 2 * ((r - ℓ - ((k : ℚ) - y)) * ((k : ℚ) - y)),
      β⁻¹ ^ 2 * ((r - ℓ) * y + ℓ * k ^ 2 - 2 * y * (r * k) +
        y ^ 2 * Fintype.card L), ?_⟩
  calc A ^ 2 = (β⁻¹ • (β • A)) * (β⁻¹ • (β • A)) := by rw [inv_smul_smul₀ hβ, sq]
    _ = β⁻¹ ^ 2 • ((β • A) * (β • A)) := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
    _ = _ := by
      rw [hX]
      module

end TauCeti.Design

namespace SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ : ℕ}

/-- **Strongly regular graphs with `ℓ = μ`.** If `G` is strongly regular with parameters
`(n, k, ℓ, ℓ)` and `2 ≤ k < n`, then adjacency is the incidence relation of a symmetric
`2`-`(n, k, ℓ)` design on the vertex set. -/
theorem IsSRGWith.isSymmetricDesign (h : G.IsSRGWith n k ℓ ℓ) (hk : 2 ≤ k) (hkn : k < n) :
    TauCeti.Design.IsSymmetricDesign G.Adj n k ℓ := by
  have hpair (p q : V) (hpq : p ≠ q) :
      Nat.card {l // G.Adj p l ∧ G.Adj q l} = ℓ := by
    rw [show Nat.card {l // G.Adj p l ∧ G.Adj q l} = Fintype.card (G.commonNeighbors p q) from
      by rw [← Nat.card_eq_fintype_card]; rfl]
    by_cases hadj : G.Adj p q
    · exact h.of_adj p q hadj
    · exact h.of_not_adj hpq hadj
  -- `0 < ℓ`: two neighbours of a vertex have this vertex as a common neighbour.
  have hℓ : 0 < ℓ := by
    obtain ⟨w⟩ : Nonempty V := by rw [← Fintype.card_pos_iff, h.card]; omega
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩ : ∃ a b : G.neighborSet w, a ≠ b := by
      rw [← Fintype.one_lt_card_iff, card_neighborSet_eq_degree, h.regular.degree_eq]
      omega
    rw [← hpair a b (fun e ↦ hab (Subtype.ext e))]
    exact Nat.card_pos_iff.2 ⟨⟨w, ha.symm, hb.symm⟩, inferInstance⟩
  refine ⟨⟨by rw [Nat.card_eq_fintype_card, h.card], fun l ↦ ?_, hpair, hk, hkn, hℓ⟩,
    by rw [Nat.card_eq_fintype_card, h.card]⟩
  rw [← h.regular.degree_eq l, ← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ G.adj_comm _ _)

/-- **Strongly regular graphs with `μ = ℓ + 2`.** If `G` is strongly regular with parameters
`(n, k, ℓ, ℓ + 2)` and `k + 1 < n`, then "equal or adjacent" is the incidence relation of a
symmetric `2`-`(n, k + 1, ℓ + 2)` design on the vertex set. -/
theorem IsSRGWith.isSymmetricDesign_eq_or_adj (h : G.IsSRGWith n k ℓ (ℓ + 2)) (hkn : k + 1 < n) :
    TauCeti.Design.IsSymmetricDesign (fun x y : V ↦ x = y ∨ G.Adj x y) n (k + 1) (ℓ + 2) := by
  classical
  have hc (p q : V) : #{l | G.Adj p l ∧ G.Adj q l} = Fintype.card (G.commonNeighbors p q) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    rfl
  have hpair (p q : V) (hpq : p ≠ q) :
      Nat.card {l // (p = l ∨ G.Adj p l) ∧ (q = l ∨ G.Adj q l)} = ℓ + 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    by_cases hadj : G.Adj p q
    · have hs : (univ.filter fun l ↦ (p = l ∨ G.Adj p l) ∧ (q = l ∨ G.Adj q l)) =
          insert p (insert q (univ.filter fun l ↦ G.Adj p l ∧ G.Adj q l)) := by
        ext l
        simp only [mem_filter, mem_univ, true_and, mem_insert]
        grind [SimpleGraph.adj_comm, SimpleGraph.irrefl]
      rw [hs, card_insert_of_notMem (by simp [hpq]), card_insert_of_notMem (by simp), hc,
        h.of_adj p q hadj]
    · have hs : (univ.filter fun l ↦ (p = l ∨ G.Adj p l) ∧ (q = l ∨ G.Adj q l)) =
          univ.filter fun l ↦ G.Adj p l ∧ G.Adj q l := by
        ext l
        simp only [mem_filter, mem_univ, true_and]
        grind [SimpleGraph.adj_comm, SimpleGraph.irrefl]
      rw [hs, hc, h.of_not_adj hpq hadj]
  -- `1 ≤ k`: in the edgeless graph two distinct vertices have no common neighbour.
  have hk : 1 ≤ k := by
    obtain ⟨p, q, hpq⟩ : ∃ p q : V, p ≠ q := Fintype.one_lt_card_iff.1 (by rw [h.card]; omega)
    by_contra hk0
    have hnadj (a b : V) : ¬G.Adj a b := fun hab ↦ by
      have := G.degree_pos_iff_exists_adj a |>.2 ⟨b, hab⟩
      rw [h.regular.degree_eq] at this
      omega
    have h0 : Fintype.card (G.commonNeighbors p q) = 0 :=
      Fintype.card_eq_zero_iff.2 ⟨fun ⟨l, hl⟩ ↦ hnadj p l hl.1⟩
    rw [h.of_not_adj hpq (hnadj p q)] at h0
    omega
  refine ⟨⟨by rw [Nat.card_eq_fintype_card, h.card], fun l ↦ ?_, hpair, by omega, hkn,
    by omega⟩, by rw [Nat.card_eq_fintype_card, h.card]⟩
  have hs : (univ.filter fun p ↦ p = l ∨ G.Adj p l) = insert l (G.neighborFinset l) := by
    ext p
    simp [G.adj_comm p l]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hs, card_insert_of_notMem (by simp),
    card_neighborFinset_eq_degree, h.regular.degree_eq]

end SimpleGraph

