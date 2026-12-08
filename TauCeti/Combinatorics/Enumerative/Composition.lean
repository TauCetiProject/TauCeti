/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finsupp.Weight
import TauCeti.Data.Finsupp.Single

/-!
# Order of the blocks of a composition

The block index of a position in a composition is monotone, and a position lies in one of
the first `k` blocks exactly when it precedes their total size. This lets the consecutive
blocks of an arbitrary composition be used as the level sets of a monotone function,
and hence as the blocks of a standard parabolic subgroup of a symmetric group.

Compositions of all sizes together are the lists of natural numbers, through
`Composition.sigmaEquivList`, which lowers every block by one. This identifies the words of a free
monoid on `ℕ` with compositions.

A composition also splits after any number `i` of its blocks, into the composition
`Composition.take c i` of the first `i` blocks and the composition `Composition.drop c i` of
the remaining ones. These are the two halves in the deconcatenation coproduct of the
quasisymmetric functions.

## The composition of an exponent vector

For a linearly ordered alphabet `σ`, an exponent vector `t : σ →₀ ℕ` of degree `n` has a
composition of `n`: its blocks are the nonzero values of `t`, read in the increasing order of the
letters (`Composition.ofFinsupp`). Enumerating the support of `t` increasingly by `φ`, the vector
`t` is the exponent vector `∑ᵢ single (φ i) (aᵢ)` of the monomial `∏ᵢ x_(φ i)^(aᵢ)` of its
composition `(a_0, …, a_(k-1))` (`Composition.sum_single_ofFinsupp_blocksFun`). Conversely, the
composition of `∑ᵢ single (φ i) (cᵢ)` is `c` for every strictly increasing `φ`
(`Composition.ofFinsupp_sum_single`), so a monomial of this shape determines its composition.
These are the monomials whose coefficients make up a quasisymmetric polynomial.
-/

public section

namespace Composition

variable {n : ℕ}

/-- Positions in a composition encounter its blocks in increasing order. -/
theorem index_mono (c : Composition n) : Monotone c.index := by
  intro a b hab
  exact Nat.find_mono (fun i hi ↦ ⟨lt_of_le_of_lt (Fin.le_def.mp hab) hi.1, hi.2⟩)

/-- A position lies in one of the first `k` blocks exactly when it precedes the total size of
those blocks. -/
theorem index_lt_iff (c : Composition n) (x : Fin n) (k : ℕ) :
    (c.index x : ℕ) < k ↔ (x : ℕ) < c.sizeUpTo k := by
  constructor
  · intro h
    exact (c.lt_sizeUpTo_index_succ x).trans_le (c.monotone_sizeUpTo h)
  · intro h
    by_contra hk
    exact ((c.monotone_sizeUpTo (not_lt.mp hk)).trans (c.sizeUpTo_index_le x)).not_gt h

/-- The block-coordinate equivalence embeds the indicated position of the indicated block. -/
@[simp]
theorem blocksFinEquiv_apply (c : Composition n)
    (x : Σ i : Fin c.length, Fin (c.blocksFun i)) :
    c.blocksFinEquiv x = c.embedding x.1 x.2 := (rfl)

/-- Compositions of all sizes are the lists of natural numbers: a composition `(a₁, …, a_k)` of
`n` corresponds to the list `[a₁ - 1, …, a_k - 1]`, and a list `[r₁, …, r_k]` to the composition
`(r₁ + 1, …, r_k + 1)` of `r₁ + ⋯ + r_k + k`. -/
def sigmaEquivList : (Σ n, Composition n) ≃ List ℕ where
  toFun c := c.2.blocks.map (· - 1)
  invFun l := ⟨(l.map (· + 1)).sum, ⟨l.map (· + 1), by simp, rfl⟩⟩
  left_inv c := by
    refine Composition.sigma_eq_iff_blocks_eq.mpr ?_
    dsimp only
    rw [List.map_map]
    exact (List.map_congr_left fun i hi => Nat.sub_add_cancel (c.2.blocks_pos hi)).trans
      (List.map_id _)
  right_inv l := by simp [Function.comp_def]

@[simp]
theorem sigmaEquivList_apply (c : Σ n, Composition n) :
    sigmaEquivList c = c.2.blocks.map (· - 1) := (rfl)

@[simp]
theorem sigmaEquivList_symm_apply_fst (l : List ℕ) :
    (sigmaEquivList.symm l).1 = (l.map (· + 1)).sum := (rfl)

@[simp]
theorem sigmaEquivList_symm_apply_snd_blocks (l : List ℕ) :
    (sigmaEquivList.symm l).2.blocks = l.map (· + 1) := (rfl)

/-- The composition of `c.sizeUpTo i` formed by the first `i` blocks of `c`. -/
def take (c : Composition n) (i : ℕ) : Composition (c.sizeUpTo i) where
  blocks := c.blocks.take i
  blocks_pos h := c.blocks_pos (List.mem_of_mem_take h)
  blocks_sum := rfl

/-- The composition of `n - c.sizeUpTo i` formed by the blocks of `c` after the first `i`. -/
def drop (c : Composition n) (i : ℕ) : Composition (n - c.sizeUpTo i) where
  blocks := c.blocks.drop i
  blocks_pos h := c.blocks_pos (List.mem_of_mem_drop h)
  blocks_sum := Nat.eq_sub_of_add_eq' <| by rw [sizeUpTo, List.sum_take_add_sum_drop, c.blocks_sum]

@[simp]
theorem take_blocks (c : Composition n) (i : ℕ) : (c.take i).blocks = c.blocks.take i := (rfl)

@[simp]
theorem drop_blocks (c : Composition n) (i : ℕ) : (c.drop i).blocks = c.blocks.drop i := (rfl)

@[simp]
theorem length_take (c : Composition n) (i : ℕ) : (c.take i).length = min i c.length := by
  simp [Composition.length]

@[simp]
theorem length_drop (c : Composition n) (i : ℕ) : (c.drop i).length = c.length - i := by
  simp [Composition.length]

/-- The `j`-th block of `c.take i` is the `j`-th block of `c`. -/
@[simp]
theorem take_blocksFun (c : Composition n) (i : ℕ) (j : Fin (c.take i).length) :
    (c.take i).blocksFun j = c.blocksFun ⟨j, j.isLt.trans_le (by simp)⟩ := by
  simp [blocksFun]

/-- The `j`-th block of `c.drop i` is the `(i + j)`-th block of `c`. -/
@[simp]
theorem drop_blocksFun (c : Composition n) (i : ℕ) (j : Fin (c.drop i).length) :
    (c.drop i).blocksFun j =
      c.blocksFun ⟨i + j, Nat.lt_sub_iff_add_lt'.mp (c.length_drop i ▸ j.isLt)⟩ := by
  simp [blocksFun]

/-! ### The composition of an exponent vector -/

section ofFinsupp

open Finsupp

/-- The exponent vector `∑ᵢ single (φ i) (cᵢ)` of the monomial `∏ᵢ x_(φ i)^(cᵢ)` of a composition
`c` of `n` has degree `n`. -/
theorem degree_sum_single_blocksFun {σ : Type*} (c : Composition n) (φ : Fin c.length → σ) :
    (∑ i, Finsupp.single (φ i) (c.blocksFun i)).degree = n := by
  rw [map_sum]
  simp only [degree_single, c.sum_blocksFun]

variable {σ : Type*} [LinearOrder σ]

/-- **The composition of an exponent vector** `t` of degree `n`: its blocks are the nonzero values
of `t`, read in the increasing order of the letters. -/
def ofFinsupp (t : σ →₀ ℕ) (h : t.degree = n) : Composition n where
  blocks := (t.support.sort (· ≤ ·)).map t
  blocks_pos hi := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
    exact Nat.pos_of_ne_zero (mem_support_iff.mp ((t.support.mem_sort _).mp hx))
  blocks_sum := by
    -- Sorting the support permutes it, which does not change the sum.
    rw [← h, degree_apply, ← Finset.sum_map_toList]
    exact ((t.support.sort_perm_toList _).map t).sum_eq

/-- The blocks of the composition of an exponent vector are its values on its support, sorted
increasingly. -/
@[simp]
theorem ofFinsupp_blocks (t : σ →₀ ℕ) (h : t.degree = n) :
    (ofFinsupp t h).blocks = (t.support.sort (· ≤ ·)).map t :=
  (rfl)

/-- The composition of an exponent vector has one block for each letter of its support. -/
@[simp]
theorem ofFinsupp_length (t : σ →₀ ℕ) (h : t.degree = n) :
    (ofFinsupp t h).length = t.support.card := by
  rw [← blocks_length, ofFinsupp_blocks, List.length_map, Finset.length_sort]

/-- The `i`th block of the composition of an exponent vector `t` is the value of `t` at the `i`th
letter of its support. -/
theorem ofFinsupp_blocksFun (t : σ →₀ ℕ) (h : t.degree = n) (i : Fin (ofFinsupp t h).length) :
    (ofFinsupp t h).blocksFun i = t (t.support.orderEmbOfFin (ofFinsupp_length t h).symm i) := by
  simp only [blocksFun, ofFinsupp_blocks, List.get_eq_getElem, List.getElem_map,
    Finset.orderEmbOfFin_apply, Fin.getElem_fin]

/-- **An exponent vector is the monomial of its composition**: enumerating the support of `t`
increasingly by `φ`, `t = ∑ᵢ single (φ i) (aᵢ)` for the composition `(a_0, …, a_(k-1))` of
`t`. -/
theorem sum_single_ofFinsupp_blocksFun (t : σ →₀ ℕ) (h : t.degree = n) :
    ∑ i, Finsupp.single (t.support.orderEmbOfFin (ofFinsupp_length t h).symm i)
      ((ofFinsupp t h).blocksFun i) = t := by
  set φ := t.support.orderEmbOfFin (ofFinsupp_length t h).symm
  calc ∑ i, Finsupp.single (φ i) ((ofFinsupp t h).blocksFun i)
      = ∑ x ∈ Finset.univ.map φ.toEmbedding, Finsupp.single x (t x) := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun i _ => congrArg _ (ofFinsupp_blocksFun t h i)
    _ = t := by rw [Finset.map_orderEmbOfFin_univ]; exact t.sum_single

/-- **The composition of the monomial of a composition**: for a strictly increasing `φ`, the
composition of the exponent vector `∑ᵢ single (φ i) (cᵢ)` of `∏ᵢ x_(φ i)^(cᵢ)` is `c`. -/
theorem ofFinsupp_sum_single (c : Composition n) {φ : Fin c.length → σ} (hφ : StrictMono φ) :
    ofFinsupp (∑ i, Finsupp.single (φ i) (c.blocksFun i)) (c.degree_sum_single_blocksFun φ) =
      c := by
  classical
  set t : σ →₀ ℕ := ∑ i, Finsupp.single (φ i) (c.blocksFun i)
  have ht : ∀ i, t (φ i) = c.blocksFun i := fun i => by
    simp [t, Finsupp.finsetSum_apply, Finsupp.single_apply, hφ.injective.eq_iff]
  have hsupp : t.support = Finset.univ.image φ := by
    refine (support_finsetSum_single_subset _ _ _).antisymm fun x hx => ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    rw [mem_support_iff, ht]
    exact Nat.one_le_iff_ne_zero.mp (c.one_le_blocksFun i)
  have hcard : t.support.card = c.length := by
    rw [hsupp, Finset.card_image_of_injective _ hφ.injective, Finset.card_univ, Fintype.card_fin]
  -- `φ` is the increasing enumeration of the support of `t`.
  have hφ' : φ = t.support.orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard (fun i => hsupp ▸ Finset.mem_image_of_mem φ
      (Finset.mem_univ i)) hφ
  refine Composition.ext ?_
  rw [ofFinsupp_blocks, ← Finset.listMap_orderEmbOfFin_finRange t.support hcard, ← hφ',
    ← c.ofFn_blocksFun]
  simp only [List.map_map, List.ofFn_eq_map]
  exact List.map_congr_left fun i _ => ht i

end ofFinsupp

end Composition
