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
the first `k` blocks exactly when it precedes their total size; it lies in the block `i` exactly
when it lies between the total sizes of the first `i` and the first `i + 1` blocks. This lets the
consecutive blocks of an arbitrary composition be used as the level sets of a monotone function,
and hence as the blocks of a standard parabolic subgroup of a symmetric group. Since every block is
nonempty, the total size of the first `i + j` blocks is at least that of the first `i` plus `j`.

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

/-- A position lies in the block `i` exactly when it lies between the total sizes of the first
`i` and the first `i + 1` blocks. -/
theorem val_index_eq_iff (c : Composition n) (x : Fin n) (i : ℕ) :
    (c.index x : ℕ) = i ↔ c.sizeUpTo i ≤ x ∧ (x : ℕ) < c.sizeUpTo (i + 1) := by
  have h₁ := c.index_lt_iff x i
  have h₂ := c.index_lt_iff x (i + 1)
  constructor
  · intro h
    exact ⟨not_lt.mp fun hx => (h ▸ h₁.mpr hx).false, h₂.mp (by omega)⟩
  · rintro ⟨hi, hx⟩
    have := h₂.mpr hx
    have := mt h₁.mp (not_lt.mpr hi)
    omega

/-- Every block has at least one element, so the total size of the first blocks grows by at least
one with each further block. -/
theorem sizeUpTo_add_le (c : Composition n) {i j : ℕ} (h : i + j ≤ c.length) :
    c.sizeUpTo i + j ≤ c.sizeUpTo (i + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h₁ := ih (by omega)
    have h₂ := c.sizeUpTo_strict_mono (i := i + j) (by omega)
    rw [show i + (j + 1) = i + j + 1 by omega]
    omega

/-- The block index of a position is at most the position, since every earlier block is nonempty. -/
theorem val_index_le (c : Composition n) (x : Fin n) : (c.index x : ℕ) ≤ x := by
  have h₁ := c.sizeUpTo_add_le (i := 0) (j := c.index x) (by omega)
  have h₂ := c.sizeUpTo_index_le x
  rw [sizeUpTo_zero, zero_add] at h₁
  omega

/-- The block-coordinate equivalence embeds the indicated position of the indicated block. -/
@[simp]
theorem blocksFinEquiv_apply (c : Composition n)
    (x : Σ i : Fin c.length, Fin (c.blocksFun i)) :
    c.blocksFinEquiv x = c.embedding x.1 x.2 := (rfl)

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

namespace CompositionAsSet

variable {n : ℕ}

/-- The subset of `{0, …, n - 2}` attached by `compositionAsSetEquiv` to a composition contains `i`
exactly when `i + 1` is a boundary. -/
theorem mem_compositionAsSetEquiv_iff (c : CompositionAsSet n) (i : Fin (n - 1)) :
    i ∈ compositionAsSetEquiv n c ↔ (⟨1 + i, by omega⟩ : Fin (n + 1)) ∈ c.boundaries :=
  Set.mem_toFinset

/-- The subsets of `{0, …, n - 2}` attached by `compositionAsSetEquiv` are ordered by inclusion as
the sets of boundaries are: one composition refines another exactly when its subset is larger. -/
theorem compositionAsSetEquiv_subset_iff {c d : CompositionAsSet n} :
    compositionAsSetEquiv n c ⊆ compositionAsSetEquiv n d ↔ c.boundaries ⊆ d.boundaries := by
  refine ⟨fun h j hj => ?_, fun h i hi => ?_⟩
  · rcases eq_or_ne j 0 with rfl | h₀
    · exact d.zero_mem
    rcases eq_or_ne j (Fin.last n) with rfl | hl
    · exact d.getLast_mem
    have h₀' : (j : ℕ) ≠ 0 := fun h' => h₀ (Fin.ext h')
    have hl' : (j : ℕ) ≠ n := fun h' => hl (Fin.ext h')
    have hj' : (⟨1 + (j - 1 : ℕ), by omega⟩ : Fin (n + 1)) = j := Fin.ext (by simp only; omega)
    have hi := (c.mem_compositionAsSetEquiv_iff ⟨j - 1, by omega⟩).mpr (by rwa [hj'])
    rw [← hj']
    exact (d.mem_compositionAsSetEquiv_iff _).mp (h hi)
  · exact (d.mem_compositionAsSetEquiv_iff i).mpr (h ((c.mem_compositionAsSetEquiv_iff i).mp hi))

/-- The subset of `{0, …, n - 2}` attached by `compositionAsSetEquiv` to a composition with `k`
blocks has `k - 1` elements, one for each boundary other than `0` and `n`. -/
theorem card_compositionAsSetEquiv (c : CompositionAsSet n) :
    (compositionAsSetEquiv n c).card = c.length - 1 := by
  rw [length]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h₁ := Finset.card_le_univ c.boundaries
    have h₂ : (compositionAsSetEquiv 0 c).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun i _ => by
        have := i.isLt
        omega)
    rw [Fintype.card_fin] at h₁
    omega
  let φ : Fin (n - 1) ↪ Fin (n + 1) := ⟨fun i => ⟨1 + i, by omega⟩, fun i j h => by
    simpa [Fin.ext_iff] using h⟩
  have hφ (i : Fin (n - 1)) : (φ i : ℕ) = 1 + i := rfl
  have hmap : (compositionAsSetEquiv n c).map φ = (c.boundaries.erase 0).erase (Fin.last n) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨fun h => ?_, fun h => ?_, (c.mem_compositionAsSetEquiv_iff i).mp hi⟩
      · rw [Fin.ext_iff, hφ, Fin.val_last] at h
        omega
      · rw [Fin.ext_iff, hφ, Fin.val_zero] at h
        omega
    · rintro ⟨hl, h₀, hj⟩
      have h₀' : (j : ℕ) ≠ 0 := fun h' => h₀ (Fin.ext h')
      have hl' : (j : ℕ) ≠ n := fun h' => hl (Fin.ext h')
      have hj' : (⟨1 + (j - 1 : ℕ), by omega⟩ : Fin (n + 1)) = j := Fin.ext (by simp only; omega)
      exact ⟨⟨j - 1, by omega⟩, (c.mem_compositionAsSetEquiv_iff _).mpr (by rwa [hj']),
        Fin.ext (by rw [hφ]; simp only; omega)⟩
  have h0 : (0 : Fin (n + 1)) ≠ Fin.last n := by simp [Fin.ext_iff]; omega
  rw [← Finset.card_map φ, hmap, Finset.card_erase_of_mem (Finset.mem_erase.mpr
    ⟨h0.symm, c.getLast_mem⟩), Finset.card_erase_of_mem c.zero_mem]

end CompositionAsSet

namespace Composition

variable {n : ℕ}

/-- Two adjacent positions `i` and `i + 1` lie in different blocks of a composition exactly when `i`
belongs to the subset of `{0, …, n - 2}` attached to the composition by `compositionAsSetEquiv`,
that is, when `i + 1` is a boundary. -/
theorem mem_compositionAsSetEquiv_iff_index_ne (c : Composition n) (i : Fin (n - 1)) :
    i ∈ compositionAsSetEquiv n c.toCompositionAsSet ↔
      c.index ⟨i, by omega⟩ ≠ c.index ⟨i + 1, by omega⟩ := by
  rw [CompositionAsSet.mem_compositionAsSetEquiv_iff, toCompositionAsSet_boundaries]
  simp only [boundaries, boundary, Finset.mem_map, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding, OrderEmbedding.coe_ofStrictMono, Fin.ext_iff]
  constructor
  · rintro ⟨k, hk⟩ h
    have h₁ := (c.index_lt_iff ⟨i, by omega⟩ k).mpr (by simp only; omega)
    have h₂ := mt (c.index_lt_iff ⟨i + 1, by omega⟩ k).mp (by simp only; omega)
    rw [h] at h₁
    exact h₂ h₁
  · intro h
    have hle := c.index_mono (show (⟨i, by omega⟩ : Fin n) ≤ ⟨i + 1, by omega⟩ by
      rw [Fin.le_def]; exact Nat.le_succ _)
    have hlt := (c.index_lt_iff ⟨i, by omega⟩ (c.index ⟨i + 1, by omega⟩)).mp
      (Fin.lt_def.mp (lt_of_le_of_ne hle h))
    have := c.sizeUpTo_index_le ⟨i + 1, by omega⟩
    dsimp only at hlt this
    exact ⟨(c.index ⟨i + 1, by omega⟩).castSucc, by rw [Fin.val_castSucc]; omega⟩

end Composition
