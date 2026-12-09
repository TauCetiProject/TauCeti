/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finsupp.Weight
import TauCeti.Data.Finset.Basic
import TauCeti.Data.Finsupp.Single

/-!
# Order of the blocks of a composition

The block index of a position in a composition is monotone, and a position lies in one of
the first `k` blocks exactly when it precedes their total size. This lets the consecutive
blocks of an arbitrary composition be used as the level sets of a monotone function,
and hence as the blocks of a standard parabolic subgroup of a symmetric group.

The boundaries of a composition, the partial sums of its blocks, determine it
(`Composition.boundaries_injective`), and two adjacent positions lie in different blocks exactly
when the second one is a boundary (`Composition.index_lt_index_iff_castSucc_mem_boundaries`).
Since `0` and `n` are always boundaries, an inclusion between the boundaries of two compositions
only needs to be checked at the interior points (`Composition.boundaries_subset_boundaries_iff`).
The composition `(1, …, 1)` has every point as a boundary, and the composition `(n)` only `0` and
`n`. Through their boundaries, the compositions between two compositions `α` and `γ` in the
refinement order are the sets between `α.boundaries` and `γ.boundaries`, so the alternating sum
`∑ (-1)^(ℓ(β) - ℓ(α))` over them is `1` if `α = γ` and `0` otherwise
(`Composition.sum_neg_one_pow_length_sub_length`).

A word `f : Fin n → τ` over a linear order is cut before each strict ascent by the composition
`TauCeti.ascentComposition f`. For a weakly increasing word its blocks are the maximal constant
runs: the word is constant on each block (`TauCeti.apply_blockStart_index`), its values at the
first positions `Composition.blockStart` of the blocks strictly increase
(`TauCeti.strictMono_apply_blockStart`), and `φ ∘ β.index` has ascent composition `β` for every
strictly increasing `φ` (`TauCeti.ascentComposition_comp_index`).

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

/-- The `k`-th boundary of a composition is the total size of its first `k` blocks. -/
@[simp]
theorem val_boundary (c : Composition n) (k : Fin (c.length + 1)) :
    (c.boundary k : ℕ) = c.sizeUpTo k :=
  (rfl)

/-- `0` is a boundary of every composition. -/
@[simp]
theorem zero_mem_boundaries (c : Composition n) : 0 ∈ c.boundaries := by
  simpa only [toCompositionAsSet_boundaries] using c.toCompositionAsSet.zero_mem

/-- `n` is a boundary of every composition of `n`. -/
@[simp]
theorem last_mem_boundaries (c : Composition n) : Fin.last n ∈ c.boundaries := by
  simpa only [toCompositionAsSet_boundaries] using c.toCompositionAsSet.getLast_mem

/-- A point of `Fin (n + 1)` is a boundary of a composition exactly when it is the total size of
its first `k` blocks for some `k`. -/
theorem mem_boundaries_iff (c : Composition n) {j : Fin (n + 1)} :
    j ∈ c.boundaries ↔ ∃ k, c.sizeUpTo k = j := by
  -- The boundaries are the range of `c.boundary`; a witness `k` past `c.length` is clamped to it.
  rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin _ c.card_boundaries_eq_succ_length,
    orderEmbOfFin_boundaries]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, (c.val_boundary k).symm⟩
  · rintro ⟨k, hk⟩
    have hclamp : c.sizeUpTo (min k c.length) = c.sizeUpTo k := by
      rcases le_total k c.length with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, sizeUpTo_length, sizeUpTo_ofLength_le _ _ h]
    exact ⟨⟨min k c.length, Nat.lt_succ_of_le (min_le_right _ _)⟩,
      Fin.ext (by rw [val_boundary, hclamp, hk])⟩

/-- Two compositions with the same boundaries are equal. -/
theorem boundaries_injective : Function.Injective (boundaries : Composition n → _) := by
  intro c d h
  apply (compositionEquiv n).injective
  ext1
  simpa only [compositionEquiv, Equiv.coe_fn_mk, toCompositionAsSet_boundaries] using h

/-- One composition has all the boundaries of another exactly when it does at the interior
points, since every composition has the boundaries `0` and `n`. -/
theorem boundaries_subset_boundaries_iff {c d : Composition n} :
    c.boundaries ⊆ d.boundaries ↔ ∀ i k : Fin n, (k : ℕ) = i + 1 →
      k.castSucc ∈ c.boundaries → k.castSucc ∈ d.boundaries := by
  refine ⟨fun h _ _ _ hk => h hk, fun h j hj => ?_⟩
  rcases j.eq_castSucc_or_eq_last with ⟨k, rfl⟩ | rfl
  · rcases Nat.eq_zero_or_pos k with hk | hk
    · have hk0 : k.castSucc = 0 := Fin.ext hk
      rw [hk0]
      exact d.zero_mem_boundaries
    · exact h ⟨k - 1, by omega⟩ k (by simp only; omega) hj
  · exact d.last_mem_boundaries

/-- Every point of `Fin (n + 1)` is a boundary of the composition `(1, …, 1)`. -/
@[simp]
theorem boundaries_ones : (ones n).boundaries = Finset.univ := by
  refine Finset.eq_univ_of_forall fun j => (ones n).mem_boundaries_iff.mpr ⟨j, ?_⟩
  rw [ones_sizeUpTo, min_eq_left (Nat.lt_succ_iff.mp j.isLt)]

/-- The only boundaries of the composition `(n)` with a single block are `0` and `n`. -/
@[simp]
theorem boundaries_single (h : 0 < n) : (single n h).boundaries = {0, Fin.last n} := by
  ext j
  simp only [mem_boundaries_iff, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
    Fin.val_zero, Fin.val_last]
  constructor
  · rintro ⟨k, hk⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact Or.inl (by rw [← hk, sizeUpTo_zero])
    · rw [sizeUpTo_ofLength_le _ _ (by rwa [single_length])] at hk
      exact Or.inr hk.symm
  · rintro (hj | hj)
    · exact ⟨0, by rw [sizeUpTo_zero, hj]⟩
    · exact ⟨1, by rw [sizeUpTo_ofLength_le _ _ (by rw [single_length]), hj]⟩

/-- Two adjacent positions `i` and `k = i + 1` lie in different blocks of a composition exactly
when `k` is a boundary, that is, when `k` starts a block. -/
theorem index_lt_index_iff_castSucc_mem_boundaries (c : Composition n) {i k : Fin n}
    (hik : (k : ℕ) = i + 1) : c.index i < c.index k ↔ k.castSucc ∈ c.boundaries := by
  rw [c.mem_boundaries_iff, Fin.lt_def]
  constructor
  · intro h
    have h₁ := (c.index_lt_iff i _).mp h
    have h₂ := c.sizeUpTo_index_le k
    exact ⟨c.index k, by rw [Fin.val_castSucc]; omega⟩
  · rintro ⟨m, hm⟩
    rw [Fin.val_castSucc] at hm
    have h₁ : (c.index i : ℕ) < m := (c.index_lt_iff i m).mpr (by omega)
    have h₂ : ¬ (c.index k : ℕ) < m := fun h => by
      have := (c.index_lt_iff k m).mp h
      omega
    omega

/-- **The Möbius function of the refinement order on compositions**: the signed sum
`∑ (-1)^(ℓ(β) - ℓ(α))` over the compositions `β` whose boundaries lie between those of `α` and
those of `γ` is `1` if `α = γ` and `0` otherwise. Through the boundaries, these `β` are the sets
between `α.boundaries` and `γ.boundaries`, and `ℓ(β) - ℓ(α)` is the difference of their sizes. -/
theorem sum_neg_one_pow_length_sub_length {R : Type*} [Ring R] (α γ : Composition n) :
    ∑ β : Composition n with α.boundaries ⊆ β.boundaries ∧ β.boundaries ⊆ γ.boundaries,
        (-1 : R) ^ (β.length - α.length) =
      if α = γ then 1 else 0 := by
  classical
  rw [← if_congr boundaries_injective.eq_iff rfl rfl,
    ← Finset.sum_Icc_neg_one_pow_card_sub_card_left]
  refine Finset.sum_nbij boundaries (fun β hβ => ?_) (fun β _ β' _ h => boundaries_injective h)
    (fun u hu => ?_) (fun β _ => ?_)
  · simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] using hβ
  · obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hu
    refine ⟨CompositionAsSet.toComposition
      ⟨u, h₁ α.zero_mem_boundaries, h₁ α.last_mem_boundaries⟩, ?_, ?_⟩ <;>
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        CompositionAsSet.toComposition_boundaries]
    exact ⟨h₁, h₂⟩
  · rw [card_boundaries_eq_succ_length, card_boundaries_eq_succ_length]
    congr 1
    omega

/-- The block-coordinate equivalence embeds the indicated position of the indicated block. -/
@[simp]
theorem blocksFinEquiv_apply (c : Composition n)
    (x : Σ i : Fin c.length, Fin (c.blocksFun i)) :
    c.blocksFinEquiv x = c.embedding x.1 x.2 := (rfl)

/-- The first position of the block `k` of a composition. -/
def blockStart (c : Composition n) (k : Fin c.length) : Fin n :=
  c.embedding k ⟨0, c.one_le_blocksFun k⟩

/-- The block `k` of a composition starts after the first `k` blocks. -/
theorem val_blockStart (c : Composition n) (k : Fin c.length) :
    (c.blockStart k : ℕ) = c.sizeUpTo k := by
  simp only [blockStart, coe_embedding, add_zero]

/-- The first position of the block `k` lies in the block `k`. -/
@[simp]
theorem index_blockStart (c : Composition n) (k : Fin c.length) : c.index (c.blockStart k) = k :=
  c.index_embedding k _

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

namespace TauCeti

open Finset

/-! ### Cutting a word at its strict ascents -/

variable {n : ℕ} {τ : Type*} [LinearOrder τ]

open Classical in
/-- The composition of `n` that cuts a word `f : Fin n → τ` before each strict ascent: its
boundaries are `0`, `n` and the positions `k = i + 1` with `f i < f k`. For a weakly increasing
word, its blocks are the maximal constant runs of `f`. -/
noncomputable def ascentComposition (f : Fin n → τ) : Composition n :=
  CompositionAsSet.toComposition
    { boundaries := univ.filter fun j => j = 0 ∨ j = Fin.last n ∨
        ∃ i k : Fin n, (k : ℕ) = i + 1 ∧ k.castSucc = j ∧ f i < f k
      zero_mem := by simp
      getLast_mem := by simp }

/-- An interior point `k = i + 1` is a boundary of the ascent composition of `f` exactly when `f`
strictly ascends from `i` to `k`. -/
theorem castSucc_mem_boundaries_ascentComposition {f : Fin n → τ} {i k : Fin n}
    (hik : (k : ℕ) = i + 1) : k.castSucc ∈ (ascentComposition f).boundaries ↔ f i < f k := by
  simp only [ascentComposition, CompositionAsSet.toComposition_boundaries, mem_filter, mem_univ,
    true_and]
  refine ⟨?_, fun h => Or.inr (Or.inr ⟨i, k, hik, rfl, h⟩)⟩
  -- `k` is neither endpoint: it follows `i`, and it is a position of the word.
  have h0 : k.castSucc ≠ 0 := fun h => by simp [Fin.ext_iff] at h; omega
  rintro (h | h | ⟨i', k', hik', hk, h⟩)
  · exact absurd h h0
  · exact absurd h (Fin.castSucc_lt_last k).ne
  · obtain rfl := Fin.castSucc_injective _ hk
    obtain rfl : i' = i := Fin.ext (by omega)
    exact h

/-- A word strictly increases at every interior boundary of `α` exactly when its ascent
composition refines `α`. -/
theorem boundaries_subset_boundaries_ascentComposition_iff {α : Composition n} {f : Fin n → τ} :
    α.boundaries ⊆ (ascentComposition f).boundaries ↔
      ∀ i k : Fin n, (k : ℕ) = i + 1 → k.castSucc ∈ α.boundaries → f i < f k := by
  rw [Composition.boundaries_subset_boundaries_iff]
  exact ⟨fun h i k hik hk => (castSucc_mem_boundaries_ascentComposition hik).mp (h i k hik hk),
    fun h i k hik hk => (castSucc_mem_boundaries_ascentComposition hik).mpr (h i k hik hk)⟩

/-- Composing a strictly increasing map `φ` with the block index of `β` gives a word whose
ascent composition is `β`. -/
theorem ascentComposition_comp_index (β : Composition n) {φ : Fin β.length → τ}
    (hφ : StrictMono φ) : ascentComposition (φ ∘ β.index) = β := by
  refine Composition.boundaries_injective (subset_antisymm ?_ ?_) <;>
    refine Composition.boundaries_subset_boundaries_iff.mpr fun i k hik hk => ?_
  · rw [← β.index_lt_index_iff_castSucc_mem_boundaries hik, ← hφ.lt_iff_lt]
    exact (castSucc_mem_boundaries_ascentComposition hik).mp hk
  · exact (castSucc_mem_boundaries_ascentComposition hik).mpr
      (hφ ((β.index_lt_index_iff_castSucc_mem_boundaries hik).mpr hk))

/-- A weakly increasing word with ascent composition `β` is constant on each block of `β`: its
letter at a position `i` is its letter at the first position of the block of `i`. -/
theorem apply_blockStart_index {β : Composition n} {f : Fin n → τ} (hf : Monotone f)
    (hβ : ascentComposition f = β) (i : Fin n) : f (β.blockStart (β.index i)) = f i := by
  obtain ⟨m, hm⟩ : ∃ m, (i : ℕ) = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing i with
  | _ m ih =>
  rcases (β.sizeUpTo_index_le i).eq_or_lt with h | h
  · have hstart : β.blockStart (β.index i) = i := Fin.ext (by rw [β.val_blockStart, h])
    rw [hstart]
  -- Otherwise the previous position `i'` lies in the same block and carries the same letter.
  let i' : Fin n := ⟨i - 1, by omega⟩
  have hii' : (i : ℕ) = i' + 1 := by simp only [i']; omega
  have hle : i' ≤ i := Fin.le_def.mpr (by simp only [i']; omega)
  have hidx : β.index i' = β.index i := by
    refine le_antisymm (β.index_mono hle) (not_lt.mp fun hlt => ?_)
    have := (β.index_lt_iff i' _).mp (Fin.lt_def.mp hlt)
    simp only [i'] at this
    omega
  have hnot : ¬ f i' < f i := fun hlt => by
    have hmem := (castSucc_mem_boundaries_ascentComposition hii').mpr hlt
    rw [hβ, ← β.index_lt_index_iff_castSucc_mem_boundaries hii', hidx] at hmem
    exact lt_irrefl _ hmem
  rw [← hidx, ih i' (by simp only [i']; omega) i' rfl]
  exact le_antisymm (hf hle) (not_lt.mp hnot)

/-- The letters of a weakly increasing word with ascent composition `β` at the first positions of
the blocks of `β` strictly increase. -/
theorem strictMono_apply_blockStart {β : Composition n} {f : Fin n → τ} (hf : Monotone f)
    (hβ : ascentComposition f = β) : StrictMono fun k => f (β.blockStart k) := by
  intro k k' hkk'
  -- The position `q` just before the start `p` of the block `k'` lies at or after the start of the
  -- block `k`, and `f` strictly ascends from `q` to `p`.
  have hlt : β.sizeUpTo k < β.sizeUpTo k' :=
    (β.sizeUpTo_strict_mono k.isLt).trans_le (β.monotone_sizeUpTo (Fin.lt_def.mp hkk'))
  have hp := β.val_blockStart k'
  let q : Fin n := ⟨β.sizeUpTo k' - 1, by omega⟩
  have hpq : (β.blockStart k' : ℕ) = q + 1 := by simp only [q]; omega
  have hmem : (β.blockStart k').castSucc ∈ (ascentComposition f).boundaries := by
    rw [hβ, β.mem_boundaries_iff]
    exact ⟨k', by rw [Fin.val_castSucc, hp]⟩
  calc f (β.blockStart k) ≤ f q :=
        hf (Fin.le_def.mpr (by simp only [q, Composition.val_blockStart]; omega))
    _ < f (β.blockStart k') := (castSucc_mem_boundaries_ascentComposition hpq).mp hmem

end TauCeti
