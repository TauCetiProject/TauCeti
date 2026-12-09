/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Finset.Interval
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

Compositions of all sizes together are the lists of natural numbers, through
`Composition.sigmaEquivList`, which lowers every block by one. This identifies the words of a free
monoid on `ℕ` with compositions.

## Coarsening, concatenation and near-concatenation

A composition `β` of `n` is coarser than `α`, and `α` refines `β`, when the boundaries of `β` are
among those of `α`. Through their boundaries, the compositions between two compositions in this
order are the sets between their boundaries (`Composition.sum_boundaries_mem_Icc`), so the signed
sums `∑ (-1)^(ℓ(β) - ℓ(α))` and `∑ (-1)^(ℓ(γ) - ℓ(β))` over the `β` between `α` and `γ` are `1`
if `α = γ` and `0` otherwise (`Composition.sum_neg_one_pow_length_sub_length` and
`Composition.sum_neg_one_pow_length_sub_length_right`).

The boundaries of a concatenation `α.append β` of compositions of `m` and of `n` are those of `α`
and those of `β` shifted by `m` (`Composition.boundaries_append`). The near-concatenation
`α.nearAppend β` merges the last block of `α` with the first block of `β`
(`Composition.nearAppend_append_single_blocks`); for nonempty `α` and `β` its boundaries are those
of `α.append β` other than `m` (`Composition.boundaries_nearAppend`). Hence the compositions
coarser than `α.append β` are the `γ.append δ` and the `γ.nearAppend δ`, for `γ` coarser than `α`
and `δ` coarser than `β` (`Composition.sum_boundaries_subset_append`), and those coarser than
`α.nearAppend β` are the `γ.nearAppend δ` (`Composition.sum_boundaries_subset_nearAppend`). These
are the combinatorics of the product of ribbon functions.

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

/-! ### Coarsening through boundaries

A composition `β` of `n` is coarser than `α`, and `α` refines `β`, when the boundaries of `β` are
among those of `α`. Every set of points of `Fin (n + 1)` containing `0` and `n` is the set of
boundaries of exactly one composition, so the compositions between two compositions in this order
are the sets between their boundaries. -/

/-- Two compositions with the same boundaries are equal. -/
theorem boundaries_injective : Function.Injective (boundaries : Composition n → _) :=
  fun _ _ h => (compositionEquiv n).injective (CompositionAsSet.ext h)

/-- The compositions `β` whose boundaries lie between those of `γ` and those of `α` correspond,
through their boundaries, to the sets of points between `γ.boundaries` and `α.boundaries`. -/
theorem sum_boundaries_mem_Icc {M : Type*} [AddCommMonoid M] (γ α : Composition n)
    (f : Finset (Fin (n + 1)) → M) :
    ∑ β : Composition n with γ.boundaries ⊆ β.boundaries ∧ β.boundaries ⊆ α.boundaries,
        f β.boundaries =
      ∑ s ∈ Finset.Icc γ.boundaries α.boundaries, f s := by
  refine Finset.sum_nbij boundaries (fun β hβ => ?_)
    (fun β _ β' _ h => boundaries_injective h)
    (fun s hs => ?_) fun _ _ => rfl
  · simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] using hβ
  · obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.1 hs
    refine ⟨CompositionAsSet.toComposition
      ⟨s, h₁ γ.toCompositionAsSet.zero_mem, h₁ γ.toCompositionAsSet.getLast_mem⟩, ?_, ?_⟩ <;>
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        CompositionAsSet.toComposition_boundaries]
    exact ⟨h₁, h₂⟩

/-- A coarser composition has at most as many parts. -/
theorem length_le_length_of_boundaries_subset {α β : Composition n}
    (h : β.boundaries ⊆ α.boundaries) : β.length ≤ α.length := by
  have := Finset.card_le_card h
  rw [card_boundaries_eq_succ_length, card_boundaries_eq_succ_length] at this
  omega

/-- Interchanging a double sum over a composition `β` coarser than `α` and a composition `γ`
coarser than `β`: it is a sum over the `γ` coarser than `α` and the `β` between them. -/
theorem sum_sum_boundaries_subset_comm {M : Type*} [AddCommMonoid M] (α : Composition n)
    (f : Composition n → Composition n → M) :
    ∑ β : Composition n with β.boundaries ⊆ α.boundaries,
        ∑ γ : Composition n with γ.boundaries ⊆ β.boundaries, f β γ =
      ∑ γ : Composition n with γ.boundaries ⊆ α.boundaries,
        ∑ β : Composition n with γ.boundaries ⊆ β.boundaries ∧ β.boundaries ⊆ α.boundaries,
          f β γ := by
  refine Finset.sum_comm' fun β γ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hβ, hγ⟩ => ⟨⟨hγ, hβ⟩, hγ.trans hβ⟩, fun ⟨⟨hγ, hβ⟩, _⟩ => ⟨hβ, hγ⟩⟩

/-- **The Möbius function of the refinement order on compositions**: the signed sum
`∑ (-1)^(ℓ(β) - ℓ(α))` over the compositions `β` whose boundaries lie between those of `α` and
those of `γ` is `1` if `α = γ` and `0` otherwise. -/
theorem sum_neg_one_pow_length_sub_length {R : Type*} [Ring R] (α γ : Composition n) :
    ∑ β : Composition n with α.boundaries ⊆ β.boundaries ∧ β.boundaries ⊆ γ.boundaries,
        (-1 : R) ^ (β.length - α.length) =
      if α = γ then 1 else 0 := by
  rw [← if_congr boundaries_injective.eq_iff rfl rfl,
    ← Finset.sum_Icc_neg_one_pow_card_sub_card_left,
    ← sum_boundaries_mem_Icc α γ fun s => (-1 : R) ^ (s.card - α.boundaries.card)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [card_boundaries_eq_succ_length, card_boundaries_eq_succ_length, Nat.add_sub_add_right]

/-- The signed sum `∑ (-1)^(ℓ(γ) - ℓ(β))` over the compositions `β` whose boundaries lie between
those of `α` and those of `γ` is `1` if `α = γ` and `0` otherwise. -/
theorem sum_neg_one_pow_length_sub_length_right {R : Type*} [Ring R] (α γ : Composition n) :
    ∑ β : Composition n with α.boundaries ⊆ β.boundaries ∧ β.boundaries ⊆ γ.boundaries,
        (-1 : R) ^ (γ.length - β.length) =
      if α = γ then 1 else 0 := by
  rw [← if_congr boundaries_injective.eq_iff rfl rfl,
    ← Finset.sum_Icc_neg_one_pow_card_sub_card_right,
    ← sum_boundaries_mem_Icc α γ fun s => (-1 : R) ^ (γ.boundaries.card - s.card)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [card_boundaries_eq_succ_length, card_boundaries_eq_succ_length, Nat.add_sub_add_right]

/-! ### Boundaries of concatenations -/

section Append

variable {m : ℕ}

/-- A concatenation has the blocks of both compositions. -/
@[simp]
theorem length_append (α : Composition m) (β : Composition n) :
    (α.append β).length = α.length + β.length := by
  simp only [← blocks_length, append_blocks, List.length_append]

/-- The total size of the first `i` blocks of a concatenation: the first `i` blocks of `α` and
the first `i - ℓ(α)` blocks of `β`. -/
theorem sizeUpTo_append (α : Composition m) (β : Composition n) (i : ℕ) :
    (α.append β).sizeUpTo i = α.sizeUpTo i + β.sizeUpTo (i - α.length) := by
  simp only [sizeUpTo, append_blocks, List.take_append, List.sum_append, blocks_length]

/-- **The boundaries of a concatenation**: the boundaries of `α`, followed by those of `β`
shifted by `m`. -/
theorem boundaries_append (α : Composition m) (β : Composition n) :
    (α.append β).boundaries =
      α.boundaries.map (Fin.castLEEmb (by omega)) ∪ β.boundaries.map (Fin.natAddEmb m) := by
  ext j
  simp only [boundaries, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_union,
    RelEmbedding.coe_toEmbedding, boundary, OrderEmbedding.coe_ofStrictMono,
    Fin.castLEEmb_apply, Fin.natAddEmb_apply, Fin.ext_iff, Fin.val_castLE, Fin.val_natAdd,
    sizeUpTo_append]
  have hlen : (α.append β).length = α.length + β.length := length_append α β
  constructor
  · rintro ⟨k, hk⟩
    rcases le_or_gt (k : ℕ) α.length with h | h
    · refine Or.inl ⟨⟨α.sizeUpTo k, Nat.lt_succ_of_le (α.sizeUpTo_le _)⟩,
        ⟨⟨k, by omega⟩, rfl⟩, ?_⟩
      rw [← hk, Nat.sub_eq_zero_of_le h, sizeUpTo_zero, add_zero]
    · refine Or.inr ⟨⟨β.sizeUpTo (k - α.length), Nat.lt_succ_of_le (β.sizeUpTo_le _)⟩,
        ⟨⟨k - α.length, by omega⟩, rfl⟩, ?_⟩
      rw [← hk, sizeUpTo_ofLength_le _ _ h.le]
  · rintro (⟨_, ⟨k, hk'⟩, hk⟩ | ⟨_, ⟨k, hk'⟩, hk⟩)
    · refine ⟨⟨k, by omega⟩, ?_⟩
      rw [← hk, ← hk', Nat.sub_eq_zero_of_le (Nat.lt_succ_iff.mp k.isLt), sizeUpTo_zero,
        add_zero]
    · refine ⟨⟨α.length + k, by omega⟩, ?_⟩
      rw [← hk, ← hk', sizeUpTo_ofLength_le _ _ (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]

/-- A point of `Fin (m + n + 1)` is a boundary of `α.append β` exactly when it is a boundary of
`α`, or `m` plus a boundary of `β`. -/
theorem mem_boundaries_append_iff (α : Composition m) (β : Composition n) {j : Fin (m + n + 1)} :
    j ∈ (α.append β).boundaries ↔
      (∃ i ∈ α.boundaries, (i : ℕ) = j) ∨ ∃ i ∈ β.boundaries, m + (i : ℕ) = j := by
  simp [boundaries_append, Fin.ext_iff]

/-- The point `m` is a boundary of `α.append β`: it is where the blocks of `β` start. -/
theorem mk_mem_boundaries_append (α : Composition m) (β : Composition n) :
    (⟨m, by omega⟩ : Fin (m + n + 1)) ∈ (α.append β).boundaries :=
  (mem_boundaries_append_iff α β).2 (Or.inl ⟨Fin.last m, α.toCompositionAsSet.getLast_mem, rfl⟩)

/-- **Near-concatenation** `α ⊙ β` of a composition `α` of `m` with a composition `β` of `n`: the
composition of `m + n` whose blocks are those of `α` followed by those of `β`, except that the
last block of `α` and the first block of `β` are merged into one block. Its boundaries are those
of `α.append β` other than `m` (`Composition.boundaries_nearAppend`). The definition makes sense
for all `α` and `β`, but there are two blocks to merge only when both are nonempty, which is what
the results about it assume. -/
def nearAppend (α : Composition m) (β : Composition n) : Composition (m + n) :=
  CompositionAsSet.toComposition
    { boundaries := insert 0 (insert (Fin.last (m + n))
        ((α.append β).boundaries.erase ⟨m, by omega⟩))
      zero_mem := Finset.mem_insert_self _ _
      getLast_mem := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _) }

/-- **The boundaries of a near-concatenation** of two nonempty compositions: those of the
concatenation, except `m`. -/
theorem boundaries_nearAppend (α : Composition m) (β : Composition n) (hm : m ≠ 0)
    (hn : n ≠ 0) :
    (α.nearAppend β).boundaries = (α.append β).boundaries.erase ⟨m, by omega⟩ := by
  have h0 : (0 : Fin (m + n + 1)) ∈ (α.append β).boundaries.erase ⟨m, by omega⟩ :=
    Finset.mem_erase.2 ⟨by simp [Fin.ext_iff, Ne.symm hm], (α.append β).toCompositionAsSet.zero_mem⟩
  have hlast : Fin.last (m + n) ∈ (α.append β).boundaries.erase ⟨m, by omega⟩ :=
    Finset.mem_erase.2 ⟨by simp [Fin.ext_iff, hn], (α.append β).toCompositionAsSet.getLast_mem⟩
  rw [nearAppend, CompositionAsSet.toComposition_boundaries]
  dsimp only
  rw [Finset.insert_eq_of_mem hlast, Finset.insert_eq_of_mem h0]

/-- Near-concatenation of two nonempty compositions merges two blocks into one. -/
theorem length_nearAppend (α : Composition m) (β : Composition n) (hm : m ≠ 0) (hn : n ≠ 0) :
    (α.nearAppend β).length = α.length + β.length - 1 := by
  have h := (α.nearAppend β).card_boundaries_eq_succ_length
  rw [boundaries_nearAppend α β hm hn, Finset.card_erase_of_mem (mk_mem_boundaries_append α β),
    card_boundaries_eq_succ_length, length_append] at h
  omega

/-- Near-concatenation merges two single blocks into one: `(a) ⊙ (b) = (a + b)`. -/
theorem single_nearAppend_single {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (single a ha).nearAppend (single b hb) = single (a + b) (by omega) := by
  rw [eq_single_iff_length, length_nearAppend _ _ ha.ne' hb.ne', single_length, single_length]

/-- A point of `Fin (m + n + 1)` is a boundary of the near-concatenation of two nonempty
compositions exactly when it is a boundary of their concatenation other than `m`. -/
theorem mem_boundaries_nearAppend_iff (α : Composition m) (β : Composition n) (hm : m ≠ 0)
    (hn : n ≠ 0) {j : Fin (m + n + 1)} :
    j ∈ (α.nearAppend β).boundaries ↔ j ∈ (α.append β).boundaries ∧ (j : ℕ) ≠ m := by
  rw [boundaries_nearAppend α β hm hn, Finset.mem_erase, Ne, Fin.ext_iff, and_comm]

/-- The values of the boundaries of `α.append β`: those of `α`, and `m` plus those of `β`. -/
private theorem exists_mem_boundaries_append_iff (α : Composition m) (β : Composition n) (x : ℕ) :
    (∃ j ∈ (α.append β).boundaries, (j : ℕ) = x) ↔
      (∃ i ∈ α.boundaries, (i : ℕ) = x) ∨ ∃ y, (∃ i ∈ β.boundaries, (i : ℕ) = y) ∧ m + y = x := by
  simp only [boundaries_append, Finset.mem_union, Finset.mem_map, Fin.castLEEmb_apply,
    Fin.natAddEmb_apply]
  constructor
  · rintro ⟨j, ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩, rfl⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, ⟨i, hi, rfl⟩, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨y, ⟨i, hi, rfl⟩, rfl⟩)
    · exact ⟨_, Or.inl ⟨i, hi, rfl⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨i, hi, rfl⟩, rfl⟩

/-- The values of the boundaries of a near-concatenation of nonempty compositions: those of the
concatenation, other than `m`. -/
private theorem exists_mem_boundaries_nearAppend_iff (α : Composition m) (β : Composition n)
    (hm : m ≠ 0) (hn : n ≠ 0) (x : ℕ) :
    (∃ j ∈ (α.nearAppend β).boundaries, (j : ℕ) = x) ↔
      (∃ j ∈ (α.append β).boundaries, (j : ℕ) = x) ∧ x ≠ m := by
  simp only [mem_boundaries_nearAppend_iff α β hm hn]
  constructor
  · rintro ⟨j, ⟨hj, hjm⟩, rfl⟩
    exact ⟨⟨j, hj, rfl⟩, hjm⟩
  · rintro ⟨⟨j, hj, rfl⟩, hjm⟩
    exact ⟨j, ⟨hj, hjm⟩, rfl⟩

/-- The boundaries of the composition `(a)` are `0` and `a`. -/
private theorem exists_mem_boundaries_single_iff {a : ℕ} (ha : 0 < a) (x : ℕ) :
    (∃ i ∈ (single a ha).boundaries, (i : ℕ) = x) ↔ x = 0 ∨ x = a := by
  have hne : (0 : Fin (a + 1)) ≠ Fin.last a := fun h => ha.ne' (congrArg Fin.val h).symm
  have h : (single a ha).boundaries = {0, Fin.last a} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.2
      ⟨(single a ha).toCompositionAsSet.zero_mem, Finset.singleton_subset_iff.2
        (single a ha).toCompositionAsSet.getLast_mem⟩) ?_).symm
    refine (single a ha).card_boundaries_eq_succ_length.trans_le ?_
    rw [single_length, Finset.card_pair hne]
  simp only [h, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl | rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | h)
    · exact ⟨0, Or.inl rfl, rfl⟩
    · exact ⟨Fin.last a, Or.inr rfl, h.symm⟩

/-- Two compositions of the same size whose boundaries have the same values have the same
blocks. -/
private theorem blocks_eq_of_exists_mem_boundaries_iff {N N' : ℕ} (d : Composition N)
    (d' : Composition N') (hN : N = N')
    (h : ∀ x : ℕ, (∃ j ∈ d.boundaries, (j : ℕ) = x) ↔ ∃ j ∈ d'.boundaries, (j : ℕ) = x) :
    d.blocks = d'.blocks := by
  subst hN
  have hmem : ∀ (e : Composition N) (j : Fin (N + 1)),
      j ∈ e.boundaries ↔ ∃ j' ∈ e.boundaries, (j' : ℕ) = j :=
    fun e j => ⟨fun hj => ⟨j, hj, rfl⟩, fun ⟨j', hj', e⟩ => Fin.ext e ▸ hj'⟩
  have hb : d.boundaries = d'.boundaries := by
    ext j
    rw [hmem d, hmem d', h]
  exact congrArg blocks (boundaries_injective hb)

/-- **The blocks of a near-concatenation**: `(α · (a)) ⊙ ((b) · β)` has the blocks of `α`, then
the block `a + b`, then the blocks of `β`. Every nonempty composition is of the form `α · (a)`,
and of the form `(b) · β`, so this describes `γ ⊙ δ` for all nonempty `γ` and `δ`: the last block
of `γ` and the first block of `δ` are merged. -/
theorem nearAppend_append_single_blocks (α : Composition m) (β : Composition n) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) :
    ((α.append (single a ha)).nearAppend ((single b hb).append β)).blocks =
      α.blocks ++ (a + b) :: β.blocks := by
  have hc : ((α.append (single (a + b) (by omega))).append β).blocks =
      α.blocks ++ (a + b) :: β.blocks := by
    simp
  rw [← hc]
  refine blocks_eq_of_exists_mem_boundaries_iff _ _ (by omega) fun x => ?_
  have hα : ∀ x, (∃ i ∈ α.boundaries, (i : ℕ) = x) → x ≤ m :=
    fun x ⟨i, _, hi⟩ => hi ▸ Nat.lt_succ_iff.1 i.isLt
  simp only [exists_mem_boundaries_nearAppend_iff _ _ (by omega : m + a ≠ 0)
    (by omega : b + n ≠ 0), exists_mem_boundaries_append_iff, exists_mem_boundaries_single_iff]
  constructor
  · rintro ⟨(h | ⟨y, rfl | rfl, rfl⟩) | ⟨y, (rfl | hy) | ⟨z, hz, rfl⟩, rfl⟩, hx⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨0, Or.inl rfl, rfl⟩)
    · exact absurd rfl hx
    · exact absurd (add_zero _) hx
    · exact Or.inl (Or.inr ⟨a + b, Or.inr rfl, by omega⟩)
    · exact Or.inr ⟨z, hz, by omega⟩
  · rintro ((h | ⟨y, rfl | rfl, rfl⟩) | ⟨y, hy, rfl⟩)
    · exact ⟨Or.inl (Or.inl h), fun e => by have := hα _ h; omega⟩
    · exact ⟨Or.inl (Or.inr ⟨0, Or.inl rfl, rfl⟩), by omega⟩
    · exact ⟨Or.inr ⟨b, Or.inl (Or.inr rfl), by omega⟩, by omega⟩
    · exact ⟨Or.inr ⟨b + y, Or.inr ⟨y, hy, rfl⟩, by omega⟩, by omega⟩

/-! ### Coarsenings of concatenations

A composition `ε` is coarser than `α` when the boundaries of `ε` are among those of `α`. The
coarsenings of `α.append β` are the concatenations and the near-concatenations of a coarsening
of `α` with a coarsening of `β`, according to whether `m` is a boundary; the coarsenings of
`α.nearAppend β` are the near-concatenations. A coarsening `ε` of a composition of `m + n` is cut
back into its two pieces by `Composition.restrictLeft` and `Composition.restrictRight`. -/

/-- The composition of `m` whose boundaries are `m` and the boundaries of `ε` that are at most
`m`. -/
private def restrictLeft (ε : Composition (m + n)) : Composition m :=
  CompositionAsSet.toComposition
    { boundaries := insert (Fin.last m)
        (Finset.univ.filter fun i : Fin (m + 1) => (⟨i, by omega⟩ : Fin (m + n + 1)) ∈ ε.boundaries)
      zero_mem := Finset.mem_insert_of_mem
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, ε.toCompositionAsSet.zero_mem⟩)
      getLast_mem := Finset.mem_insert_self _ _ }

/-- The composition of `n` whose boundaries are `0` and the boundaries of `ε` that are at least
`m`, shifted down by `m`. -/
private def restrictRight (ε : Composition (m + n)) : Composition n :=
  CompositionAsSet.toComposition
    { boundaries := insert 0
        (Finset.univ.filter fun i : Fin (n + 1) =>
          (⟨m + i, by omega⟩ : Fin (m + n + 1)) ∈ ε.boundaries)
      zero_mem := Finset.mem_insert_self _ _
      getLast_mem := Finset.mem_insert_of_mem
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, ε.toCompositionAsSet.getLast_mem⟩) }

private theorem mem_restrictLeft_iff {ε : Composition (m + n)} {i : Fin (m + 1)} :
    i ∈ (restrictLeft ε).boundaries ↔
      (i : ℕ) = m ∨ (⟨i, by omega⟩ : Fin (m + n + 1)) ∈ ε.boundaries := by
  simp [restrictLeft, Fin.ext_iff]

private theorem mem_restrictRight_iff {ε : Composition (m + n)} {i : Fin (n + 1)} :
    i ∈ (restrictRight ε).boundaries ↔
      (i : ℕ) = 0 ∨ (⟨m + i, by omega⟩ : Fin (m + n + 1)) ∈ ε.boundaries := by
  simp only [restrictRight, CompositionAsSet.toComposition_boundaries, Finset.mem_insert,
    Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_zero]

private theorem restrictLeft_append (γ : Composition m) (δ : Composition n) :
    restrictLeft (γ.append δ) = γ := by
  refine boundaries_injective <| Finset.ext fun i => ?_
  rw [mem_restrictLeft_iff, mem_boundaries_append_iff]
  have hlast : i = Fin.last m ↔ (i : ℕ) = m := Fin.ext_iff
  constructor
  · rintro (h | ⟨a, ha, hai⟩ | ⟨a, -, hai⟩)
    · exact hlast.2 h ▸ γ.toCompositionAsSet.getLast_mem
    · exact Fin.ext hai ▸ ha
    · exact hlast.2 (by have := i.isLt; simp only at hai; omega) ▸ γ.toCompositionAsSet.getLast_mem
  · exact fun hi => Or.inr (Or.inl ⟨i, hi, rfl⟩)

private theorem restrictRight_append (γ : Composition m) (δ : Composition n) :
    restrictRight (γ.append δ) = δ := by
  refine boundaries_injective <| Finset.ext fun i => ?_
  rw [mem_restrictRight_iff, mem_boundaries_append_iff]
  have hzero : i = 0 ↔ (i : ℕ) = 0 := Fin.ext_iff
  constructor
  · rintro (h | ⟨a, -, hai⟩ | ⟨a, ha, hai⟩)
    · exact hzero.2 h ▸ δ.toCompositionAsSet.zero_mem
    · exact hzero.2 (by have := a.isLt; simp only at hai; omega) ▸ δ.toCompositionAsSet.zero_mem
    · have hai' : a = i := Fin.ext (by simp only at hai; omega)
      exact hai' ▸ ha
  · exact fun hi => Or.inr (Or.inr ⟨i, hi, rfl⟩)

/-- The boundaries of the two pieces of `ε`, put back together, are those of `ε` and `m`. -/
private theorem mem_boundaries_restrictLeft_append_restrictRight_iff (ε : Composition (m + n))
    {j : Fin (m + n + 1)} :
    j ∈ ((restrictLeft ε).append (restrictRight ε)).boundaries ↔
      j ∈ ε.boundaries ∨ (j : ℕ) = m := by
  rw [mem_boundaries_append_iff]
  simp only [mem_restrictLeft_iff, mem_restrictRight_iff]
  constructor
  · rintro (⟨a, ha | ha, haj⟩ | ⟨a, ha | ha, haj⟩)
    · exact Or.inr (by omega)
    · have hj : j = ⟨a, by omega⟩ := Fin.ext haj.symm
      exact Or.inl (hj ▸ ha)
    · exact Or.inr (by omega)
    · have hj : j = ⟨m + a, by omega⟩ := Fin.ext haj.symm
      exact Or.inl (hj ▸ ha)
  · rintro (hj | hj)
    · rcases le_or_gt (j : ℕ) m with h | h
      · exact Or.inl ⟨⟨j, by omega⟩, Or.inr (by convert hj), rfl⟩
      · exact Or.inr ⟨⟨j - m, by omega⟩, Or.inr (by convert hj; simp only; omega), by
          simp only; omega⟩
    · exact Or.inl ⟨Fin.last m, Or.inl rfl, hj.symm⟩

private theorem restrictLeft_append_restrictRight (ε : Composition (m + n))
    (h : (⟨m, by omega⟩ : Fin (m + n + 1)) ∈ ε.boundaries) :
    (restrictLeft ε).append (restrictRight ε) = ε := by
  refine boundaries_injective <| Finset.ext fun j => ?_
  rw [mem_boundaries_restrictLeft_append_restrictRight_iff, or_iff_left_iff_imp]
  exact fun hj => (Fin.ext hj : j = ⟨m, by omega⟩) ▸ h

private theorem restrictLeft_nearAppend_restrictRight (ε : Composition (m + n)) (hm : m ≠ 0)
    (hn : n ≠ 0) (h : (⟨m, by omega⟩ : Fin (m + n + 1)) ∉ ε.boundaries) :
    (restrictLeft ε).nearAppend (restrictRight ε) = ε := by
  refine boundaries_injective <| Finset.ext fun j => ?_
  rw [mem_boundaries_nearAppend_iff _ _ hm hn,
    mem_boundaries_restrictLeft_append_restrictRight_iff]
  refine ⟨fun ⟨hj, hjm⟩ => hj.resolve_right hjm, fun hj => ⟨Or.inl hj, fun hjm => h ?_⟩⟩
  exact (Fin.ext hjm : j = ⟨m, by omega⟩) ▸ hj

private theorem restrictLeft_nearAppend (γ : Composition m) (δ : Composition n) (hm : m ≠ 0)
    (hn : n ≠ 0) : restrictLeft (γ.nearAppend δ) = γ := by
  refine (boundaries_injective <| Finset.ext fun i => ?_).trans (restrictLeft_append γ δ)
  rw [mem_restrictLeft_iff, mem_restrictLeft_iff, mem_boundaries_nearAppend_iff _ _ hm hn]
  simp only
  tauto

private theorem restrictRight_nearAppend (γ : Composition m) (δ : Composition n) (hm : m ≠ 0)
    (hn : n ≠ 0) : restrictRight (γ.nearAppend δ) = δ := by
  refine (boundaries_injective <| Finset.ext fun i => ?_).trans (restrictRight_append γ δ)
  rw [mem_restrictRight_iff, mem_restrictRight_iff, mem_boundaries_nearAppend_iff _ _ hm hn]
  simp only
  constructor
  · tauto
  · rintro (h | h)
    · exact Or.inl h
    · by_cases hi : (i : ℕ) = 0
      · exact Or.inl hi
      · exact Or.inr ⟨h, by omega⟩

private theorem boundaries_restrictLeft_subset {α : Composition m} {β : Composition n}
    {ε : Composition (m + n)} (h : ε.boundaries ⊆ (α.append β).boundaries) :
    (restrictLeft ε).boundaries ⊆ α.boundaries := by
  intro i hi
  rcases mem_restrictLeft_iff.1 hi with hi | hi
  · exact (Fin.ext hi : i = Fin.last m) ▸ α.toCompositionAsSet.getLast_mem
  · rcases (mem_boundaries_append_iff α β).1 (h hi) with ⟨a, ha, hai⟩ | ⟨a, -, hai⟩
    · exact Fin.ext hai ▸ ha
    · exact (Fin.ext (by have := i.isLt; simp only [Fin.val_last] at hai ⊢; omega) :
        i = Fin.last m) ▸ α.toCompositionAsSet.getLast_mem

private theorem boundaries_restrictRight_subset {α : Composition m} {β : Composition n}
    {ε : Composition (m + n)} (h : ε.boundaries ⊆ (α.append β).boundaries) :
    (restrictRight ε).boundaries ⊆ β.boundaries := by
  intro i hi
  rcases mem_restrictRight_iff.1 hi with hi | hi
  · exact (Fin.ext hi : i = 0) ▸ β.toCompositionAsSet.zero_mem
  · rcases (mem_boundaries_append_iff α β).1 (h hi) with ⟨a, -, hai⟩ | ⟨a, ha, hai⟩
    · exact (Fin.ext (by have := a.isLt; simp only [Fin.val_zero] at hai ⊢; omega) : i = 0) ▸
        β.toCompositionAsSet.zero_mem
    · have hai' : a = i := Fin.ext (by simp only at hai; omega)
      exact hai' ▸ ha

/-- Concatenation is monotone for coarsening: if `γ` is coarser than `α` and `δ` than `β`, then
`γ.append δ` is coarser than `α.append β`. -/
theorem boundaries_append_subset_boundaries_append {α γ : Composition m} {β δ : Composition n}
    (hγ : γ.boundaries ⊆ α.boundaries) (hδ : δ.boundaries ⊆ β.boundaries) :
    (γ.append δ).boundaries ⊆ (α.append β).boundaries := by
  rw [boundaries_append, boundaries_append]
  exact Finset.union_subset_union (Finset.map_subset_map.2 hγ) (Finset.map_subset_map.2 hδ)

/-- Near-concatenation of nonempty compositions is monotone for coarsening. -/
theorem boundaries_nearAppend_subset_boundaries_nearAppend {α γ : Composition m}
    {β δ : Composition n} (hm : m ≠ 0) (hn : n ≠ 0) (hγ : γ.boundaries ⊆ α.boundaries)
    (hδ : δ.boundaries ⊆ β.boundaries) :
    (γ.nearAppend δ).boundaries ⊆ (α.nearAppend β).boundaries := by
  rw [boundaries_nearAppend _ _ hm hn, boundaries_nearAppend _ _ hm hn]
  exact Finset.erase_subset_erase _ (boundaries_append_subset_boundaries_append hγ hδ)

/-- **The coarsenings of a near-concatenation** of two nonempty compositions are the
near-concatenations of a coarsening of each: a sum over the compositions `ε` coarser than
`α.nearAppend β` is a double sum over the `γ` coarser than `α` and the `δ` coarser than `β`. -/
theorem sum_boundaries_subset_nearAppend {M : Type*} [AddCommMonoid M] (α : Composition m)
    (β : Composition n) (hm : m ≠ 0) (hn : n ≠ 0) (f : Composition (m + n) → M) :
    ∑ ε : Composition (m + n) with ε.boundaries ⊆ (α.nearAppend β).boundaries, f ε =
      ∑ γ : Composition m with γ.boundaries ⊆ α.boundaries,
        ∑ δ : Composition n with δ.boundaries ⊆ β.boundaries,
          f (γ.nearAppend δ) := by
  rw [← Finset.sum_product']
  have hsub : ∀ ε : Composition (m + n), ε.boundaries ⊆ (α.nearAppend β).boundaries →
      ε.boundaries ⊆ (α.append β).boundaries := fun ε hε =>
    hε.trans ((boundaries_nearAppend α β hm hn).symm ▸ Finset.erase_subset _ _)
  have hnot : ∀ ε : Composition (m + n), ε.boundaries ⊆ (α.nearAppend β).boundaries →
      (⟨m, by omega⟩ : Fin (m + n + 1)) ∉ ε.boundaries := fun ε hε hm' => by
    have := hε hm'
    rw [boundaries_nearAppend α β hm hn] at this
    exact Finset.notMem_erase _ _ this
  refine Finset.sum_nbij' (fun ε => (restrictLeft ε, restrictRight ε))
    (fun p => p.1.nearAppend p.2) (fun ε hε => ?_) (fun p hp => ?_) (fun ε hε => ?_)
    (fun p _ => ?_) (fun ε hε => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hε ⊢
    exact ⟨boundaries_restrictLeft_subset (hsub ε hε),
      boundaries_restrictRight_subset (hsub ε hε)⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hp ⊢
    exact boundaries_nearAppend_subset_boundaries_nearAppend hm hn hp.1 hp.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hε
    exact restrictLeft_nearAppend_restrictRight ε hm hn (hnot ε hε)
  · rw [restrictLeft_nearAppend _ _ hm hn, restrictRight_nearAppend _ _ hm hn]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hε
    rw [restrictLeft_nearAppend_restrictRight ε hm hn (hnot ε hε)]

/-- **The coarsenings of a concatenation** of two nonempty compositions: a composition coarser
than `α.append β` is either `γ.append δ` or `γ.nearAppend δ`, for `γ` coarser than `α` and `δ`
coarser than `β`, according to whether it has the boundary `m`. -/
theorem sum_boundaries_subset_append {M : Type*} [AddCommMonoid M] (α : Composition m)
    (β : Composition n) (hm : m ≠ 0) (hn : n ≠ 0) (f : Composition (m + n) → M) :
    ∑ ε : Composition (m + n) with ε.boundaries ⊆ (α.append β).boundaries, f ε =
      ∑ γ : Composition m with γ.boundaries ⊆ α.boundaries,
        ∑ δ : Composition n with δ.boundaries ⊆ β.boundaries,
          (f (γ.append δ) + f (γ.nearAppend δ)) := by
  simp_rw [Finset.sum_add_distrib, ← sum_boundaries_subset_nearAppend α β hm hn f]
  rw [← Finset.sum_filter_add_sum_filter_not _
    (fun ε => (⟨m, by omega⟩ : Fin (m + n + 1)) ∈ ε.boundaries), Finset.filter_filter,
    Finset.filter_filter]
  congr 1
  · rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun ε => (restrictLeft ε, restrictRight ε))
      (fun p => p.1.append p.2) (fun ε hε => ?_) (fun p hp => ?_) (fun ε hε => ?_)
      (fun p _ => ?_) (fun ε hε => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hε ⊢
      exact ⟨boundaries_restrictLeft_subset hε.1, boundaries_restrictRight_subset hε.1⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hp ⊢
      exact ⟨boundaries_append_subset_boundaries_append hp.1 hp.2, mk_mem_boundaries_append _ _⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hε
      exact restrictLeft_append_restrictRight ε hε.2
    · rw [restrictLeft_append, restrictRight_append]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hε
      rw [restrictLeft_append_restrictRight ε hε.2]
  · refine Finset.sum_congr (Finset.filter_congr fun ε _ => ?_) fun _ _ => rfl
    rw [boundaries_nearAppend α β hm hn, Finset.subset_erase]

end Append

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
