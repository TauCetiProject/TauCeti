/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finsupp.Weight
public import TauCeti.Combinatorics.Enumerative.Descent
import TauCeti.Combinatorics.Enumerative.PPartition
import TauCeti.Data.Fin.Tuple.Standardize
import TauCeti.Data.Finset.Basic
import TauCeti.Data.Finset.Sort
import TauCeti.Data.Finsupp.Single
import TauCeti.Order.Monotone.Basic
import TauCeti.Order.Prod

/-!
# Order of the blocks of a composition, descent compositions, exponent vectors and quasi-shuffles

The block index of a position in a composition is monotone, and a position lies in one of
the first `k` blocks exactly when it precedes their total size; it lies in the block `i` exactly
when it lies between the total sizes of the first `i` and the first `i + 1` blocks. This lets the
consecutive blocks of an arbitrary composition be used as the level sets of a monotone function,
and hence as the blocks of a standard parabolic subgroup of a symmetric group. Since every block is
nonempty, the total size of the first `i + j` blocks is at least that of the first `i` plus `j`.
The level set of the block index at `i` has as many elements as the size of the `i`-th block
(`Composition.card_filter_index_eq`).

The boundaries of a composition, the partial sums of its blocks, determine it
(`Composition.boundaries_injective`), already through their interior points
(`Composition.eq_of_forall_castSucc_mem_boundaries_iff`), and two adjacent positions lie in
different blocks exactly when the second one is a boundary
(`Composition.index_lt_index_iff_castSucc_mem_boundaries`).
Since `0` and `n` are always boundaries, an inclusion between the boundaries of two compositions
only needs to be checked at the interior points (`Composition.boundaries_subset_boundaries_iff`).
A set `D` of zero-indexed descent positions gives the composition `Composition.ofDescentSet n D`,
whose interior boundaries are the `i + 1` with `i ∈ D`
(`Composition.castSucc_mem_boundaries_ofDescentSet`). A word is weakly increasing on every block of
`α` exactly when the composition of its descent set has all its boundaries among those of `α`
(`Composition.ofDescentSet_boundaries_subset_iff_forall_index_eq_imp_le`), with the strict version
`Composition.ofDescentSet_boundaries_subset_iff_forall_index_eq_imp_lt` for injective words, such as
permutations.
The composition `(1, …, 1)` has every point as a boundary, and the composition `(n)` only `0` and
`n`. A composition `β` of `n` is coarser than `α`, and `α` refines `β`, when the boundaries of `β`
are among those of `α`. Through their boundaries, the compositions between two compositions `α` and
`γ` in this refinement order are the sets between `α.boundaries` and `γ.boundaries`
(`Composition.sum_boundaries_mem_Icc`), so the alternating sums `∑ (-1)^(ℓ(β) - ℓ(α))` and
`∑ (-1)^(ℓ(γ) - ℓ(β))` over them are `1` if `α = γ` and `0` otherwise
(`Composition.sum_neg_one_pow_length_sub_length` and
`Composition.sum_neg_one_pow_length_sub_length_right`).

A word `f : Fin n → τ` over a linear order is cut before each strict ascent by the composition
`TauCeti.ascentComposition f`. For a weakly increasing word its blocks are the maximal constant
runs: the word is constant on each block (`TauCeti.apply_blockStart_index`), its values at the
first positions `Composition.blockStart` of the blocks strictly increase
(`TauCeti.strictMono_apply_blockStart`), and `φ ∘ β.index` has ascent composition `β` for every
strictly increasing `φ` (`TauCeti.ascentComposition_comp_index`).

Compositions of all sizes together are the lists of natural numbers, through
`Composition.sigmaEquivList`, which lowers every block by one. This identifies the words of a free
monoid on `ℕ` with compositions.

A composition also splits after any number `i` of its blocks, into the composition
`Composition.take c i` of the first `i` blocks and the composition `Composition.drop c i` of
the remaining ones, whose concatenation is `c` again (`Composition.take_append_drop`). These are the
two halves in the deconcatenation coproduct of the quasisymmetric functions.

## Concatenation and near-concatenation

The boundaries of a concatenation `α.append β` of compositions of `m` and of `n` are those of `α`
and those of `β` shifted by `m` (`Composition.boundaries_append`). The near-concatenation
`α.nearAppend β` merges the last block of `α` with the first block of `β`
(`Composition.nearAppend_append_single_blocks`); for nonempty `α` and `β` its boundaries are those
of `α.append β` other than `m` (`Composition.boundaries_nearAppend`). Hence the compositions
coarser than `α.append β` are the `γ.append δ` and the `γ.nearAppend δ`, for `γ` coarser than `α`
and `δ` coarser than `β` (`Composition.sum_boundaries_subset_append`), and those coarser than
`α.nearAppend β` are the `γ.nearAppend δ` (`Composition.sum_boundaries_subset_nearAppend`). These
are the combinatorics of the product of ribbon functions. Both decompositions cut a composition of
`m + n` at `m` into `Composition.restrictLeft` and `Composition.restrictRight`, which recover `γ`
and `δ` from `γ.append δ` and from `γ.nearAppend δ`. In the other direction, the refinements of `α`
that have the boundary `m` are the `γ.append δ` for `γ` refining the left piece of `α` and `δ`
refining its right piece (`Composition.sum_subset_boundaries_and_mem`).

## Reversal and block sizes

Reversing a composition reverses its blocks: the `i`-th block of `Composition.reverse c` is the
`i`-th block of `c` counted from the end (`Composition.reverse_blocksFun`). Its boundaries are the
boundaries of `c` read backwards (`Composition.mem_boundaries_reverse`), so reversal preserves and
reflects refinement (`Composition.boundaries_reverse_subset_boundaries_reverse_iff`).

A block and the number of blocks of a composition of `n` together exceed `n` by at most one
(`Composition.add_length_le_of_mem_blocks`).

## Descent compositions of words

The descent composition `ofDescentSet n (descentSet w)` of a word `w : Fin n → τ` in a linear
order is `c` exactly when `w` strictly descends from a position to the next exactly when they lie
in different blocks of `c` (`Composition.ofDescentSet_descentSet_eq_iff`). A composition `β`
refines it exactly when `w` weakly increases between adjacent positions in the same block of `β`
(`Composition.boundaries_ofDescentSet_descentSet_subset_iff`), and `w` then weakly increases
within each block of `β` (`Composition.apply_le_apply_of_index_eq`). Every composition of `n` is the
descent composition of a permutation of `Fin n`
(`Composition.exists_perm_ofDescentSet_descentSet_eq`).

## The composition of an exponent vector

For a linearly ordered alphabet `σ`, an exponent vector `t : σ →₀ ℕ` of degree `n` has a
composition of `n`: its blocks are the nonzero values of `t`, read in the increasing order of the
letters (`Composition.ofFinsupp`). Enumerating the support of `t` increasingly by `φ`, the vector
`t` is the exponent vector `∑ᵢ single (φ i) (aᵢ)` of the monomial `∏ᵢ x_(φ i)^(aᵢ)` of its
composition `(a_0, …, a_(k-1))` (`Composition.sum_single_ofFinsupp_blocksFun`). Conversely, the
composition of `∑ᵢ single (φ i) (cᵢ)` is `c` for every strictly increasing `φ`
(`Composition.ofFinsupp_sum_single`), so a monomial of this shape determines its composition.
These are the monomials whose coefficients make up a quasisymmetric polynomial.
In particular, `c` is recovered from such an exponent vector `t` as the values of `t` on its
support, read in increasing order (`Composition.blocks_eq_map_sort_support`). Renaming the letters
along a strictly increasing map does not change the composition of an exponent vector
(`Composition.ofFinsupp_mapDomain`, `Composition.sigma_mk_ofFinsupp_mapDomain`).
An ordered product of values `g a` over the parts `a` of the composition of `t` may be taken over
all the letters when `g 0 = 1` (`Composition.prod_map_blocks_ofFinsupp`).

## Quasi-shuffles

A *quasi-shuffle* of two compositions `α` and `β` with weight `γ` is a pair of strictly increasing
maps `f : Fin α.length → Fin γ.length` and `g : Fin β.length → Fin γ.length` such that every part of
`γ` is the sum of the parts of `α` and of `β` sent to it (`Composition.quasiShuffles`). Each part of
`γ` then receives a part of `α`, a part of `β`, or one of each, so the images of `f` and `g` cover
`Fin γ.length` (`Composition.range_union_range_eq_univ_of_mem_quasiShuffles`). Reading `γ` from
left to right, a quasi-shuffle is a shuffle of the parts of `α` with those of `β` in which some
parts of `α` are merged with the part of `β` that follows them. Every pair of strictly increasing
maps from `Fin α.length` and `Fin β.length` to a linear order factors uniquely through a
quasi-shuffle and a strictly increasing map (`Composition.existsUnique_mem_quasiShuffles_comp_eq`).
The number of quasi-shuffles of `α` and `β` with weight `γ` is the multiplicity of the summand
`M_γ` in the product rule for the monomial quasisymmetric polynomials `M_α M_β`.

## References

* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, §5.1.
* M. E. Hoffman, *Quasi-shuffle products*, J. Algebraic Combin. 11 (2000), 49–68.
-/

public section

namespace Composition

variable {n : ℕ}

/-- A block `k` of a composition of `n` and the number of blocks satisfy `k + c.length ≤ n + 1`,
since each of the other blocks is at least `1`. In particular a composition with at least two
blocks has all its blocks smaller than `n`. -/
theorem add_length_le_of_mem_blocks (c : Composition n) {k : ℕ} (hk : k ∈ c.blocks) :
    k + c.length ≤ n + 1 := by
  have hsum := List.sum_erase hk
  have hlen : (c.blocks.erase k).length ≤ (c.blocks.erase k).sum :=
    List.length_le_sum_of_one_le _ fun i hi ↦ c.one_le_blocks (List.mem_of_mem_erase hi)
  rw [List.length_erase_of_mem hk, c.blocks_length] at hlen
  rw [c.blocks_sum] at hsum
  lia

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
    rw [← add_assoc i j 1]
    omega

/-- Every block is nonempty, so the total size of the first `b` blocks exceeds that of the first
`a ≤ b` blocks by at least `b - a`. -/
theorem sizeUpTo_add_sub_le (c : Composition n) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ c.length) :
    c.sizeUpTo a + (b - a) ≤ c.sizeUpTo b := by
  have h := c.sizeUpTo_add_le (i := a) (j := b - a) (by omega)
  rwa [Nat.add_sub_cancel' hab] at h

/-- Every block is nonempty, so the first `b` blocks have total size at least `b`. -/
theorem le_sizeUpTo (c : Composition n) {b : ℕ} (hb : b ≤ c.length) : b ≤ c.sizeUpTo b := by
  simpa using c.sizeUpTo_add_le (i := 0) (j := b) (by omega)

/-- The block index of a position is at most the position, since every earlier block is nonempty. -/
theorem val_index_le (c : Composition n) (x : Fin n) : (c.index x : ℕ) ≤ x :=
  (c.le_sizeUpTo (c.index x).isLt.le).trans (c.sizeUpTo_index_le x)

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

/-- Two compositions with the same interior boundaries are equal. -/
theorem eq_of_forall_castSucc_mem_boundaries_iff {c d : Composition n}
    (h : ∀ i k : Fin n, (k : ℕ) = i + 1 →
      (k.castSucc ∈ c.boundaries ↔ k.castSucc ∈ d.boundaries)) : c = d :=
  boundaries_injective <| subset_antisymm
    (boundaries_subset_boundaries_iff.mpr fun i k hik => (h i k hik).mp)
    (boundaries_subset_boundaries_iff.mpr fun i k hik => (h i k hik).mpr)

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

/-- The composition of `n` with zero-indexed descent set `D`: its boundaries are `0`, `n` and the
points `i + 1 < n` with `i ∈ D`, so that it cuts `n` after the position `i` exactly when `i ∈ D`.
Elements of `D` from `n - 1` on are ignored. It is obtained from Mathlib's
`compositionAsSetEquiv`, applied to the elements of `D` below `n - 1`. -/
def ofDescentSet (n : ℕ) (D : Finset ℕ) : Composition n :=
  ((compositionAsSetEquiv n).symm
    (Finset.univ.filter fun i : Fin (n - 1) => (i : ℕ) ∈ D)).toComposition

/-- An interior point `k = i + 1` is a boundary of `ofDescentSet n D` exactly when `i ∈ D`. -/
theorem castSucc_mem_boundaries_ofDescentSet {D : Finset ℕ} {i k : Fin n}
    (hik : (k : ℕ) = i + 1) : k.castSucc ∈ (ofDescentSet n D).boundaries ↔ (i : ℕ) ∈ D := by
  simp only [ofDescentSet, compositionAsSetEquiv, Equiv.coe_fn_symm_mk,
    CompositionAsSet.toComposition_boundaries, Set.toFinset_ofPred, Finset.mem_filter,
    Finset.mem_univ, true_and, exists_prop, Fin.ext_iff, Fin.val_castSucc, Fin.val_zero,
    Fin.val_last]
  have := k.isLt
  refine ⟨?_, fun h => Or.inr (Or.inr ⟨⟨i, by omega⟩, h, hik⟩)⟩
  -- `k` is neither endpoint, so it is `j + 1` for some `j ∈ D`, and then `j = i`.
  rintro (h | h | ⟨j, hj, h⟩)
  · omega
  · omega
  · rwa [show (i : ℕ) = j by omega]

/-- **The descents of a word are at the ends of the blocks of a composition exactly when the word is
weakly increasing on the blocks**: the boundaries of the composition of the descent set of `u` are
boundaries of `α`, that is, `i + 1` is a partial sum of `α` for every descent `i` of `u`, if and
only if `u a ≤ u b` for all positions `a ≤ b` in a common block of `α`. -/
theorem ofDescentSet_boundaries_subset_iff_forall_index_eq_imp_le (α : Composition n) {L : Type*}
    [LinearOrder L] {u : Fin n → L} :
    (ofDescentSet n (TauCeti.descentSet u)).boundaries ⊆ α.boundaries ↔
      ∀ ⦃a b⦄, a ≤ b → α.index a = α.index b → u a ≤ u b := by
  -- Both sides say that the block index is a P-partition of the chain `Fin n` labelled by `u`.
  have hdescent : (ofDescentSet n (TauCeti.descentSet u)).boundaries ⊆ α.boundaries ↔
      TauCeti.IsPPartition u α.index := by
    simp only [boundaries_subset_boundaries_iff, TauCeti.isPPartition_fin_iff_monotone_descentSet,
      α.index_mono, true_and]
    -- Compare the conditions at each pair of positions `i` and `k`, where `k = i + 1`.
    refine forall₂_congr fun i k ↦ ?_
    grind [castSucc_mem_boundaries_ofDescentSet, index_lt_index_iff_castSucc_mem_boundaries]
  have hweak : TauCeti.IsPPartition u α.index ↔
      ∀ ⦃a b⦄, a ≤ b → α.index a = α.index b → u a ≤ u b := by
    simp only [TauCeti.isPPartition_iff_monotone_toLex, TauCeti.monotone_toLex_mk_iff,
      α.index_mono, true_and]
  exact hdescent.trans hweak

/-- **The descents of an injective word are at the ends of the blocks of a composition exactly when
the word is strictly increasing on the blocks**: the version of
`Composition.ofDescentSet_boundaries_subset_iff_forall_index_eq_imp_le` with strict inequalities. It
applies to the word of values of a permutation. -/
theorem ofDescentSet_boundaries_subset_iff_forall_index_eq_imp_lt (α : Composition n) {L : Type*}
    [LinearOrder L] {u : Fin n → L} (hu : Function.Injective u) :
    (ofDescentSet n (TauCeti.descentSet u)).boundaries ⊆ α.boundaries ↔
      ∀ ⦃a b⦄, a < b → α.index a = α.index b → u a < u b := by
  rw [α.ofDescentSet_boundaries_subset_iff_forall_index_eq_imp_le,
    hu.forall_le_imp_le_iff_forall_lt_imp_lt]

/-- The compositions `β` whose boundaries lie between those of `γ` and those of `α` correspond,
through their boundaries, to the sets of points between `γ.boundaries` and `α.boundaries`: every
set of points of `Fin (n + 1)` containing `0` and `n` is the set of boundaries of exactly one
composition. -/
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
      ⟨s, h₁ γ.zero_mem_boundaries, h₁ γ.last_mem_boundaries⟩, ?_, ?_⟩ <;>
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        CompositionAsSet.toComposition_boundaries]
    exact ⟨h₁, h₂⟩

/-- **The Möbius function of the refinement order on compositions**: the signed sum
`∑ (-1)^(ℓ(β) - ℓ(α))` over the compositions `β` whose boundaries lie between those of `α` and
those of `γ` is `1` if `α = γ` and `0` otherwise. Through the boundaries, these `β` are the sets
between `α.boundaries` and `γ.boundaries`, and `ℓ(β) - ℓ(α)` is the difference of their sizes. -/
theorem sum_neg_one_pow_length_sub_length {R : Type*} [Ring R] (α γ : Composition n) :
    ∑ β : Composition n with α.boundaries ⊆ β.boundaries ∧ β.boundaries ⊆ γ.boundaries,
        (-1 : R) ^ (β.length - α.length) =
      if α = γ then 1 else 0 := by
  rw [← if_congr boundaries_injective.eq_iff rfl rfl,
    ← Finset.sum_Icc_neg_one_pow_card_sub_card_left,
    ← sum_boundaries_mem_Icc α γ fun s => (-1 : R) ^ (s.card - α.boundaries.card)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [card_boundaries_eq_succ_length, card_boundaries_eq_succ_length, Nat.add_sub_add_right]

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

/-- **The Möbius function of the refinement order on compositions, measured from the top**: the
signed sum `∑ (-1)^(ℓ(γ) - ℓ(β))` over the compositions `β` whose boundaries lie between those of
`α` and those of `γ` is `1` if `α = γ` and `0` otherwise. Its terms differ from those of
`Composition.sum_neg_one_pow_length_sub_length` by the common sign `(-1)^(ℓ(γ) - ℓ(α))`, as for
`Finset.sum_Icc_neg_one_pow_card_sub_card_right`. -/
theorem sum_neg_one_pow_length_sub_length_right {R : Type*} [Ring R] (α γ : Composition n) :
    ∑ β : Composition n with α.boundaries ⊆ β.boundaries ∧ β.boundaries ⊆ γ.boundaries,
        (-1 : R) ^ (γ.length - β.length) =
      if α = γ then 1 else 0 := by
  rw [← if_congr boundaries_injective.eq_iff rfl rfl,
    ← Finset.sum_Icc_neg_one_pow_card_sub_card_right,
    ← sum_boundaries_mem_Icc α γ fun s => (-1 : R) ^ (γ.boundaries.card - s.card)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [card_boundaries_eq_succ_length, card_boundaries_eq_succ_length, Nat.add_sub_add_right]

/-- The block-coordinate equivalence embeds the indicated position of the indicated block. -/
@[simp]
theorem blocksFinEquiv_apply (c : Composition n)
    (x : Σ i : Fin c.length, Fin (c.blocksFun i)) :
    c.blocksFinEquiv x = c.embedding x.1 x.2 := (rfl)

/-- The `i`-th block of a composition contains `c.blocksFun i` positions. -/
@[simp]
theorem card_filter_index_eq (c : Composition n) (i : Fin c.length) :
    (Finset.univ.filter (c.index · = i)).card = c.blocksFun i := by
  have h : Finset.univ.filter (c.index · = i) = Finset.univ.map (c.embedding i).toEmbedding := by
    ext x
    simpa [eq_comm] using (c.mem_range_embedding_iff' (j := x) (i := i)).symm
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The first position of the block `k` of a composition. -/
def blockStart (c : Composition n) (k : Fin c.length) : Fin n :=
  c.embedding k ⟨0, c.one_le_blocksFun k⟩

/-- The block `k` of a composition starts after the first `k` blocks. -/
@[simp]
theorem val_blockStart (c : Composition n) (k : Fin c.length) :
    (c.blockStart k : ℕ) = c.sizeUpTo k := by
  simp only [blockStart, coe_embedding, add_zero]

/-- The first position of the block `k` lies in the block `k`. -/
@[simp]
theorem index_blockStart (c : Composition n) (k : Fin c.length) : c.index (c.blockStart k) = k :=
  c.index_embedding k _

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

/-- Cutting a composition after its first `i` blocks and concatenating the two pieces gives it
back. The cast is along `c.sizeUpTo i + (n - c.sizeUpTo i) = n`. -/
theorem take_append_drop (c : Composition n) (i : ℕ) :
    (c.take i).append (c.drop i) = c.cast (Nat.add_sub_of_le (c.sizeUpTo_le i)).symm :=
  Composition.ext (by simp)

/-! ### Boundaries of concatenations -/

section Append

variable {m : ℕ}

/-- A concatenation has the blocks of both compositions. -/
@[simp]
theorem length_append (α : Composition m) (β : Composition n) :
    (α.append β).length = α.length + β.length := by
  simp only [← blocks_length, append_blocks, List.length_append]

/-- The total size of the first `i` blocks of a composition whose blocks are `l ++ l'`: the sum of
the first `i` entries of `l` and of the first `i - ℓ(l)` entries of `l'`. -/
theorem sizeUpTo_of_blocks_eq_append {c : Composition n} {l l' : List ℕ}
    (h : c.blocks = l ++ l') (i : ℕ) :
    c.sizeUpTo i = (l.take i).sum + (l'.take (i - l.length)).sum := by
  rw [sizeUpTo, h, List.take_append, List.sum_append]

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
  (mem_boundaries_append_iff α β).2 (Or.inl ⟨Fin.last m, α.last_mem_boundaries, rfl⟩)

/-- **Near-concatenation** `α ⊙ β` of a composition `α` of `m` with a composition `β` of `n`: the
composition of `m + n` whose blocks are those of `α` followed by those of `β`, except that the
last block of `α` and the first block of `β` are merged into one block. Its boundaries are those
of `α.append β` other than `m` (`Composition.boundaries_nearAppend`). There are two blocks to merge
only when both compositions are nonempty; otherwise `α ⊙ β` is the concatenation
(`Composition.nearAppend_of_left_zero` and `Composition.nearAppend_of_right_zero`). -/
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
    Finset.mem_erase.2 ⟨by simp [Fin.ext_iff, Ne.symm hm], (α.append β).zero_mem_boundaries⟩
  have hlast : Fin.last (m + n) ∈ (α.append β).boundaries.erase ⟨m, by omega⟩ :=
    Finset.mem_erase.2 ⟨by simp [Fin.ext_iff, hn], (α.append β).last_mem_boundaries⟩
  rw [nearAppend, CompositionAsSet.toComposition_boundaries]
  dsimp only
  rw [Finset.insert_eq_of_mem hlast, Finset.insert_eq_of_mem h0]

/-- Near-concatenation with the empty composition on the left is concatenation. -/
@[simp]
theorem nearAppend_of_left_zero (α : Composition 0) (β : Composition n) :
    α.nearAppend β = α.append β := by
  refine boundaries_injective ?_
  have h0 := (α.append β).zero_mem_boundaries
  have hlast := (α.append β).last_mem_boundaries
  rw [nearAppend, CompositionAsSet.toComposition_boundaries]
  ext j
  grind [Fin.ext_iff, Fin.val_zero]

/-- Near-concatenation with the empty composition on the right is concatenation. -/
@[simp]
theorem nearAppend_of_right_zero (α : Composition m) (β : Composition 0) :
    α.nearAppend β = α.append β := by
  refine boundaries_injective ?_
  have h0 := (α.append β).zero_mem_boundaries
  have hlast := (α.append β).last_mem_boundaries
  rw [nearAppend, CompositionAsSet.toComposition_boundaries]
  ext j
  grind [Fin.ext_iff]

/-- Near-concatenation of two nonempty compositions merges two blocks into one. -/
theorem length_nearAppend (α : Composition m) (β : Composition n) (hm : m ≠ 0) (hn : n ≠ 0) :
    (α.nearAppend β).length = α.length + β.length - 1 := by
  have h := (α.nearAppend β).card_boundaries_eq_succ_length
  rw [boundaries_nearAppend α β hm hn, Finset.card_erase_of_mem (mk_mem_boundaries_append α β),
    card_boundaries_eq_succ_length, length_append] at h
  omega

/-- Near-concatenation merges two single blocks into one: `(a) ⊙ (b) = (a + b)`. -/
@[simp]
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
private theorem image_val_boundaries_append (α : Composition m) (β : Composition n) :
    (α.append β).boundaries.image Fin.val =
      α.boundaries.image Fin.val ∪ (β.boundaries.image Fin.val).image (m + ·) := by
  rw [boundaries_append, Finset.image_union, Finset.map_eq_image, Finset.map_eq_image,
    Finset.image_image, Finset.image_image, Finset.image_image]
  rfl

/-- The values of the boundaries of a near-concatenation of nonempty compositions: those of the
concatenation, other than `m`. -/
private theorem image_val_boundaries_nearAppend (α : Composition m) (β : Composition n)
    (hm : m ≠ 0) (hn : n ≠ 0) :
    (α.nearAppend β).boundaries.image Fin.val =
      ((α.append β).boundaries.image Fin.val).erase m := by
  rw [boundaries_nearAppend α β hm hn, Finset.image_erase Fin.val_injective]

/-- Two compositions of the same size whose boundaries have the same values have the same
blocks. -/
private theorem blocks_eq_of_image_val_boundaries_eq {N N' : ℕ} (d : Composition N)
    (d' : Composition N') (hN : N = N')
    (h : d.boundaries.image Fin.val = d'.boundaries.image Fin.val) : d.blocks = d'.blocks := by
  subst hN
  exact congrArg blocks (boundaries_injective (Finset.image_injective Fin.val_injective h))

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
  refine blocks_eq_of_image_val_boundaries_eq _ _ (by omega) ?_
  have hα : ∀ x ∈ α.boundaries.image Fin.val, x ≤ m := fun x hx => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact Nat.lt_succ_iff.1 i.isLt
  rw [image_val_boundaries_nearAppend _ _ (by omega) (by omega)]
  simp only [image_val_boundaries_append, boundaries_single, Finset.image_insert,
    Finset.image_singleton, Fin.val_zero, Fin.val_last]
  ext x
  simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_image (f := (_ + ·)),
    Finset.mem_insert, Finset.mem_singleton]
  grind

/-- **Merging a last block with a single block**: `(α · (a)) ⊙ (b)` has the blocks of `α`, then
the block `a + b`. -/
theorem append_single_nearAppend_single_blocks (α : Composition m) {a b : ℕ} (ha : 0 < a)
    (hb : 0 < b) :
    ((α.append (single a ha)).nearAppend (single b hb)).blocks = α.blocks ++ [a + b] := by
  have h := nearAppend_append_single_blocks α (ones 0) ha hb
  -- Appending the empty composition `ones 0` changes nothing.
  rwa [show (single b hb).append (ones 0) = single b hb from Composition.ext (by simp), ones_blocks,
    List.replicate_zero] at h

/-! ### Coarsenings of concatenations

A composition `ε` is coarser than `α` when the boundaries of `ε` are among those of `α`. The
coarsenings of `α.append β` are the concatenations and the near-concatenations of a coarsening
of `α` with a coarsening of `β`, according to whether `m` is a boundary; the coarsenings of
`α.nearAppend β` are the near-concatenations. A coarsening `ε` of a composition of `m + n` is cut
back into its two pieces by `Composition.restrictLeft` and `Composition.restrictRight`. -/

/-- The composition of `m` whose boundaries are `m` and the boundaries of `ε` that are at most
`m`. -/
def restrictLeft (ε : Composition (m + n)) : Composition m :=
  CompositionAsSet.toComposition
    { boundaries := insert (Fin.last m)
        (Finset.univ.filter fun i : Fin (m + 1) => (⟨i, by omega⟩ : Fin (m + n + 1)) ∈ ε.boundaries)
      zero_mem := Finset.mem_insert_of_mem
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, ε.zero_mem_boundaries⟩)
      getLast_mem := Finset.mem_insert_self _ _ }

/-- The composition of `n` whose boundaries are `0` and the boundaries of `ε` that are at least
`m`, shifted down by `m`. -/
def restrictRight (ε : Composition (m + n)) : Composition n :=
  CompositionAsSet.toComposition
    { boundaries := insert 0
        (Finset.univ.filter fun i : Fin (n + 1) =>
          (⟨m + i, by omega⟩ : Fin (m + n + 1)) ∈ ε.boundaries)
      zero_mem := Finset.mem_insert_self _ _
      getLast_mem := Finset.mem_insert_of_mem
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, ε.last_mem_boundaries⟩) }

/-- The boundaries of `restrictLeft ε` are `m` and the boundaries of `ε` that are at most `m`. -/
theorem mem_boundaries_restrictLeft_iff {ε : Composition (m + n)} {i : Fin (m + 1)} :
    i ∈ (restrictLeft ε).boundaries ↔
      (i : ℕ) = m ∨ (⟨i, by omega⟩ : Fin (m + n + 1)) ∈ ε.boundaries := by
  simp [restrictLeft, Fin.ext_iff]

/-- The boundaries of `restrictRight ε` are `0` and the boundaries of `ε` that are at least `m`,
shifted down by `m`. -/
theorem mem_boundaries_restrictRight_iff {ε : Composition (m + n)} {i : Fin (n + 1)} :
    i ∈ (restrictRight ε).boundaries ↔
      (i : ℕ) = 0 ∨ (⟨m + i, by omega⟩ : Fin (m + n + 1)) ∈ ε.boundaries := by
  simp only [restrictRight, CompositionAsSet.toComposition_boundaries, Finset.mem_insert,
    Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_zero]

/-- Cutting a concatenation `γ.append δ` at `m` recovers `γ` on the left. -/
@[simp]
theorem restrictLeft_append (γ : Composition m) (δ : Composition n) :
    restrictLeft (γ.append δ) = γ := by
  refine boundaries_injective <| Finset.ext fun i => ?_
  rw [mem_boundaries_restrictLeft_iff, mem_boundaries_append_iff]
  have hlast : i = Fin.last m ↔ (i : ℕ) = m := Fin.ext_iff
  constructor
  · rintro (h | ⟨a, ha, hai⟩ | ⟨a, -, hai⟩)
    · exact hlast.2 h ▸ γ.last_mem_boundaries
    · exact Fin.ext hai ▸ ha
    · exact hlast.2 (by have := i.isLt; simp only at hai; omega) ▸ γ.last_mem_boundaries
  · exact fun hi => Or.inr (Or.inl ⟨i, hi, rfl⟩)

/-- Cutting a concatenation `γ.append δ` at `m` recovers `δ` on the right. -/
@[simp]
theorem restrictRight_append (γ : Composition m) (δ : Composition n) :
    restrictRight (γ.append δ) = δ := by
  refine boundaries_injective <| Finset.ext fun i => ?_
  rw [mem_boundaries_restrictRight_iff, mem_boundaries_append_iff]
  have hzero : i = 0 ↔ (i : ℕ) = 0 := Fin.ext_iff
  constructor
  · rintro (h | ⟨a, -, hai⟩ | ⟨a, ha, hai⟩)
    · exact hzero.2 h ▸ δ.zero_mem_boundaries
    · exact hzero.2 (by have := a.isLt; simp only at hai; omega) ▸ δ.zero_mem_boundaries
    · have hai' : a = i := Fin.ext (by simp only at hai; omega)
      exact hai' ▸ ha
  · exact fun hi => Or.inr (Or.inr ⟨i, hi, rfl⟩)

/-- The boundaries of the two pieces of `ε`, put back together, are those of `ε` and `m`. -/
theorem mem_boundaries_restrictLeft_append_restrictRight_iff (ε : Composition (m + n))
    {j : Fin (m + n + 1)} :
    j ∈ ((restrictLeft ε).append (restrictRight ε)).boundaries ↔
      j ∈ ε.boundaries ∨ (j : ℕ) = m := by
  rw [mem_boundaries_append_iff]
  simp only [mem_boundaries_restrictLeft_iff, mem_boundaries_restrictRight_iff]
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

/-- A composition of `m + n` with the boundary `m` is the concatenation of its two pieces. -/
theorem restrictLeft_append_restrictRight (ε : Composition (m + n))
    (h : (⟨m, by omega⟩ : Fin (m + n + 1)) ∈ ε.boundaries) :
    (restrictLeft ε).append (restrictRight ε) = ε := by
  refine boundaries_injective <| Finset.ext fun j => ?_
  rw [mem_boundaries_restrictLeft_append_restrictRight_iff, or_iff_left_iff_imp]
  exact fun hj => (Fin.ext hj : j = ⟨m, by omega⟩) ▸ h

/-- A composition of `m + n` without the boundary `m`, for nonempty pieces, is the
near-concatenation of its two pieces. -/
theorem restrictLeft_nearAppend_restrictRight (ε : Composition (m + n)) (hm : m ≠ 0)
    (hn : n ≠ 0) (h : (⟨m, by omega⟩ : Fin (m + n + 1)) ∉ ε.boundaries) :
    (restrictLeft ε).nearAppend (restrictRight ε) = ε := by
  refine boundaries_injective <| Finset.ext fun j => ?_
  rw [mem_boundaries_nearAppend_iff _ _ hm hn,
    mem_boundaries_restrictLeft_append_restrictRight_iff]
  refine ⟨fun ⟨hj, hjm⟩ => hj.resolve_right hjm, fun hj => ⟨Or.inl hj, fun hjm => h ?_⟩⟩
  exact (Fin.ext hjm : j = ⟨m, by omega⟩) ▸ hj

/-- Cutting a near-concatenation `γ.nearAppend δ` at `m` recovers `γ` on the left. -/
@[simp]
theorem restrictLeft_nearAppend (γ : Composition m) (δ : Composition n) :
    restrictLeft (γ.nearAppend δ) = γ := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [nearAppend_of_left_zero, restrictLeft_append]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [nearAppend_of_right_zero, restrictLeft_append]
  refine (boundaries_injective <| Finset.ext fun i => ?_).trans (restrictLeft_append γ δ)
  rw [mem_boundaries_restrictLeft_iff, mem_boundaries_restrictLeft_iff,
    mem_boundaries_nearAppend_iff _ _ hm hn]
  simp only
  tauto

/-- Cutting a near-concatenation `γ.nearAppend δ` at `m` recovers `δ` on the right. -/
@[simp]
theorem restrictRight_nearAppend (γ : Composition m) (δ : Composition n) :
    restrictRight (γ.nearAppend δ) = δ := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [nearAppend_of_left_zero, restrictRight_append]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [nearAppend_of_right_zero, restrictRight_append]
  refine (boundaries_injective <| Finset.ext fun i => ?_).trans (restrictRight_append γ δ)
  rw [mem_boundaries_restrictRight_iff, mem_boundaries_restrictRight_iff,
    mem_boundaries_nearAppend_iff _ _ hm hn]
  simp only
  grind

/-- The left piece of a coarsening of `α.append β` is coarser than `α`. -/
theorem boundaries_restrictLeft_subset {α : Composition m} {β : Composition n}
    {ε : Composition (m + n)} (h : ε.boundaries ⊆ (α.append β).boundaries) :
    (restrictLeft ε).boundaries ⊆ α.boundaries := by
  intro i hi
  rw [← restrictLeft_append α β, mem_boundaries_restrictLeft_iff]
  exact (mem_boundaries_restrictLeft_iff.1 hi).imp_right fun hj => h hj

/-- The right piece of a coarsening of `α.append β` is coarser than `β`. -/
theorem boundaries_restrictRight_subset {α : Composition m} {β : Composition n}
    {ε : Composition (m + n)} (h : ε.boundaries ⊆ (α.append β).boundaries) :
    (restrictRight ε).boundaries ⊆ β.boundaries := by
  intro i hi
  rw [← restrictRight_append α β, mem_boundaries_restrictRight_iff]
  exact (mem_boundaries_restrictRight_iff.1 hi).imp_right fun hj => h hj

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
  refine Finset.sum_nbij' (fun ε => (restrictLeft ε, restrictRight ε))
    (fun p => p.1.nearAppend p.2) (fun ε hε => ?_) (fun p hp => ?_) (fun ε hε => ?_)
    (fun p _ => ?_) (fun ε hε => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      boundaries_nearAppend α β hm hn, Finset.subset_erase] at hε ⊢
    exact ⟨boundaries_restrictLeft_subset hε.1, boundaries_restrictRight_subset hε.1⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hp ⊢
    exact boundaries_nearAppend_subset_boundaries_nearAppend hm hn hp.1 hp.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, boundaries_nearAppend α β hm hn,
      Finset.subset_erase] at hε
    exact restrictLeft_nearAppend_restrictRight ε hm hn hε.2
  · rw [restrictLeft_nearAppend, restrictRight_nearAppend]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, boundaries_nearAppend α β hm hn,
      Finset.subset_erase] at hε
    rw [restrictLeft_nearAppend_restrictRight ε hm hn hε.2]

/-- **The refinements of `α` with the boundary `m`** are the concatenations of a refinement of the
left piece of `α` with a refinement of its right piece: a sum over the compositions `β` refining
`α` that have the boundary `m` is a double sum over the `γ` refining `α.restrictLeft` and the `δ`
refining `α.restrictRight`. -/
theorem sum_subset_boundaries_and_mem {M : Type*} [AddCommMonoid M] (α : Composition (m + n))
    (f : Composition (m + n) → M) :
    ∑ β : Composition (m + n) with
        α.boundaries ⊆ β.boundaries ∧ (⟨m, by omega⟩ : Fin (m + n + 1)) ∈ β.boundaries, f β =
      ∑ γ : Composition m with (restrictLeft α).boundaries ⊆ γ.boundaries,
        ∑ δ : Composition n with (restrictRight α).boundaries ⊆ δ.boundaries,
          f (γ.append δ) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun β => (restrictLeft β, restrictRight β))
    (fun p => p.1.append p.2) (fun β hβ => ?_) (fun p hp => ?_) (fun β hβ => ?_)
    (fun p _ => ?_) (fun β hβ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hβ ⊢
    exact ⟨fun i hi => mem_boundaries_restrictLeft_iff.2 <|
        (mem_boundaries_restrictLeft_iff.1 hi).imp_right fun h => hβ.1 h,
      fun i hi => mem_boundaries_restrictRight_iff.2 <|
        (mem_boundaries_restrictRight_iff.1 hi).imp_right fun h => hβ.1 h⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hp ⊢
    exact ⟨fun j hj => boundaries_append_subset_boundaries_append hp.1 hp.2 <|
      (mem_boundaries_restrictLeft_append_restrictRight_iff α).2 (Or.inl hj),
      mk_mem_boundaries_append _ _⟩
  · exact restrictLeft_append_restrictRight β (Finset.mem_filter.1 hβ).2.2
  · rw [restrictLeft_append, restrictRight_append]
  · rw [restrictLeft_append_restrictRight β (Finset.mem_filter.1 hβ).2.2]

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

@[simp]
theorem length_reverse (c : Composition n) : c.reverse.length = c.length := by
  simp [Composition.length]

/-- The `i`-th block of `c.reverse` is the `i`-th block of `c` counted from the end. -/
@[simp]
theorem reverse_blocksFun (c : Composition n) (i : Fin c.reverse.length) :
    c.reverse.blocksFun i = c.blocksFun (Fin.rev (Fin.cast c.length_reverse i)) := by
  simp [blocksFun, Nat.sub_sub, Nat.add_comm 1]

/-- The first `k` blocks of `c.reverse` are the last `k` blocks of `c`, so their total size is `n`
minus the total size of the other blocks of `c`. -/
theorem sizeUpTo_reverse (c : Composition n) (k : ℕ) :
    c.reverse.sizeUpTo k = n - c.sizeUpTo (c.length - k) := by
  rw [sizeUpTo, reverse_blocks, List.take_reverse, List.sum_reverse, blocks_length, ← drop_blocks]
  exact (c.drop (c.length - k)).blocks_sum

/-- **The boundaries of the reversed composition** are the boundaries of `c` read backwards. -/
@[simp]
theorem mem_boundaries_reverse (c : Composition n) {j : Fin (n + 1)} :
    j ∈ c.reverse.boundaries ↔ j.rev ∈ c.boundaries := by
  -- The backward implication for `c` is the forward one for `c.reverse`.
  have key (c : Composition n) (j : Fin (n + 1)) (hj : j ∈ c.reverse.boundaries) :
      j.rev ∈ c.boundaries := by
    obtain ⟨k, hk⟩ := c.reverse.mem_boundaries_iff.mp hj
    refine c.mem_boundaries_iff.mpr ⟨c.length - k, ?_⟩
    have := c.sizeUpTo_le (c.length - k)
    rw [sizeUpTo_reverse] at hk
    rw [Fin.val_rev]
    omega
  exact ⟨key c j, fun h => by simpa using key c.reverse j.rev (by simpa using h)⟩

/-- **Reversal preserves and reflects refinement**: the reverse of `d` refines the reverse of `c`
exactly when `d` refines `c`. -/
@[simp]
theorem boundaries_reverse_subset_boundaries_reverse_iff {c d : Composition n} :
    c.reverse.boundaries ⊆ d.reverse.boundaries ↔ c.boundaries ⊆ d.boundaries := by
  refine ⟨fun h j hj => ?_, fun h j hj => ?_⟩
  · simpa using @h j.rev (by simpa using hj)
  · simpa using h (c.mem_boundaries_reverse.mp hj)

/-! ### The composition of an exponent vector -/

section ofFinsupp

open Finsupp

/-- The exponent vector `∑ᵢ single (φ i) (cᵢ)` of the monomial `∏ᵢ x_(φ i)^(cᵢ)` of a composition
`c` of `n` has degree `n`. -/
theorem degree_sum_single_blocksFun {σ : Type*} (c : Composition n) (φ : Fin c.length → σ) :
    (∑ i, Finsupp.single (φ i) (c.blocksFun i)).degree = n := by
  rw [map_sum]
  simp only [degree_single, c.sum_blocksFun]

/-- The letters occurring in the exponent vector `∑ᵢ single (φ i) (aᵢ)` of a composition
`α = (a_0, …, a_(k-1))` placed along an injective map `φ : Fin k → σ` are the image of `φ`, since
every part of `α` is positive. -/
theorem support_sum_single_blocksFun {σ : Type*} [DecidableEq σ] (α : Composition n)
    {φ : Fin α.length → σ} (hφ : Function.Injective φ) :
    (∑ i, Finsupp.single (φ i) (α.blocksFun i)).support = Finset.univ.image φ := by
  rw [← Finsupp.mapDomain_equivFunOnFinite_symm, Finsupp.mapDomain_support_of_injective hφ,
    Finset.eq_univ_of_forall (s := (Finsupp.equivFunOnFinite.symm α.blocksFun).support)
      fun i => by simp [Nat.one_le_iff_ne_zero.mp (α.one_le_blocksFun i)]]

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

/-- The blocks of the composition of an exponent vector `t` are, up to order, the nonzero values of
`t`. -/
theorem coe_ofFinsupp_blocks (t : σ →₀ ℕ) (h : t.degree = n) :
    ((ofFinsupp t h).blocks : Multiset ℕ) = t.support.val.map t := by
  rw [ofFinsupp_blocks, ← Multiset.map_coe, Finset.sort_eq]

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

/-- Renaming the letters of an exponent vector `t` along a map `f`: if the letters of the support of
`t` are, in increasing order, `φ 0, …, φ (k-1)`, then `t.mapDomain f = ∑ᵢ single (f (φ i)) (aᵢ)` for
the composition `(a_0, …, a_(k-1))` of `t`. -/
theorem mapDomain_eq_sum_single_ofFinsupp_blocksFun {τ : Type*} (f : σ → τ) (t : σ →₀ ℕ)
    (h : t.degree = n) :
    t.mapDomain f = ∑ i, Finsupp.single (f (t.support.orderEmbOfFin (ofFinsupp_length t h).symm i))
      ((ofFinsupp t h).blocksFun i) := by
  conv_lhs => rw [← sum_single_ofFinsupp_blocksFun t h]
  simp only [mapDomain_finsetSum, mapDomain_single]

/-- **The composition of the monomial of a composition**: for a strictly increasing `φ`, the
composition of the exponent vector `∑ᵢ single (φ i) (cᵢ)` of `∏ᵢ x_(φ i)^(cᵢ)` is `c`. -/
theorem ofFinsupp_sum_single (c : Composition n) {φ : Fin c.length → σ} (hφ : StrictMono φ) :
    ofFinsupp (∑ i, Finsupp.single (φ i) (c.blocksFun i)) (c.degree_sum_single_blocksFun φ) =
      c := by
  classical
  set t : σ →₀ ℕ := ∑ i, Finsupp.single (φ i) (c.blocksFun i)
  have ht : ∀ i, t (φ i) = c.blocksFun i := fun i => by
    simp [t, sum_apply, Finsupp.single_apply, hφ.injective.eq_iff]
  have hsupp : t.support = Finset.univ.image φ := c.support_sum_single_blocksFun hφ.injective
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

/-- **Moving an exponent vector along the alphabet keeps its composition**: renaming the letters
along a strictly increasing map does not change the composition of an exponent vector. -/
@[simp]
theorem ofFinsupp_mapDomain {τ : Type*} [LinearOrder τ] {f : σ → τ} (hf : StrictMono f)
    (t : σ →₀ ℕ) (h : (t.mapDomain f).degree = n) :
    ofFinsupp (t.mapDomain f) h = ofFinsupp t ((degree_mapDomain f t).symm.trans h) := by
  simp only [mapDomain_eq_sum_single_ofFinsupp_blocksFun f t ((degree_mapDomain f t).symm.trans h)]
  exact ofFinsupp_sum_single _ (hf.comp (OrderEmbedding.strictMono _))

/-- **Renaming the letters along a strictly increasing map does not change the index of a
monomial** in `Σ n, Composition n`. -/
theorem sigma_mk_ofFinsupp_mapDomain {τ : Type*} [LinearOrder τ] {f : σ → τ} (hf : StrictMono f)
    (t : σ →₀ ℕ) :
    (⟨(t.mapDomain f).degree, ofFinsupp (t.mapDomain f) rfl⟩ : Σ n : ℕ, Composition n) =
      ⟨t.degree, ofFinsupp t rfl⟩ := by
  rw [sigma_eq_iff_blocks_eq, ofFinsupp_mapDomain hf, ofFinsupp_blocks, ofFinsupp_blocks]

/-- **Extending by zero along a strictly increasing embedding does not change the index of a
monomial** in `Σ n, Composition n`. -/
theorem sigma_mk_ofFinsupp_embDomain {τ : Type*} [LinearOrder τ] {f : σ ↪ τ} (hf : StrictMono f)
    (t : σ →₀ ℕ) :
    (⟨(t.embDomain f).degree, ofFinsupp (t.embDomain f) rfl⟩ : Σ n : ℕ, Composition n) =
      ⟨t.degree, ofFinsupp t rfl⟩ := by
  rw [embDomain_eq_mapDomain, sigma_mk_ofFinsupp_mapDomain hf]

/-- **A composition is recovered from an exponent vector of its shape.** If
`t = ∑ᵢ single (φ i) (aᵢ)` for a composition `α = (a_0, …, a_(k-1))` and a strictly increasing map
`φ : Fin k → σ`, the parts of `α` are the values of `t` at the letters of its support, in increasing
order. -/
theorem blocks_eq_map_sort_support (α : Composition n) {φ : Fin α.length → σ} (hφ : StrictMono φ)
    {t : σ →₀ ℕ} (ht : ∑ i, Finsupp.single (φ i) (α.blocksFun i) = t) :
    α.blocks = t.support.sort.map t := by
  subst ht
  exact (congrArg blocks (α.ofFinsupp_sum_single hφ)).symm.trans (ofFinsupp_blocks _ _)

/-- **Ordered products over the parts of an exponent vector.** If `g 0 = 1`, then the ordered
product of the `g a` over the parts `a` of the composition of an exponent vector `t` on `Fin d` is
the ordered product of all the `g (t i)`: the letters with exponent `0` contribute the factor
`1`. -/
theorem prod_map_blocks_ofFinsupp {M : Type*} [Monoid M] (g : ℕ → M) (hg : g 0 = 1) {d : ℕ}
    (t : Fin d →₀ ℕ) (h : t.degree = n) :
    ((ofFinsupp t h).blocks.map g).prod = (List.ofFn fun i => g (t i)).prod := by
  rw [ofFinsupp_blocks, List.map_map, Finset.prod_map_sort_subset (Finset.subset_univ _) (g ∘ t)
    fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi, hg], Fin.sort_univ, List.ofFn_eq_map,
    Function.comp_def]

end ofFinsupp

/-! ### Quasi-shuffles -/

variable {m : ℕ}

open Classical in
/-- The **quasi-shuffles** of the compositions `α` of `n` and `β` of `m` with weight `γ`, a
composition of `n + m`: the pairs of strictly increasing maps `f : Fin α.length → Fin γ.length` and
`g : Fin β.length → Fin γ.length` such that each part of `γ` is the sum of the parts of `α` and of
`β` sent to it, `γ_t = ∑_(f i = t) α_i + ∑_(g j = t) β_j`. -/
noncomputable def quasiShuffles (α : Composition n) (β : Composition m)
    (γ : Composition (n + m)) :
    Finset ((Fin α.length → Fin γ.length) × (Fin β.length → Fin γ.length)) :=
  {p | StrictMono p.1 ∧ StrictMono p.2 ∧ ∀ t, γ.blocksFun t =
    ∑ i with p.1 i = t, α.blocksFun i + ∑ j with p.2 j = t, β.blocksFun j}

@[simp]
theorem mem_quasiShuffles {α : Composition n} {β : Composition m} {γ : Composition (n + m)}
    {p : (Fin α.length → Fin γ.length) × (Fin β.length → Fin γ.length)} :
    p ∈ α.quasiShuffles β γ ↔ StrictMono p.1 ∧ StrictMono p.2 ∧ ∀ t, γ.blocksFun t =
      ∑ i with p.1 i = t, α.blocksFun i + ∑ j with p.2 j = t, β.blocksFun j := by
  simp [quasiShuffles]

/-- Along a quasi-shuffle `(f, g)` of `α` and `β` with weight `γ`, a sum over the parts of `γ` of
an additive function of the part splits into the sums over the parts of `α` and of `β`:
`∑_t h_t (γ_t) = ∑_i h_(f i) (α_i) + ∑_j h_(g j) (β_j)`. -/
theorem sum_blocksFun_of_mem_quasiShuffles {M : Type*} [AddCommMonoid M] {α : Composition n}
    {β : Composition m} {γ : Composition (n + m)}
    {p : (Fin α.length → Fin γ.length) × (Fin β.length → Fin γ.length)}
    (hp : p ∈ α.quasiShuffles β γ) (h : Fin γ.length → ℕ →+ M) :
    ∑ t, h t (γ.blocksFun t) =
      ∑ i, h (p.1 i) (α.blocksFun i) + ∑ j, h (p.2 j) (β.blocksFun j) := by
  -- Regroup a sum over the parts `i` of `α` (or of `β`) by the part `g i` of `γ` they are sent to.
  have fiberwise {k : ℕ} (g : Fin k → Fin γ.length) (a : Fin k → ℕ) :
      ∑ t, ∑ i with g i = t, h t (a i) = ∑ i, h (g i) (a i) := by
    rw [← Finset.sum_fiberwise Finset.univ g fun i => h (g i) (a i)]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i hi => by
      rw [(Finset.mem_filter.mp hi).2]
  simp only [(mem_quasiShuffles.mp hp).2.2, map_add, map_sum, Finset.sum_add_distrib, fiberwise]

/-- Along a quasi-shuffle `(f, g)` of `α` and `β` with weight `γ`, the exponent vector obtained by
placing the parts of `γ` at the letters `χ t` is that of the parts of `α` at the letters `χ (f i)`
and of `β` at the letters `χ (g j)`. -/
theorem sum_single_blocksFun_of_mem_quasiShuffles {σ : Type*} {α : Composition n}
    {β : Composition m} {γ : Composition (n + m)}
    {p : (Fin α.length → Fin γ.length) × (Fin β.length → Fin γ.length)}
    (hp : p ∈ α.quasiShuffles β γ) (χ : Fin γ.length → σ) :
    ∑ t, Finsupp.single (χ t) (γ.blocksFun t) =
      ∑ i, Finsupp.single (χ (p.1 i)) (α.blocksFun i) +
        ∑ j, Finsupp.single (χ (p.2 j)) (β.blocksFun j) :=
  sum_blocksFun_of_mem_quasiShuffles hp fun t => Finsupp.singleAddHom (χ t)

/-- The images of the two maps of a quasi-shuffle of `α` and `β` with weight `γ` cover the parts of
`γ`, since every part of `γ` is positive. -/
theorem range_union_range_eq_univ_of_mem_quasiShuffles {α : Composition n} {β : Composition m}
    {γ : Composition (n + m)} {p : (Fin α.length → Fin γ.length) × (Fin β.length → Fin γ.length)}
    (hp : p ∈ α.quasiShuffles β γ) : Set.range p.1 ∪ Set.range p.2 = Set.univ := by
  refine Set.eq_univ_of_forall fun t => ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_range, not_or, not_exists] at h
  have ht := (mem_quasiShuffles.mp hp).2.2 t
  rw [Finset.sum_eq_zero fun i hi => absurd (Finset.mem_filter.mp hi).2 (h.1 i),
    Finset.sum_eq_zero fun j hj => absurd (Finset.mem_filter.mp hj).2 (h.2 j)] at ht
  exact Nat.one_le_iff_ne_zero.mp (γ.one_le_blocksFun t) ht

/-- **Every pair of strictly increasing maps with jointly surjective images is a quasi-shuffle.**
For strictly increasing maps `f : Fin α.length → Fin k` and `g : Fin β.length → Fin k` whose images
cover `Fin k`, the parts `∑_(f i = t) α_i + ∑_(g j = t) β_j` are positive and form a composition
`γ` of `n + m` with `k` parts, and `(f, g)` is a quasi-shuffle of `α` and `β` with weight `γ`. -/
theorem exists_mem_quasiShuffles {α : Composition n} {β : Composition m} {k : ℕ}
    {f : Fin α.length → Fin k} {g : Fin β.length → Fin k} (hf : StrictMono f) (hg : StrictMono g)
    (hfg : ∀ t, t ∈ Set.range f ∨ t ∈ Set.range g) :
    ∃ (γ : Composition (n + m)) (h : γ.length = k),
      (Fin.cast h.symm ∘ f, Fin.cast h.symm ∘ g) ∈ α.quasiShuffles β γ := by
  set w : Fin k → ℕ := fun t => ∑ i with f i = t, α.blocksFun i + ∑ j with g j = t, β.blocksFun j
    with hw
  -- Some part of `α` or of `β` is sent to `t`, and it is positive.
  have hpos (t : Fin k) : 0 < w t := by
    rcases hfg t with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact add_pos_of_pos_of_nonneg (Finset.sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩, α.one_le_blocksFun i⟩) (Nat.zero_le _)
    · exact add_pos_of_nonneg_of_pos (Nat.zero_le _) (Finset.sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩, β.one_le_blocksFun j⟩)
  have hsum : ∑ t, w t = n + m := by
    simp only [hw, Finset.sum_add_distrib, Finset.sum_fiberwise, α.sum_blocksFun, β.sum_blocksFun]
  let γ : Composition (n + m) :=
    ⟨List.ofFn w, fun hi => by
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hi
      exact hpos t, by rw [List.sum_ofFn, hsum]⟩
  have hγ : γ.length = k := by rw [← blocks_length, List.length_ofFn]
  -- `γ.blocksFun` is `γ.blocks.get`, and the blocks of `γ` are `List.ofFn w`.
  have hγw (t : Fin γ.length) : γ.blocksFun t = w (Fin.cast hγ t) := List.get_ofFn w t
  refine ⟨γ, hγ, mem_quasiShuffles.mpr ⟨(Fin.cast_strictMono hγ.symm).comp hf,
    (Fin.cast_strictMono hγ.symm).comp hg, fun t => ?_⟩⟩
  simp only [hγw, hw, Function.comp_apply, Fin.ext_iff, Fin.val_cast]

/-- **Every pair of strictly increasing maps factors uniquely through a quasi-shuffle.** For
strictly increasing maps `φ : Fin α.length → σ` and `ψ : Fin β.length → σ` into a linear order,
there are a unique composition `γ` of `n + m`, strictly increasing map `χ : Fin γ.length → σ` and
quasi-shuffle `(f, g)` of `α` and `β` with weight `γ` such that `φ = χ ∘ f` and `ψ = χ ∘ g`: the map
`χ` is the increasing enumeration of the union of the images of `φ` and `ψ`, and `γ_t` is the sum of
the parts of `α` and of `β` placed at the letter `χ t`. -/
theorem existsUnique_mem_quasiShuffles_comp_eq {σ : Type*} [LinearOrder σ] {α : Composition n}
    {β : Composition m} {φ : Fin α.length → σ} {ψ : Fin β.length → σ} (hφ : StrictMono φ)
    (hψ : StrictMono ψ) :
    ∃! x : Σ γ : Composition (n + m),
        (Fin γ.length → σ) × (Fin α.length → Fin γ.length) × (Fin β.length → Fin γ.length),
      StrictMono x.2.1 ∧ x.2.2 ∈ α.quasiShuffles β x.1 ∧ x.2.1 ∘ x.2.2.1 = φ ∧
        x.2.1 ∘ x.2.2.2 = ψ := by
  refine existsUnique_of_exists_of_unique ?_ ?_
  · set S := Finset.univ.image φ ∪ Finset.univ.image ψ
    set e := S.orderIsoOfFin rfl
    have hφS (i : Fin α.length) : φ i ∈ S :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem φ (Finset.mem_univ i))
    have hψS (j : Fin β.length) : ψ j ∈ S :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem ψ (Finset.mem_univ j))
    set f : Fin α.length → Fin S.card := fun i => e.symm ⟨φ i, hφS i⟩
    set g : Fin β.length → Fin S.card := fun j => e.symm ⟨ψ j, hψS j⟩
    have hfg (t : Fin S.card) : t ∈ Set.range f ∨ t ∈ Set.range g := by
      rcases Finset.mem_union.mp (e t).property with h | h
      · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
        exact Or.inl ⟨i, e.symm_apply_eq.mpr (Subtype.ext hi)⟩
      · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
        exact Or.inr ⟨j, e.symm_apply_eq.mpr (Subtype.ext hj)⟩
    obtain ⟨γ, hγ, hmem⟩ := exists_mem_quasiShuffles
      (e.symm.strictMono.comp fun _ _ h => Subtype.mk_lt_mk.mpr (hφ h))
      (e.symm.strictMono.comp fun _ _ h => Subtype.mk_lt_mk.mpr (hψ h)) hfg
    refine ⟨⟨γ, fun t => e (Fin.cast hγ t), _⟩, (Subtype.val_strictMono _).comp
      (e.strictMono.comp (Fin.cast_strictMono hγ)), hmem, ?_, ?_⟩
    · funext i
      simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, e.apply_symm_apply]
    · funext j
      simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, e.apply_symm_apply]
  · rintro ⟨γ, χ, f, g⟩ ⟨γ', χ', f', g'⟩ ⟨hχ, hp, rfl, rfl⟩ ⟨hχ', hp', hf, hg⟩
    have hf' (i : Fin α.length) : χ' (f' i) = χ (f i) := congrFun hf i
    have hg' (j : Fin β.length) : χ' (g' j) = χ (g j) := congrFun hg j
    -- The exponent vector `∑_t single (χ t) γ_t` is determined by `(χ ∘ f, χ ∘ g)`, and it
    -- determines `γ`.
    have he : ∑ t, Finsupp.single (χ t) (γ.blocksFun t) =
        ∑ t, Finsupp.single (χ' t) (γ'.blocksFun t) := by
      rw [sum_single_blocksFun_of_mem_quasiShuffles hp,
        sum_single_blocksFun_of_mem_quasiShuffles hp']
      simp only [hf', hg']
    obtain rfl : γ = γ' := Composition.ext <|
      (γ.blocks_eq_map_sort_support hχ he).trans (γ'.blocks_eq_map_sort_support hχ' rfl).symm
    -- The images of `χ ∘ f` and `χ ∘ g` cover the image of `χ`, which determines `χ`.
    have hrange {χ : Fin γ.length → σ}
        {p : (Fin α.length → Fin γ.length) × (Fin β.length → Fin γ.length)}
        (hp : p ∈ α.quasiShuffles β γ) :
        Set.range χ = Set.range (χ ∘ p.1) ∪ Set.range (χ ∘ p.2) := by
      rw [Set.range_comp, Set.range_comp, ← Set.image_union,
        range_union_range_eq_univ_of_mem_quasiShuffles hp, Set.image_univ]
    obtain rfl : χ = χ' := (hχ.range_inj_of_wellFoundedLT hχ').mp <| by
      rw [hrange hp, hrange hp', hf, hg]
    obtain rfl : f = f' := funext fun i => hχ.injective (hf' i).symm
    obtain rfl : g = g' := funext fun j => hχ.injective (hg' j).symm
    rfl

end Composition

namespace Composition

variable {n : ℕ}

/-! ### The descent composition of a word -/

variable {τ : Type*} [LinearOrder τ]

/-- The **descent composition** `ofDescentSet n (descentSet w)` of a word `w : Fin n → τ` is `c`
exactly when, for adjacent positions `i` and `k = i + 1`, `w` strictly descends from `i` to `k`
exactly when `i` and `k` lie in different blocks of `c`. -/
theorem ofDescentSet_descentSet_eq_iff {c : Composition n} {w : Fin n → τ} :
    ofDescentSet n (TauCeti.descentSet w) = c ↔
      ∀ i k : Fin n, (k : ℕ) = i + 1 → (w k < w i ↔ c.index i < c.index k) := by
  have key {i k : Fin n} (hik : (k : ℕ) = i + 1) :
      k.castSucc ∈ (ofDescentSet n (TauCeti.descentSet w)).boundaries ↔ w k < w i := by
    rw [castSucc_mem_boundaries_ofDescentSet hik, TauCeti.mem_descentSet_iff_lt hik]
  refine ⟨?_, fun h => eq_of_forall_castSucc_mem_boundaries_iff fun i k hik => ?_⟩
  · rintro rfl i k hik
    rw [index_lt_index_iff_castSucc_mem_boundaries _ hik, key hik]
  · rw [key hik, h i k hik, c.index_lt_index_iff_castSucc_mem_boundaries hik]

/-- A composition `β` refines the descent composition of a word `w` exactly when `w` weakly
increases between adjacent positions in the same block of `β`. -/
theorem boundaries_ofDescentSet_descentSet_subset_iff {β : Composition n} {w : Fin n → τ} :
    (ofDescentSet n (TauCeti.descentSet w)).boundaries ⊆ β.boundaries ↔
      ∀ t t' : Fin n, (t' : ℕ) = t + 1 → β.index t = β.index t' → w t ≤ w t' := by
  rw [boundaries_subset_boundaries_iff]
  refine forall₂_congr fun i k => forall_congr' fun hik => ?_
  rw [castSucc_mem_boundaries_ofDescentSet hik, TauCeti.mem_descentSet_iff_lt hik,
    ← β.index_lt_index_iff_castSucc_mem_boundaries hik,
    (β.index_mono (Fin.le_def.mpr (by omega))).lt_iff_ne, ← not_lt]
  exact imp_not_comm

/-- A word weakly increases within each block of a composition `β` refining its descent
composition, in particular within each block of its descent composition. -/
theorem apply_le_apply_of_index_eq {β : Composition n} {w : Fin n → τ}
    (hw : (ofDescentSet n (TauCeti.descentSet w)).boundaries ⊆ β.boundaries) {t₁ t₂ : Fin n}
    (h : t₁ ≤ t₂) (hi : β.index t₁ = β.index t₂) : w t₁ ≤ w t₂ := by
  have hadj := boundaries_ofDescentSet_descentSet_subset_iff.mp hw
  rw [Fin.le_def] at h
  obtain ⟨d, hd⟩ : ∃ d, (t₂ : ℕ) = t₁ + d := ⟨t₂ - t₁, by omega⟩
  induction d generalizing t₂ with
  | zero => rw [Fin.ext (hd.trans (Nat.add_zero _))]
  | succ d ih =>
    let s : Fin n := ⟨t₁ + d, by omega⟩
    have hs₁ : t₁ ≤ s := Fin.le_def.mpr (Nat.le_add_right _ _)
    have hs₂ : s ≤ t₂ := Fin.le_def.mpr (by dsimp only [s]; omega)
    have his : β.index t₁ = β.index s :=
      le_antisymm (β.index_mono hs₁) (hi ▸ β.index_mono hs₂)
    exact (ih (by omega) his rfl).trans (hadj s t₂ (by dsimp only [s]; omega) (his ▸ hi))

/-- **Every composition is a descent composition**: for every composition `α` of `n` there is a
permutation of `Fin n` whose descents are the positions at the ends of the blocks of `α`, other than
the last one. -/
theorem exists_perm_ofDescentSet_descentSet_eq (α : Composition n) :
    ∃ u : Equiv.Perm (Fin n), ofDescentSet n (TauCeti.descentSet u) = α := by
  -- The permutation ranks the positions with the blocks listed from the last one to the first one,
  -- and the positions in each block in increasing order.
  refine ⟨Tuple.standardize (OrderDual.toDual ∘ α.index),
    ofDescentSet_descentSet_eq_iff.mpr fun i k hik => ?_⟩
  have hlt : i < k := Fin.lt_def.mpr (by omega)
  simp [Tuple.standardize_lt_standardize_iff, Prod.Lex.toLex_lt_toLex, hlt.not_gt]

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
