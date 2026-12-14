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
# Order of the blocks of a composition, descent compositions, exponent vectors and quasi-shuffles

The block index of a position in a composition is monotone, and a position lies in one of
the first `k` blocks exactly when it precedes their total size; it lies in the block `i` exactly
when it lies between the total sizes of the first `i` and the first `i + 1` blocks. This lets the
consecutive blocks of an arbitrary composition be used as the level sets of a monotone function,
and hence as the blocks of a standard parabolic subgroup of a symmetric group. Since every block is
nonempty, the total size of the first `i + j` blocks is at least that of the first `i` plus `j`.

Compositions of all sizes together are the lists of natural numbers, through
`Composition.sigmaEquivList`, which lowers every block by one. This identifies the words of a free
monoid on `ℕ` with compositions.

A composition also splits after any number `i` of its blocks, into the composition
`Composition.take c i` of the first `i` blocks and the composition `Composition.drop c i` of
the remaining ones. These are the two halves in the deconcatenation coproduct of the
quasisymmetric functions.

Reversing a composition reverses its blocks: the `i`-th block of `Composition.reverse c` is the
`i`-th block of `c` counted from the end (`Composition.reverse_blocksFun`).

A block and the number of blocks of a composition of `n` together exceed `n` by at most one
(`Composition.add_length_le_of_mem_blocks`).

## Inner boundaries and descent compositions

Mathlib's `compositionAsSetEquiv` encodes a composition of `n` by the subset of `{0, …, n - 2}`
of the `i` for which `i + 1` is an inner boundary
(`CompositionAsSet.mem_compositionAsSetEquiv_iff`). These subsets are ordered by inclusion as the
boundaries are (`CompositionAsSet.compositionAsSetEquiv_subset_iff`), the subset of a composition
with `k` blocks has `k - 1` elements (`CompositionAsSet.card_compositionAsSetEquiv`), and `i` lies
in it exactly when the positions `i` and `i + 1` lie in different blocks
(`Composition.mem_compositionAsSetEquiv_iff_index_ne`).

A composition `c` is the *descent composition* of a word `w : Fin n → α` in a linear order when
`w` strictly descends from a position to the next exactly when they lie in different blocks of `c`
(`Composition.IsDescentComposition`). Such a word weakly increases within each block
(`Composition.IsDescentComposition.le_of_index_eq`), and its descents are read off the subset
attached to `c` by `compositionAsSetEquiv`
(`Composition.isDescentComposition_iff_compositionAsSetEquiv`,
`Composition.forall_index_eq_imp_le_iff_compositionAsSetEquiv`).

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
support, read in increasing order (`Composition.blocks_eq_map_sort_support`).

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

@[simp]
theorem length_reverse (c : Composition n) : c.reverse.length = c.length := by
  simp [Composition.length]

/-- The `i`-th block of `c.reverse` is the `i`-th block of `c` counted from the end. -/
@[simp]
theorem reverse_blocksFun (c : Composition n) (i : Fin c.reverse.length) :
    c.reverse.blocksFun i = c.blocksFun (Fin.rev (Fin.cast c.length_reverse i)) := by
  simp [blocksFun, Nat.sub_sub, Nat.add_comm 1]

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

/-- **The composition of the monomial of a composition**: for a strictly increasing `φ`, the
composition of the exponent vector `∑ᵢ single (φ i) (cᵢ)` of `∏ᵢ x_(φ i)^(cᵢ)` is `c`. -/
theorem ofFinsupp_sum_single (c : Composition n) {φ : Fin c.length → σ} (hφ : StrictMono φ) :
    ofFinsupp (∑ i, Finsupp.single (φ i) (c.blocksFun i)) (c.degree_sum_single_blocksFun φ) =
      c := by
  classical
  set t : σ →₀ ℕ := ∑ i, Finsupp.single (φ i) (c.blocksFun i)
  have ht : ∀ i, t (φ i) = c.blocksFun i := fun i => by
    simp [t, Finsupp.finsetSum_apply, Finsupp.single_apply, hφ.injective.eq_iff]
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

/-- **A composition is recovered from an exponent vector of its shape.** If
`t = ∑ᵢ single (φ i) (aᵢ)` for a composition `α = (a_0, …, a_(k-1))` and a strictly increasing map
`φ : Fin k → σ`, the parts of `α` are the values of `t` at the letters of its support, in increasing
order. -/
theorem blocks_eq_map_sort_support (α : Composition n) {φ : Fin α.length → σ} (hφ : StrictMono φ)
    {t : σ →₀ ℕ} (ht : ∑ i, Finsupp.single (φ i) (α.blocksFun i) = t) :
    α.blocks = t.support.sort.map t := by
  subst ht
  exact (congrArg blocks (α.ofFinsupp_sum_single hφ)).symm.trans (ofFinsupp_blocks _ _)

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

namespace CompositionAsSet

variable {n : ℕ}

/-- The subset of `{0, …, n - 2}` attached by `compositionAsSetEquiv` to a composition contains `i`
exactly when `i + 1` is a boundary. -/
theorem mem_compositionAsSetEquiv_iff (c : CompositionAsSet n) (i : Fin (n - 1)) :
    i ∈ compositionAsSetEquiv n c ↔ (⟨1 + i, by omega⟩ : Fin (n + 1)) ∈ c.boundaries :=
  Set.mem_toFinset

/-- The shift `i ↦ 1 + i`, under which `compositionAsSetEquiv` lists the inner boundaries. -/
private def shiftEmbedding (n : ℕ) : Fin (n - 1) ↪ Fin (n + 1) :=
  ⟨fun i => ⟨1 + i, by omega⟩, fun i j h => by simpa [Fin.ext_iff] using h⟩

private theorem val_shiftEmbedding (i : Fin (n - 1)) : (shiftEmbedding n i : ℕ) = 1 + i :=
  (rfl)

/-- Shifted by one, the subset attached by `compositionAsSetEquiv` is the set of boundaries other
than `0` and `n`. -/
private theorem map_shiftEmbedding_compositionAsSetEquiv (c : CompositionAsSet n) :
    (compositionAsSetEquiv n c).map (shiftEmbedding n) =
      (c.boundaries.erase 0).erase (Fin.last n) := by
  ext j
  simp only [Finset.mem_map, Finset.mem_erase, ne_eq]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [Fin.ext_iff, val_shiftEmbedding, Fin.val_last, Fin.val_zero]
    exact ⟨by omega, by omega, (c.mem_compositionAsSetEquiv_iff i).mp hi⟩
  · rintro ⟨hl, h₀, hj⟩
    rw [Fin.ext_iff, Fin.val_last] at hl
    rw [Fin.ext_iff, Fin.val_zero] at h₀
    have hj' : (⟨1 + (j - 1 : ℕ), by omega⟩ : Fin (n + 1)) = j := Fin.ext (by dsimp only; omega)
    exact ⟨⟨j - 1, by omega⟩, (c.mem_compositionAsSetEquiv_iff _).mpr (by rwa [hj']),
      Fin.ext (by rw [val_shiftEmbedding]; dsimp only; omega)⟩

/-- The subsets of `{0, …, n - 2}` attached by `compositionAsSetEquiv` are ordered by inclusion as
the sets of boundaries are: one composition refines another exactly when its subset is larger. -/
theorem compositionAsSetEquiv_subset_iff {c d : CompositionAsSet n} :
    compositionAsSetEquiv n c ⊆ compositionAsSetEquiv n d ↔ c.boundaries ⊆ d.boundaries := by
  rw [← Finset.map_subset_map (f := shiftEmbedding n), map_shiftEmbedding_compositionAsSetEquiv,
    map_shiftEmbedding_compositionAsSetEquiv]
  refine ⟨fun h j hj => ?_, fun h => Finset.erase_subset_erase _ (Finset.erase_subset_erase _ h)⟩
  -- The boundaries `0` and `n` lie in every composition; the others are seen after erasing them.
  by_cases h₀ : j = 0
  · exact h₀ ▸ d.zero_mem
  by_cases hl : j = Fin.last n
  · exact hl ▸ d.getLast_mem
  exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
    (h (Finset.mem_erase.mpr ⟨hl, Finset.mem_erase.mpr ⟨h₀, hj⟩⟩)))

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
  have h0 : (0 : Fin (n + 1)) ≠ Fin.last n := by simp [Fin.ext_iff]; omega
  rw [← Finset.card_map (shiftEmbedding n), map_shiftEmbedding_compositionAsSetEquiv,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h0.symm, c.getLast_mem⟩),
    Finset.card_erase_of_mem c.zero_mem]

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
    have hi : (⟨i, by omega⟩ : Fin n) ≤ ⟨i + 1, by omega⟩ := Fin.mk_le_mk.mpr (Nat.le_succ _)
    have hlt := (c.index_lt_iff ⟨i, by omega⟩ (c.index ⟨i + 1, by omega⟩)).mp
      (Fin.lt_def.mp (lt_of_le_of_ne (c.index_mono hi) h))
    have := c.sizeUpTo_index_le ⟨i + 1, by omega⟩
    dsimp only at hlt this
    exact ⟨(c.index ⟨i + 1, by omega⟩).castSucc, by rw [Fin.val_castSucc]; omega⟩

/-- A statement about all pairs of adjacent positions `t` and `t + 1` of `Fin n` is a statement
about all `i : Fin (n - 1)`, read as the pair `i`, `i + 1`. -/
private theorem forall_adjacent_iff {p : Fin n → Fin n → Prop} :
    (∀ t t' : Fin n, (t' : ℕ) = t + 1 → p t t') ↔
      ∀ i : Fin (n - 1), p ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := by
  refine ⟨fun h i => h _ _ rfl, fun h t t' ht => ?_⟩
  obtain ⟨m, hm⟩ := t'
  obtain rfl : m = t + 1 := ht
  exact h ⟨t, by omega⟩

/-! ### Words with a given descent composition -/

variable (c : Composition n) {α : Type*} [LinearOrder α]

/-- A composition `c` of `n` is the **descent composition** of a word `w : Fin n → α` when `w`
strictly descends exactly between consecutive blocks of `c`: for consecutive positions `t` and
`t + 1`, `w (t + 1) < w t` holds exactly when `t` and `t + 1` lie in different blocks of `c`. Such
a word weakly increases within each block (`Composition.IsDescentComposition.le_of_index_eq`). -/
def IsDescentComposition (w : Fin n → α) : Prop :=
  ∀ t t' : Fin n, (t' : ℕ) = t + 1 → (w t' < w t ↔ c.index t ≠ c.index t')

instance : DecidablePred (c.IsDescentComposition (α := α)) := fun w =>
  inferInstanceAs <| Decidable <|
    ∀ t t' : Fin n, (t' : ℕ) = t + 1 → (w t' < w t ↔ c.index t ≠ c.index t')

/-- Unfolds `Composition.IsDescentComposition`. -/
theorem isDescentComposition_iff {w : Fin n → α} :
    c.IsDescentComposition w ↔
      ∀ t t' : Fin n, (t' : ℕ) = t + 1 → (w t' < w t ↔ c.index t ≠ c.index t') :=
  Iff.rfl

/-- A word has descent composition `c` exactly when it strictly descends from `i` to `i + 1` for
the `i` in the subset of `{0, …, n - 2}` attached to `c` by `compositionAsSetEquiv`, and only
there. -/
theorem isDescentComposition_iff_compositionAsSetEquiv {w : Fin n → α} :
    c.IsDescentComposition w ↔ ∀ i : Fin (n - 1),
      (w ⟨i + 1, by omega⟩ < w ⟨i, by omega⟩ ↔ i ∈ compositionAsSetEquiv n c.toCompositionAsSet) :=
  c.isDescentComposition_iff.trans <| forall_adjacent_iff.trans <| by
    simp only [c.mem_compositionAsSetEquiv_iff_index_ne]

/-- A word weakly increases between adjacent positions in the same block of `c` exactly when it
weakly increases from `i` to `i + 1` for every `i` outside the subset of `{0, …, n - 2}` attached
to `c` by `compositionAsSetEquiv`. -/
theorem forall_index_eq_imp_le_iff_compositionAsSetEquiv {w : Fin n → α} :
    (∀ t t' : Fin n, (t' : ℕ) = t + 1 → c.index t = c.index t' → w t ≤ w t') ↔
      ∀ i : Fin (n - 1), i ∉ compositionAsSetEquiv n c.toCompositionAsSet →
        w ⟨i, by omega⟩ ≤ w ⟨i + 1, by omega⟩ :=
  forall_adjacent_iff.trans <| by
    simp only [c.mem_compositionAsSetEquiv_iff_index_ne, not_not]

variable {c}

/-- A word with descent composition `c` weakly increases within each block of `c`. -/
theorem IsDescentComposition.le_of_index_eq {w : Fin n → α} (hw : c.IsDescentComposition w)
    {t₁ t₂ : Fin n} (h : t₁ ≤ t₂) (hi : c.index t₁ = c.index t₂) : w t₁ ≤ w t₂ := by
  rw [Fin.le_def] at h
  obtain ⟨d, hd⟩ : ∃ d, (t₂ : ℕ) = t₁ + d := ⟨t₂ - t₁, by omega⟩
  induction d generalizing t₂ with
  | zero => rw [Fin.ext (hd.trans (Nat.add_zero _))]
  | succ d ih =>
    let s : Fin n := ⟨t₁ + d, by omega⟩
    have hs₁ : t₁ ≤ s := Fin.le_def.mpr (Nat.le_add_right _ _)
    have hs₂ : s ≤ t₂ := Fin.le_def.mpr (by dsimp only [s]; omega)
    have his : c.index t₁ = c.index s :=
      le_antisymm (c.index_mono hs₁) (hi ▸ c.index_mono hs₂)
    exact (ih (by omega) his rfl).trans
      (not_lt.mp fun hlt => (hw s t₂ (by dsimp only [s]; omega)).mp hlt (his ▸ hi))

end Composition
