/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Finset.OrderedProd
public import TauCeti.Combinatorics.Ramsey.Deuber
public import TauCeti.Combinatorics.Ramsey.Simultaneous

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Data.Finset.OrderedBlocks

/-!
# The finite unions theorem and products of ordered blocks

Finite sets `D₀, …, D_{m-1}` of natural numbers are *ordered blocks* when each is nonempty and
every element of `Dᵢ` is less than every element of `Dⱼ` for `i < j`. The finite unions theorem
says that for finitely many colours and every `m` there is `n` such that every colouring of the
subsets of `{0, …, n - 1}` has ordered blocks `D₀, …, D_{m-1}` all of whose nonempty unions have
one colour (`TauCeti.IsFinUnionsBound m κ n`).

Colouring a set `A` of positions by the colour of the ordered product of `a i` over `i ∈ A` turns
this into a theorem about an arbitrary sequence `a₀, …, a_{n-1}` in an arbitrary monoid: there are
ordered blocks whose products `b j` have all their nonempty ordered subproducts in one colour.

The proof makes the colour of a set depend only on its size, as in Sanders' proof of the finite
sums theorem. By the simultaneous Ramsey theorem there is a set `H` of `n` positions on which the
colour of a subset depends only on its number of elements. For the resulting colouring of sizes,
take sizes `s₀, …, s_{m-1} ≥ 1` with `∑ i, s i ≤ n` all of whose nonempty subset sums have one
colour, and cut `H` into consecutive blocks of these sizes. Such sizes are the generators of a
monochromatic `(m, 1, 1)`-set, so Deuber's theorem provides them.

## Main definitions

* `TauCeti.IsFinUnionsBound m κ n`: every colouring of the subsets of `Fin n` in colours `κ` has
  `m` ordered blocks all of whose nonempty unions have one colour.

## Main results

* `TauCeti.IsFinUnionsBound.mono`: the property is upward closed in `n`.
* `TauCeti.isFinUnionsBound_simultaneousRamseyBound`: if every colouring of the positive integers
  has `m` positive integers with sum at most `n` and with all nonempty subset sums of one colour,
  then `simultaneousRamseyBound (fun _ ↦ κ) n n` is a finite unions bound.
* `TauCeti.IsMPCBound.isFinUnionsBound`: the same for an `(m, 1, 1)` bound `n`.
* `TauCeti.exists_isFinUnionsBound`: **the finite unions theorem**.
* `TauCeti.exists_orderedProd_blocks_mono`, `TauCeti.exists_orderedSum_blocks_mono`: products and
  sums of ordered blocks of a sequence in an arbitrary monoid.
* `TauCeti.exists_finsetProd_blocks_mono`, `TauCeti.exists_finsetSum_blocks_mono`: the commutative
  forms.

## References

* J. H. Sanders, *A generalization of Schur's theorem*, excerpt from a 1968 Yale University Ph.D.
  dissertation, arXiv:1712.03620, Theorem 2.
-/

public section

open Finset

namespace TauCeti

/-- A number `n` is a finite unions bound for `m` blocks and colours `κ` if every colouring of the
subsets of `Fin n` has `m` nonempty sets, each lying entirely before the next, all of whose nonempty
unions have one colour. -/
def IsFinUnionsBound (m : ℕ) (κ : Type*) (n : ℕ) : Prop :=
  ∀ χ : Finset (Fin n) → κ, ∃ D : Fin m → Finset (Fin n), (∀ j, (D j).Nonempty) ∧
    (∀ i j, i < j → ∀ a ∈ D i, ∀ b ∈ D j, a < b) ∧
    ∀ I J : Finset (Fin m), I.Nonempty → J.Nonempty → χ (I.biUnion D) = χ (J.biUnion D)

variable {m n n' : ℕ} {κ : Type*}

/-- The defining condition for a finite unions bound. -/
theorem isFinUnionsBound_iff : IsFinUnionsBound m κ n ↔
    ∀ χ : Finset (Fin n) → κ, ∃ D : Fin m → Finset (Fin n), (∀ j, (D j).Nonempty) ∧
      (∀ i j, i < j → ∀ a ∈ D i, ∀ b ∈ D j, a < b) ∧
      ∀ I J : Finset (Fin m), I.Nonempty → J.Nonempty → χ (I.biUnion D) = χ (J.biUnion D) :=
  Iff.rfl

/-- Enlarging the ground set preserves a finite unions bound. -/
theorem IsFinUnionsBound.mono (h : IsFinUnionsBound m κ n) (hn : n ≤ n') :
    IsFinUnionsBound m κ n' := by
  refine isFinUnionsBound_iff.2 fun χ ↦ ?_
  obtain ⟨D, hne, hlt, hχ⟩ := isFinUnionsBound_iff.1 h fun A ↦ χ (A.map (Fin.castLEEmb hn))
  refine ⟨fun j ↦ (D j).map (Fin.castLEEmb hn), fun j ↦ (hne j).map, fun i j hij a ha b hb ↦ ?_,
    fun I J hI hJ ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_map.1 ha
    obtain ⟨y, hy, rfl⟩ := mem_map.1 hb
    exact (Fin.castLEOrderEmb hn).strictMono (hlt i j hij x hx y hy)
  · simpa only [map_eq_image, biUnion_image] using hχ I J hI hJ

/-- With no blocks every `n` is a finite unions bound. -/
theorem isFinUnionsBound_zero (κ : Type*) (n : ℕ) : IsFinUnionsBound 0 κ n :=
  isFinUnionsBound_iff.2 fun _ ↦ ⟨Fin.elim0, fun j ↦ j.elim0, fun i ↦ i.elim0,
    fun I _ hI ↦ (hI.ne_empty (Subsingleton.elim I ∅)).elim⟩

/-- For one block a one-element ground set suffices. -/
theorem isFinUnionsBound_one (κ : Type*) : IsFinUnionsBound 1 κ 1 :=
  isFinUnionsBound_iff.2 fun _ ↦ ⟨fun _ ↦ univ, fun _ ↦ univ_nonempty,
    fun i j hij ↦ (hij.ne (Subsingleton.elim i j)).elim, fun I J hI hJ ↦ by
      rw [hI.eq_univ, hJ.eq_univ]⟩

/-- For at least one colour, `m` ordered blocks need a ground set of at least `m` elements. -/
theorem IsFinUnionsBound.le [Nonempty κ] (h : IsFinUnionsBound m κ n) : m ≤ n := by
  obtain ⟨D, hne, hlt, -⟩ := isFinUnionsBound_iff.1 h fun _ ↦ Classical.arbitrary κ
  choose a ha using hne
  simpa using Fintype.card_le_of_injective a
    (StrictMono.injective fun i j hij ↦ hlt i j hij _ (ha i) _ (ha j))

/-- Two or more blocks in the finite unions theorem cannot all be required to be singletons:
colouring a set by the parity of its size separates `{a}` from `{a, b}`. -/
theorem exists_coloring_forall_singleton_ne_pair (α : Type*) [DecidableEq α] :
    ∃ χ : Finset α → Fin 2, ∀ a b, a ≠ b → χ {a} ≠ χ {a, b} :=
  ⟨fun A ↦ Fin.ofNat 2 #A, fun a b hab ↦ by simp [card_pair hab]⟩

/-- **From sums to unions.** Suppose that every colouring of the positive integers has positive
integers `s₀, …, s_{m-1}` with sum at most `n` all of whose nonempty subset sums have one colour.
Then the simultaneous Ramsey bound for `n`-element sets homogeneous for all uniformities up to `n`
is a finite unions bound for `m` blocks. -/
theorem isFinUnionsBound_simultaneousRamseyBound [Finite κ]
    (h : ∀ χ : ℕ → κ, ∃ s : Fin m → ℕ, (∀ i, 0 < s i) ∧ ∑ i, s i ≤ n ∧
      ∀ I J : Finset (Fin m), I.Nonempty → J.Nonempty → χ (∑ i ∈ I, s i) = χ (∑ i ∈ J, s i)) :
    IsFinUnionsBound m κ (simultaneousRamseyBound (fun _ ↦ κ) n n) := by
  refine isFinUnionsBound_iff.2 fun χ ↦ ?_
  -- A set `H` of `n` positions on which the colour of a subset depends only on its size.
  obtain ⟨H, -, hH, hχ⟩ := (univ : Finset (Fin (simultaneousRamseyBound (fun _ ↦ κ) n n)))
    |>.exists_simultaneous_ramsey_of_simultaneousRamseyBound_le (k := n) (t := n) (by simp)
      fun _ ↦ χ
  -- The colour of a size `j ≤ n` is the colour of any `j`-element subset of `H`.
  have hex (j : ℕ) : ∃ A ⊆ H, j ≤ n → #A = j := by
    by_cases hj : j ≤ n
    · obtain ⟨A, hAH, hA⟩ := exists_subset_card_eq (hj.trans_eq hH.symm)
      exact ⟨A, hAH, fun _ ↦ hA⟩
    · exact ⟨∅, empty_subset H, fun hj' ↦ (hj hj').elim⟩
  choose A hAH hA using hex
  obtain ⟨s, hs0, hsn, hs⟩ := h fun j ↦ χ (A j)
  -- Cut `H` into ordered blocks of the sizes `s i`.
  obtain ⟨D, hDH, hD, hlt⟩ := H.exists_orderedBlocks_card_eq s (hsn.trans_eq hH.symm)
  have hdisj : Pairwise (Function.onFun Disjoint D) := fun i j hij ↦ disjoint_left.2 fun a hi hj ↦
    hij.lt_or_gt.elim (fun h ↦ (hlt i j h a hi a hj).false) fun h ↦ (hlt j i h a hj a hi).false
  have hcolour (I : Finset (Fin m)) : χ (I.biUnion D) = χ (A (∑ i ∈ I, s i)) := by
    have hle : ∑ i ∈ I, s i ≤ n := (sum_le_sum_of_subset (subset_univ I)).trans hsn
    refine hχ _ hle _ (biUnion_subset.2 fun i _ ↦ hDH i) _ (hAH _) ?_ (hA _ hle)
    rw [card_biUnion fun i _ j _ hij ↦ hdisj hij, sum_congr rfl fun i _ ↦ hD i]
  refine ⟨D, fun j ↦ card_pos.1 ((hs0 j).trans_eq (hD j).symm), hlt, fun I J hI hJ ↦ ?_⟩
  rw [hcolour, hcolour, hs I J hI hJ]

/-- An `(m, 1, 1)` bound `n` gives a finite unions bound for `m` blocks: the generators of an
`(m, 1, 1)`-set in `[1, n]` have their nonempty subset sums in the set. -/
theorem IsMPCBound.isFinUnionsBound [Finite κ] (h : IsMPCBound m 1 1 κ n) :
    IsFinUnionsBound m κ (simultaneousRamseyBound (fun _ ↦ κ) n n) := by
  refine isFinUnionsBound_simultaneousRamseyBound fun χ ↦ ?_
  obtain ⟨x, hx, hχ⟩ := isMPCBound_iff.1 h χ
  have hx0 (i : Fin m) : 0 < x i := (one_le_and_le_of_forall_mem_mpcSet hx i).2.1
  have hmem (I : Finset (Fin m)) (hI : I.Nonempty) : ∑ i ∈ I, x i ∈ mpcSet 1 1 x :=
    mpcRow_subset_mpcSet x _ (finsetSum_mem_mpcRow le_rfl x I hI)
  lift x to Fin m → ℕ using fun i ↦ (hx0 i).le
  refine ⟨x, fun i ↦ Int.natCast_pos.1 (hx0 i), ?_, fun I J hI hJ ↦ ?_⟩
  · rcases (univ : Finset (Fin m)).eq_empty_or_nonempty with h0 | h0
    · simp [h0]
    · simpa only [← Nat.cast_sum, Nat.cast_le] using (hx _ (hmem _ h0)).2
  · simpa only [← Nat.cast_sum, Int.toNat_natCast] using hχ _ (hmem I hI) _ (hmem J hJ)

/-- **The finite unions theorem.** For finitely many colours and every `m` there is `n` such that
every colouring of the subsets of `Fin n` has `m` nonempty sets, each lying entirely before the
next, all of whose nonempty unions have one colour. -/
theorem exists_isFinUnionsBound [Finite κ] (m : ℕ) : ∃ n, IsFinUnionsBound m κ n :=
  let ⟨_, hn⟩ := exists_isMPCBound (κ := κ) le_rfl m 1
  ⟨_, hn.isFinUnionsBound⟩

/-- **Products of ordered blocks.** If `n` is a finite unions bound for `m` blocks, then every
sequence `a` of length `n` in a monoid and every colouring of the monoid have ordered blocks `D j`
of positions such that all ordered products of the block products `orderedProd a (D j)` over
nonempty sets of indices have one colour. -/
@[to_additive /-- **Sums of ordered blocks.** If `n` is a finite unions bound for `m` blocks, then
every sequence `a` of length `n` in an additive monoid and every colouring of the monoid have
ordered blocks `D j` of positions such that all ordered sums of the block sums `orderedSum a (D j)`
over nonempty sets of indices have one colour. -/]
theorem exists_orderedProd_blocks_mono (hn : IsFinUnionsBound m κ n) {M : Type*} [Monoid M]
    (a : Fin n → M) (χ : M → κ) :
    ∃ D : Fin m → Finset (Fin n), (∀ j, (D j).Nonempty) ∧
      (∀ i j, i < j → ∀ x ∈ D i, ∀ y ∈ D j, x < y) ∧
      ∀ I J : Finset (Fin m), I.Nonempty → J.Nonempty →
        χ (orderedProd (fun j ↦ orderedProd a (D j)) I) =
          χ (orderedProd (fun j ↦ orderedProd a (D j)) J) := by
  obtain ⟨D, hne, hlt, hχ⟩ := isFinUnionsBound_iff.1 hn fun A ↦ χ (orderedProd a A)
  refine ⟨D, hne, hlt, fun I J hI hJ ↦ ?_⟩
  rw [← orderedProd_biUnion a I fun i _ j _ ↦ hlt i j,
    ← orderedProd_biUnion a J fun i _ j _ ↦ hlt i j]
  exact hχ I J hI hJ

/-- **Products of ordered blocks in a commutative monoid.** If `n` is a finite unions bound for `m`
blocks, then every sequence `a` of length `n` and every colouring of the monoid have ordered blocks
`D j` of positions such that all products of the block products `∏ i ∈ D j, a i` over nonempty sets
of indices have one colour. -/
@[to_additive /-- **Sums of ordered blocks in a commutative additive monoid.** If `n` is a finite
unions bound for `m` blocks, then every sequence `a` of length `n` and every colouring of the monoid
have ordered blocks `D j` of positions such that all sums of the block sums `∑ i ∈ D j, a i` over
nonempty sets of indices have one colour. -/]
theorem exists_finsetProd_blocks_mono (hn : IsFinUnionsBound m κ n) {M : Type*} [CommMonoid M]
    (a : Fin n → M) (χ : M → κ) :
    ∃ D : Fin m → Finset (Fin n), (∀ j, (D j).Nonempty) ∧
      (∀ i j, i < j → ∀ x ∈ D i, ∀ y ∈ D j, x < y) ∧
      ∀ I J : Finset (Fin m), I.Nonempty → J.Nonempty →
        χ (∏ j ∈ I, ∏ i ∈ D j, a i) = χ (∏ j ∈ J, ∏ i ∈ D j, a i) := by
  simpa only [orderedProd_eq_prod] using exists_orderedProd_blocks_mono hn a χ

end TauCeti
