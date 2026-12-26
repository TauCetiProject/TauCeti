/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Ramsey.Folkman
public import TauCeti.Combinatorics.Ramsey.Simultaneous

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Data.Finset.OrderedBlocks

/-!
# The finite unions theorem

Every colouring of the subsets of `Fin n`, for `n` large, has `m` nonempty ordered blocks all of
whose nonempty unions have one colour (Graham and Rothschild; Folkman, Rado and Sanders).

The proof follows Sanders: by the simultaneous Ramsey theorem there is `H` with `#H` the Folkman
number `F` on which the colour of a set of at most `F` elements depends only on its size. Folkman's
theorem for the induced colouring of sizes gives `y : Fin m → ℕ` with all nonempty subset sums of
one colour and `∑ i, y i ≤ F`; cutting `H` into ordered blocks of sizes `y 0, y 1, …`
(`Finset.exists_orderedBlocks_of_sum_le_card`) gives the blocks.

## Main definitions

* `TauCeti.IsFinUnionsBound m κ n`: every colouring of `Finset (Fin n)` by `κ` has `m` nonempty
  ordered blocks all of whose nonempty unions have one colour.

## Main results

* `TauCeti.IsFinUnionsBound.mono`: upward closure, restricting along `Fin.castLE`.
* `TauCeti.isFinUnionsBound_simultaneousRamseyBound`: the bound `B(F, F)` of the simultaneous
  Ramsey theorem, with `F = folkmanNumber m κ`.
* `TauCeti.exists_isFinUnionsBound`: the finite unions theorem.
* `TauCeti.isFinUnionsBound_zero`: with no blocks every `n` is a bound.
* Checks: `TauCeti.isFinUnionsBound_one`, `TauCeti.card_singleton_mod_two_ne_card_pair`.

## References

* D. Chua, *Part III — Ramsey Theory*, notes of lectures by B. P. Narayanan, University of
  Cambridge, Lent 2017, §3.
* J. H. Sanders, *A generalization of Schur's theorem*, excerpt from a 1968 Yale University Ph.D.
  dissertation, arXiv:1712.03620, Theorem 2.
-/

public section

open Finset

namespace TauCeti

variable {m n : ℕ} {κ : Type*}

/-- A length `n` is a finite unions bound for `m` blocks and colours `κ` if every colouring of the
subsets of `Fin n` has `m` nonempty blocks, each lying entirely below the next, all of whose
nonempty unions have one colour. -/
def IsFinUnionsBound (m : ℕ) (κ : Type*) (n : ℕ) : Prop :=
  ∀ χ : Finset (Fin n) → κ, ∃ D : Fin m → Finset (Fin n), (∀ j, (D j).Nonempty) ∧
    (∀ i j, i < j → ∀ a ∈ D i, ∀ b ∈ D j, a < b) ∧
    ∀ I J : Finset (Fin m), I.Nonempty → J.Nonempty → χ (I.biUnion D) = χ (J.biUnion D)

/-- The defining condition for a finite unions bound. -/
theorem isFinUnionsBound_iff : IsFinUnionsBound m κ n ↔
    ∀ χ : Finset (Fin n) → κ, ∃ D : Fin m → Finset (Fin n), (∀ j, (D j).Nonempty) ∧
      (∀ i j, i < j → ∀ a ∈ D i, ∀ b ∈ D j, a < b) ∧
      ∀ I J : Finset (Fin m), I.Nonempty → J.Nonempty → χ (I.biUnion D) = χ (J.biUnion D) :=
  Iff.rfl

/-- Lengthening the ground set preserves a finite unions bound: colour a subset of `Fin n` by the
colour of its image in `Fin n'`. -/
theorem IsFinUnionsBound.mono {n' : ℕ} (h : IsFinUnionsBound m κ n) (hn : n ≤ n') :
    IsFinUnionsBound m κ n' := fun χ ↦ by
  obtain ⟨D, hne, hord, hχ⟩ := h fun A ↦ χ (A.image (Fin.castLE hn))
  refine ⟨fun j ↦ (D j).image (Fin.castLE hn), fun j ↦ (hne j).image _,
    fun i j hij a ha b hb ↦ ?_, fun I J hI hJ ↦ ?_⟩
  · obtain ⟨a', ha', rfl⟩ := mem_image.1 ha
    obtain ⟨b', hb', rfl⟩ := mem_image.1 hb
    exact (Fin.castLE_lt_castLE_iff hn).2 (hord i j hij a' ha' b' hb')
  · simpa only [biUnion_image] using hχ I J hI hJ

/-- With no blocks there is nothing to colour, so every natural is a finite unions bound. -/
theorem isFinUnionsBound_zero (κ : Type*) (n : ℕ) : IsFinUnionsBound 0 κ n := fun _ ↦
  ⟨Fin.elim0, fun j ↦ j.elim0, fun i ↦ i.elim0, fun I _ hI _ ↦
    (hI.ne_empty (Subsingleton.elim I ∅)).elim⟩

/-- Check: one block. Any nonempty set is a block, so `n = 1` suffices. -/
theorem isFinUnionsBound_one (κ : Type*) : IsFinUnionsBound 1 κ 1 := fun χ ↦
  ⟨fun _ ↦ {0}, fun _ ↦ singleton_nonempty _,
    fun i j hij ↦ absurd hij (Subsingleton.elim i j).not_lt,
    fun I J hI hJ ↦ by rw [hI.eq_univ, hJ.eq_univ]⟩

/-- Check: the blocks cannot be required to be singletons. Colouring a set by the parity of its
size separates `{a}` from `{a, b}`. -/
theorem card_singleton_mod_two_ne_card_pair {a b : Fin n} (hab : a ≠ b) :
    #({a} : Finset (Fin n)) % 2 ≠ #({a, b} : Finset (Fin n)) % 2 := by
  simp [card_pair hab]

/-- **The finite unions theorem, with the bound of the simultaneous Ramsey theorem**:
`B(F, F)` is a finite unions bound for `F = folkmanNumber m κ`. -/
theorem isFinUnionsBound_simultaneousRamseyBound [Finite κ] (m : ℕ) :
    IsFinUnionsBound m κ
      (simultaneousRamseyBound (fun _ ↦ κ) (folkmanNumber m κ) (folkmanNumber m κ)) := by
  set F := folkmanNumber m κ
  intro χ
  -- On `H`, the colour of a set of at most `F` elements depends only on its size.
  obtain ⟨H, -, hH, hhom⟩ :=
    (univ : Finset (Fin _)).exists_simultaneous_ramsey_of_simultaneousRamseyBound_le
      (κ := fun _ ↦ κ) (k := F) (t := F) (by simp) fun _ ↦ χ
  -- The colour `ψ s` of the subsets of `H` of size `s`.
  let ψ (s : ℕ) : κ := χ (if h : s ≤ #H then (exists_subset_card_eq h).choose else ∅)
  have hψ {A : Finset (Fin _)} (hA : A ⊆ H) : χ A = ψ #A := by
    have h := card_le_card hA
    simp only [ψ, dite_eq_left h]
    have hB := (exists_subset_card_eq h).choose_spec
    exact hhom _ (h.trans_eq hH) A hA _ hB.1 rfl hB.2
  -- Folkman's theorem for `ψ` gives the sizes of the blocks.
  obtain ⟨y, -, hpos, hsum, hy⟩ :=
    isFolkmanBound_iff.1 ((isFolkmanBound_iff_folkmanNumber_le m F).2 le_rfl) ψ
  obtain ⟨D, hDH, hcard, hord⟩ := H.exists_orderedBlocks_of_sum_le_card y (hsum.trans_eq hH.symm)
  have hdisj : Pairwise (Function.onFun Disjoint D) := (pairwise_disjoint_on D).2 fun i j hij ↦
    disjoint_left.2 fun a ha hb ↦ (hord i j hij a ha a hb).false
  have hunion (I : Finset (Fin m)) : χ (I.biUnion D) = ψ (∑ i ∈ I, y i) := by
    rw [hψ (biUnion_subset.2 fun j _ ↦ hDH j), card_biUnion fun i _ j _ hij ↦ hdisj hij,
      sum_congr rfl fun j _ ↦ hcard j]
  refine ⟨D, fun j ↦ card_pos.1 ((hpos j).trans_eq (hcard j).symm), hord, fun I J hI hJ ↦ ?_⟩
  rw [hunion I, hunion J]
  exact hy I J hI hJ

/-- **The finite unions theorem**: for finitely many colours there is a finite unions bound. -/
theorem exists_isFinUnionsBound [Finite κ] (m : ℕ) : ∃ n, IsFinUnionsBound m κ n :=
  ⟨_, isFinUnionsBound_simultaneousRamseyBound m⟩

end TauCeti
