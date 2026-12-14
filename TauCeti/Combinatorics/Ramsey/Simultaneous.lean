/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Ramsey.Hypergraph

import Mathlib.Order.Hom.PowersetCard

/-!
# The simultaneous Ramsey theorem

Given, for each uniformity `j`, a colouring `χ j` of the finite subsets of a type `α` with
finitely many colours `κ j`, every large enough finite set `S` has a `t`-element subset `H` on
which, for every `j ≤ k`, all `j`-element subsets have the same colour under `χ j`. In other
words, on `H` the colour of a set of at most `k` elements depends only on its size. This is
Sanders' iterated Ramsey theorem; it is how colourings of sets are reduced to colourings of their
sizes, for instance when passing from Folkman's theorem on subset sums to the finite unions
theorem.

The size of `S` needed is bounded by `TauCeti.simultaneousRamseyBound κ k t`, defined by the
recursion `B(0, t) = t` and `B(k + 1, t) = B(k, max t R)`, where `R` is the hypergraph Ramsey
number of uniformity `k + 1` for the constant demand `t` in the colours `κ (k + 1)`. The proof is
an induction on `k`: a set homogeneous for the uniformities up to `k` and of size `max t R`
contains, by Ramsey's theorem, a `t`-element subset homogeneous for uniformity `k + 1` as well.

The ordered form colours increasing tuples, that is order embeddings `Fin j ↪o Fin B`, instead of
sets; an order embedding is determined by its image, so it follows by colouring each `j`-element
subset of `Fin B` through its increasing enumeration.

## Main results

* `TauCeti.simultaneousRamseyBound`: the recursive bound, with `TauCeti.le_simultaneousRamseyBound`.
* `Finset.exists_simultaneous_ramsey_of_simultaneousRamseyBound_le`: the simultaneous Ramsey
  theorem on any finite set of at least `simultaneousRamseyBound κ k t` elements.
* `Finset.exists_simultaneous_ramsey`: the same with an unspecified bound.
* `Fin.exists_orderEmbedding_simultaneous_ramsey`: the ordered form, for colourings of increasing
  tuples in `Fin B`.

## References

* J. H. Sanders, *A generalization of Schur's theorem*, excerpt from a 1968 Yale University Ph.D.
  dissertation, arXiv:1712.03620, Lemma 1.
-/

public section

open Finset

namespace TauCeti

/-- The bound in the simultaneous Ramsey theorem for `t`-element sets homogeneous for every
uniformity up to `k`, with colours `κ j` at uniformity `j`. It is defined by `B(0, t) = t` and
`B(k + 1, t) = B(k, max t R)`, where `R` is the hypergraph Ramsey number of uniformity `k + 1` for
the constant demand `t` in the colours `κ (k + 1)`. -/
noncomputable def simultaneousRamseyBound (κ : ℕ → Type*) : ℕ → ℕ → ℕ
  | 0, t => t
  | k + 1, t => simultaneousRamseyBound κ k
      (max t (hypergraphRamseyNumber (k + 1) fun _ : κ (k + 1) ↦ t))

variable {κ : ℕ → Type*}

/-- For `k = 0` only the empty set has to be homogeneous, and `t` elements suffice. -/
@[simp]
theorem simultaneousRamseyBound_zero (κ : ℕ → Type*) (t : ℕ) :
    simultaneousRamseyBound κ 0 t = t := by
  simp [simultaneousRamseyBound]

/-- The recursion for the simultaneous Ramsey bound. -/
theorem simultaneousRamseyBound_succ (κ : ℕ → Type*) (k t : ℕ) :
    simultaneousRamseyBound κ (k + 1) t = simultaneousRamseyBound κ k
      (max t (hypergraphRamseyNumber (k + 1) fun _ : κ (k + 1) ↦ t)) := by
  simp [simultaneousRamseyBound]

/-- The simultaneous Ramsey bound for `t`-element sets is at least `t`. -/
theorem le_simultaneousRamseyBound (κ : ℕ → Type*) (k t : ℕ) :
    t ≤ simultaneousRamseyBound κ k t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih => exact (le_max_left _ _).trans ((simultaneousRamseyBound_succ κ k t) ▸ ih _)

/-- **The simultaneous Ramsey theorem.** If `S` has at least `simultaneousRamseyBound κ k t`
elements, then for every family of colourings `χ j` of the finite subsets of `α` with finitely
many colours `κ j`, some `t`-element subset `H ⊆ S` has, for every `j ≤ k`, all its `j`-element
subsets of the same colour under `χ j`. -/
theorem _root_.Finset.exists_simultaneous_ramsey_of_simultaneousRamseyBound_le {α : Type*}
    [∀ j, Finite (κ j)] {k t : ℕ} (S : Finset α) (hS : simultaneousRamseyBound κ k t ≤ #S)
    (χ : (j : ℕ) → Finset α → κ j) :
    ∃ H ⊆ S, #H = t ∧ ∀ j ≤ k, ∀ A ⊆ H, ∀ D ⊆ H, #A = j → #D = j → χ j A = χ j D := by
  induction k generalizing t with
  | zero =>
    -- Only the empty set has `0` elements.
    obtain ⟨H, hHS, hH⟩ := exists_subset_card_eq ((simultaneousRamseyBound_zero κ t) ▸ hS)
    refine ⟨H, hHS, hH, fun j hj A _ D _ hA hD ↦ ?_⟩
    obtain rfl : j = 0 := Nat.le_zero.1 hj
    rw [card_eq_zero.1 hA, card_eq_zero.1 hD]
  | succ k ih =>
    -- Make the uniformities up to `k` homogeneous on a set `H₀` of size `max t R`, then find a
    -- `t`-element subset of `H₀` homogeneous for uniformity `k + 1` by Ramsey's theorem.
    rw [simultaneousRamseyBound_succ] at hS
    obtain ⟨H₀, hH₀S, hH₀, h₀⟩ := ih hS
    obtain ⟨c, H, hHH₀, hH, hc⟩ :=
      H₀.exists_monochromatic_subset_of_hypergraphRamseyNumber_le (f := fun _ : κ (k + 1) ↦ t)
        (hH₀ ▸ le_max_right _ _) (χ (k + 1))
    refine ⟨H, hHH₀.trans hH₀S, hH, fun j hj A hA D hD hAj hDj ↦ ?_⟩
    obtain hj | rfl := Nat.lt_or_eq_of_le hj
    · exact h₀ j (Nat.lt_succ_iff.1 hj) A (hA.trans hHH₀) D (hD.trans hHH₀) hAj hDj
    · exact (hc A hA hAj).trans (hc D hD hDj).symm

/-- **The simultaneous Ramsey theorem** (Sanders' iterated Ramsey theorem): for all `k` and `t`
and finitely many colours `κ j` at each uniformity `j`, there is `B` such that for every finite
set `S` with at least `B` elements and every family of colourings `χ j` of the finite sets, some
`t`-element subset `H ⊆ S` has, for every `j ≤ k`, all its `j`-element subsets of the same colour
under `χ j`. The bound
`simultaneousRamseyBound κ k t` works, by
`Finset.exists_simultaneous_ramsey_of_simultaneousRamseyBound_le`. -/
theorem _root_.Finset.exists_simultaneous_ramsey (k t : ℕ) (κ : ℕ → Type*)
    [∀ j, Finite (κ j)] :
    ∃ B : ℕ, ∀ {α : Type*} (S : Finset α), B ≤ #S → ∀ χ : (j : ℕ) → Finset α → κ j,
      ∃ H ⊆ S, #H = t ∧ ∀ j ≤ k, ∀ A ⊆ H, ∀ D ⊆ H, #A = j → #D = j → χ j A = χ j D :=
  ⟨simultaneousRamseyBound κ k t, fun S hS χ ↦
    S.exists_simultaneous_ramsey_of_simultaneousRamseyBound_le hS χ⟩

open Set.powersetCard (ofCard ofCard_coe ofFinEmbEquiv mem_ofFinEmbEquiv_iff_mem_range) in
/-- **The ordered simultaneous Ramsey theorem.** For all `k` and `t` and finitely many colours
`κ j` at each length `j`, there is `B ≥ t` such that for every family of colourings `χ j` of the
increasing `j`-tuples in `Fin B` (the order embeddings `Fin j ↪o Fin B`) some increasing `t`-tuple
`e` has, for every `j ≤ k`, all increasing `j`-tuples of its entries of the same colour. -/
theorem _root_.Fin.exists_orderEmbedding_simultaneous_ramsey (k t : ℕ) (κ : ℕ → Type*)
    [∀ j, Finite (κ j)] :
    ∃ B : ℕ, t ≤ B ∧ ∀ χ : (j : ℕ) → (Fin j ↪o Fin B) → κ j, ∃ e : Fin t ↪o Fin B,
      ∀ j ≤ k, ∀ s s' : Fin j ↪o Fin t, χ j (s.trans e) = χ j (s'.trans e) := by
  -- Colour a `j`-element subset of `Fin B` by the colour of its increasing enumeration, and the
  -- other subsets by `none`.
  let B := simultaneousRamseyBound (fun j ↦ Option (κ j)) k t
  refine ⟨B, le_simultaneousRamseyBound _ k t, fun χ ↦ ?_⟩
  let χ' (j : ℕ) (A : Finset (Fin B)) : Option (κ j) :=
    if h : #A = j then some (χ j (ofFinEmbEquiv.symm (ofCard h))) else none
  obtain ⟨H, -, hH, hχ'⟩ :=
    (univ : Finset (Fin B)).exists_simultaneous_ramsey_of_simultaneousRamseyBound_le (k := k)
      (t := t) (by simp [B]) χ'
  refine ⟨H.orderEmbOfFin hH, fun j hj s s' ↦ Option.some_injective _ ?_⟩
  -- The image of an increasing tuple of entries of `e` is a `j`-element subset of `H` with
  -- that tuple as its increasing enumeration.
  have key (u : Fin j ↪o Fin t) :
      ∃ A ⊆ H, #A = j ∧ χ' j A = some (χ j (u.trans (H.orderEmbOfFin hH))) := by
    let A := ofFinEmbEquiv (u.trans (H.orderEmbOfFin hH))
    refine ⟨A.val, fun x hx ↦ ?_, A.prop, ?_⟩
    · obtain ⟨i, rfl⟩ :=
        (mem_ofFinEmbEquiv_iff_mem_range _ x).1 (Set.powersetCard.mem_coe_iff.1 hx)
      exact orderEmbOfFin_mem H hH (u i)
    · simp [χ', A, ofCard_coe]
  obtain ⟨A, hAH, hA, hχA⟩ := key s
  obtain ⟨D, hDH, hD, hχD⟩ := key s'
  rw [← hχA, ← hχD]
  exact hχ' j hj A hAH D hDH hA hD

end TauCeti
