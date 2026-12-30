/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import TauCeti.Combinatorics.SimpleGraph.EndpointWalk
public import TauCeti.Order.DifferentialPoset.RankLevel

import TauCeti.Algebra.BigOperators.HermiteRecurrence
import TauCeti.Combinatorics.SimpleGraph.Hasse

/-!
# Hasse walks in a differential poset

A *Hasse walk* in a poset is a sequence of elements in which any two consecutive entries are
related by a cover, in either direction; it is a walk in the Hasse diagram `SimpleGraph.hasse`.
This file counts the Hasse walks which start at the least element `⊥` of an `r`-differential poset.
If `t` has rank `n`, then the number of walks of length `n + 2 j` from `⊥` to `t` is
`C(n + 2j, n) (2j - 1)‼ rʲ e(t)`, where `e(t)` is the number of saturated chains from `⊥` to `t`.
In particular, there are `(2j - 1)‼ rʲ` closed walks of length `2 j` at `⊥`.

One step of a walk is the sum `U + D` of the up and down operators, so the walks of length `ℓ` from
`⊥` are counted by the function `w ℓ = (U + D)^ℓ δ_⊥`. The commutation relation `D U = U D + r`
gives `D (w (ℓ + 1)) = r (ℓ + 1) w ℓ`, hence the recurrence `w (ℓ + 2) = U (w (ℓ + 1)) +
r (ℓ + 1) w ℓ`, whose solution is that of the Hermite polynomials.

## Main definitions

* `TauCeti.hasseWalkCount ℓ s t`: the number of Hasse walks of length `ℓ` from `s` to `t`.

## Main results

* `TauCeti.hasseWalkCount_eq_ncard`: `hasseWalkCount` in terms of the covering relation.
* `TauCeti.finite_endpointWalk_hasse`, `TauCeti.IsDifferential.finite_endpointWalk_hasse`: the
  Hasse walks counted by `hasseWalkCount ℓ s t` are finitely many.
* `TauCeti.hasseWalkCount_succ`: the walks of length `ℓ + 1` in terms of the operators `U` and `D`.
* `TauCeti.IsDifferential.downOp_hasseWalkCount_bot_succ`: `D (w (ℓ + 1)) = r (ℓ + 1) w ℓ`.
* `TauCeti.IsDifferential.hasseWalkCount_bot_eq_sum`: the number of Hasse walks of any length from
  `⊥` to any element, in terms of the numbers of saturated chains.
* `TauCeti.IsDifferential.hasseWalkCount_bot`: the number of Hasse walks of length `n + 2 j` from
  `⊥` to an element of rank `n`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Section 3.21, Theorem 3.21.7.
* R. P. Stanley, *Algebraic Combinatorics*, 2nd ed., Springer, 2018, Lemma 8.6 and Theorem 8.7.
-/

public section

open Finset
open scoped Nat

namespace TauCeti

variable {P : Type*}

section Preorder

variable [Preorder P] {ℓ : ℕ} {s t : P}

variable (ℓ s t) in
/-- The number of **Hasse walks** of length `ℓ` from `s` to `t`: the walks with `ℓ` steps from `s`
to `t` in the Hasse diagram of `P`. -/
noncomputable def hasseWalkCount : ℕ :=
  Nat.card ((SimpleGraph.hasse P).EndpointWalk s ℓ t)

variable (ℓ s t) in
/-- `hasseWalkCount ℓ s t` is the number of walks with `ℓ` steps from `s` to `t` in the Hasse
diagram. -/
theorem hasseWalkCount_def :
    hasseWalkCount ℓ s t = Nat.card ((SimpleGraph.hasse P).EndpointWalk s ℓ t) := (rfl)

variable (ℓ s t) in
/-- `hasseWalkCount ℓ s t` is the number of sequences `w 0, …, w ℓ` with `w 0 = s` and `w ℓ = t`
whose consecutive entries are related by a cover, in either direction. -/
theorem hasseWalkCount_eq_ncard : hasseWalkCount ℓ s t =
    {w : Fin (ℓ + 1) → P | w 0 = s ∧ w (Fin.last ℓ) = t ∧
      ∀ i : Fin ℓ, w i.castSucc ⋖ w i.succ ∨ w i.succ ⋖ w i.castSucc}.ncard := by
  rw [hasseWalkCount_def, ← Set.ncard_range_of_injective
    (DFunLike.coe_injective (F := (SimpleGraph.hasse P).EndpointWalk s ℓ t))]
  congr 1
  ext w
  simp only [Set.mem_range, Set.mem_ofPred_eq, ← SimpleGraph.hasse_adj]
  refine ⟨?_, fun ⟨h0, hl, hw⟩ ↦ ⟨⟨w, (SimpleGraph.isWalkFrom_iff w).2 ⟨h0, hw⟩, hl⟩, by simp⟩⟩
  rintro ⟨w, rfl⟩
  exact ⟨w.apply_zero, w.apply_last, ((SimpleGraph.isWalkFrom_iff _).1 w.isWalkFrom).2⟩

/-- The Hasse walks of length `0` from `s` are counted by the basis vector at `s`. -/
theorem hasseWalkCount_zero [DecidableEq P] (s : P) :
    hasseWalkCount 0 s = (Pi.single s 1 : P → ℕ) := by
  funext t
  rw [hasseWalkCount_def]
  obtain rfl | ht := eq_or_ne t s
  · rw [Pi.single_eq_same, Nat.card_unique]
  · have := SimpleGraph.EndpointWalk.isEmpty_zero_of_ne (G := SimpleGraph.hasse P) ht.symm
    rw [Pi.single_eq_of_ne ht, Nat.card_of_isEmpty]

/-- If every element has finitely many lower covers and finitely many upper covers, then there are
finitely many Hasse walks of length `ℓ` from `s` to `t`. Their number is `hasseWalkCount ℓ s t`. -/
theorem finite_endpointWalk_hasse (h₁ : ∀ t : P, {s | s ⋖ t}.Finite)
    (h₂ : ∀ t : P, {u | t ⋖ u}.Finite) (ℓ : ℕ) (s t : P) :
    Finite ((SimpleGraph.hasse P).EndpointWalk s ℓ t) := by
  classical
  let _ : (SimpleGraph.hasse P).LocallyFinite := fun t ↦
    (SimpleGraph.finite_neighborSet_hasse (h₁ t) (h₂ t)).fintype
  infer_instance

/-- The last step of a Hasse walk goes up or down: the Hasse walks of length `ℓ + 1` from `s` are
obtained from those of length `ℓ` by the sum of the up operator and the down operator. -/
theorem hasseWalkCount_succ (h₁ : ∀ t : P, {s | s ⋖ t}.Finite) (h₂ : ∀ t : P, {u | t ⋖ u}.Finite)
    (ℓ : ℕ) (s : P) :
    hasseWalkCount (ℓ + 1) s = upOp (hasseWalkCount ℓ s) + downOp (hasseWalkCount ℓ s) := by
  classical
  let _ : (SimpleGraph.hasse P).LocallyFinite := fun t ↦
    (SimpleGraph.finite_neighborSet_hasse (h₁ t) (h₂ t)).fintype
  funext t
  have hdisj : Disjoint {s | s ⋖ t} {u | t ⋖ u} :=
    Set.disjoint_left.2 fun _ hs hu ↦ hs.lt.not_gt hu.lt
  rw [Pi.add_apply, upOp_apply, downOp_apply, ← finsum_mem_union hdisj (h₁ t) (h₂ t),
    ← SimpleGraph.neighborSet_hasse, ← SimpleGraph.coe_neighborFinset, finsum_mem_coe_finset]
  simp only [hasseWalkCount_def, Nat.card_eq_fintype_card]
  exact SimpleGraph.card_endpointWalk_succ _ s ℓ t

end Preorder

namespace IsDifferential

variable [PartialOrder P] [OrderBot P] {n r : ℕ} {t : P}

/-- In a differential poset there are finitely many Hasse walks of length `ℓ` from `s` to `t`. -/
theorem finite_endpointWalk_hasse (hP : IsDifferential P r) (ℓ : ℕ) (s t : P) :
    Finite ((SimpleGraph.hasse P).EndpointWalk s ℓ t) :=
  TauCeti.finite_endpointWalk_hasse hP.finite_lowerCovers hP.finite_upperCovers ℓ s t

/-- The down operator lowers the length of the Hasse walks from `⊥`: in an `r`-differential poset,
the sum over the upper covers `u` of `t` of the numbers of Hasse walks of length `ℓ + 1` from `⊥`
to `u` is `r (ℓ + 1)` times the number of Hasse walks of length `ℓ` from `⊥` to `t`. -/
theorem downOp_hasseWalkCount_bot_succ (hP : IsDifferential P r) (ℓ : ℕ) :
    downOp (hasseWalkCount (ℓ + 1) (⊥ : P)) = (r * (ℓ + 1)) • hasseWalkCount ℓ (⊥ : P) := by
  classical
  refine hP.downOp_succ_of_succ_eq_upOp_add (E := downOp) (w := (hasseWalkCount · ⊥))
    (fun _ ↦ rfl) (downOp_smul hP.finite_upperCovers) ?_
    (hasseWalkCount_succ hP.finite_lowerCovers hP.finite_upperCovers · ⊥) ℓ
  rw [hasseWalkCount_zero, downOp_single_bot]

/-- In an `r`-differential poset, the number of Hasse walks of length `ℓ` from `⊥` to `t` is
`∑_{j ≤ ℓ / 2} C(ℓ, 2j) (2j - 1)‼ rʲ e`, where `e` is the number of saturated chains of length
`ℓ - 2 j` from `⊥` to `t`. At most one summand is nonzero, that for which `ℓ - 2 j` is the rank
of `t`. -/
theorem hasseWalkCount_bot_eq_sum (hP : IsDifferential P r) (ℓ : ℕ) (t : P) :
    hasseWalkCount ℓ ⊥ t = ∑ j ∈ range (ℓ / 2 + 1),
      ℓ.choose (2 * j) * (2 * j - 1)‼ * r ^ j * botChainCount (ℓ - 2 * j) t := by
  classical
  let φ : (P → ℕ) →+ (P → ℕ) := ⟨⟨upOp, upOp_zero⟩, upOp_add hP.finite_lowerCovers⟩
  have hφ_apply (f : P → ℕ) : φ f = upOp f := rfl
  have hφ (n : ℕ) : φ^[n] (hasseWalkCount 0 ⊥) = botChainCount n := by
    induction n with
    | zero => rw [Function.iterate_zero_apply, hasseWalkCount_zero, botChainCount_zero]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hφ_apply,
        botChainCount_succ hP.finite_lowerCovers]
  have h := eq_sum_choose_mul_doubleFactorial_smul_iterate φ r (hasseWalkCount · (⊥ : P))
    (by
      rw [hasseWalkCount_succ hP.finite_lowerCovers hP.finite_upperCovers, hasseWalkCount_zero,
        downOp_single_bot, add_zero, hφ_apply])
    (fun ℓ ↦ by
      rw [hasseWalkCount_succ hP.finite_lowerCovers hP.finite_upperCovers (ℓ + 1),
        hP.downOp_hasseWalkCount_bot_succ, hφ_apply]) ℓ
  simpa [hφ] using congrFun h t

/-- **Hasse walks from the bottom of a differential poset** (Stanley): in an `r`-differential
poset, the number of Hasse walks of length `n + 2 j` from `⊥` to an element `t` of rank `n` is
`C(n + 2j, n) (2j - 1)‼ rʲ` times the number of saturated chains from `⊥` to `t`. -/
theorem hasseWalkCount_bot (hP : IsDifferential P r) (ht : t ∈ rankLevel P n) (j : ℕ) :
    hasseWalkCount (n + 2 * j) ⊥ t =
      (n + 2 * j).choose n * (2 * j - 1)‼ * r ^ j * botChainCount n t := by
  rw [hP.hasseWalkCount_bot_eq_sum, sum_eq_single_of_mem j (mem_range.2 (by omega)),
    Nat.add_sub_cancel, Nat.choose_symm_add]
  intro i hi hij
  rw [mem_range] at hi
  rw [botChainCount_eq_zero fun h ↦ hij ?_, mul_zero]
  have := (hP.existsUnique_mem_rankLevel t).unique h ht
  omega

/-- In an `r`-differential poset there are `(2j - 1)‼ rʲ` closed Hasse walks of length `2 j` at the
least element. -/
theorem hasseWalkCount_bot_bot (hP : IsDifferential P r) (j : ℕ) :
    hasseWalkCount (2 * j) (⊥ : P) ⊥ = (2 * j - 1)‼ * r ^ j := by
  simpa using hP.hasseWalkCount_bot (mem_rankLevel_zero.2 rfl) j

end IsDifferential

end TauCeti
