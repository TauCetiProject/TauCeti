/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# Inner distributions of subsets of an association scheme

The inner distribution counts ordered pairs by relation class, normalized by the size of the
subset. The quadratic form of a class adjacency matrix on the subset's characteristic vector
recovers the unnormalized count. These are the counting identities in the proof of Delsarte's
inequalities (Brouwer and Haemers, *Spectra of Graphs*, Theorem 11.3.1).
-/

public section

noncomputable section

open Finset Matrix

namespace TauCeti

variable {X : Type*} {d : ℕ}

/-- The number of ordered pairs in the subset in class `i`, divided by the subset size.
For the empty set this is zero. -/
def innerDistribution (rel : X → X → Fin (d + 1)) (Y : Finset X) (i : Fin (d + 1)) : ℝ :=
  (#{p ∈ Y ×ˢ Y | rel p.1 p.2 = i} : ℝ) / #Y

/-- Each entry of the inner distribution is the corresponding pair count divided by the
subset size. -/
theorem innerDistribution_def (rel : X → X → Fin (d + 1)) (Y : Finset X) (i : Fin (d + 1)) :
    innerDistribution rel Y i = (#{p ∈ Y ×ˢ Y | rel p.1 p.2 = i} : ℝ) / #Y :=
  (rfl)

@[simp]
theorem innerDistribution_empty (rel : X → X → Fin (d + 1)) (i : Fin (d + 1)) :
    innerDistribution rel ∅ i = 0 := by
  simp [innerDistribution_def]

theorem innerDistribution_nonneg (rel : X → X → Fin (d + 1)) (Y : Finset X) (i : Fin (d + 1)) :
    0 ≤ innerDistribution rel Y i := by
  rw [innerDistribution_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Multiplying by the subset size recovers the pair count, including for the empty subset. -/
theorem card_mul_innerDistribution (rel : X → X → Fin (d + 1)) (Y : Finset X)
    (i : Fin (d + 1)) :
    (#Y : ℝ) * innerDistribution rel Y i = (#{p ∈ Y ×ˢ Y | rel p.1 p.2 = i} : ℝ) := by
  obtain rfl | hY := Y.eq_empty_or_nonempty
  · simp
  · rw [innerDistribution_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hY.card_ne_zero)]

/-- An entry of the inner distribution vanishes exactly when no pair of points of the subset lies
in its class, including for the empty subset. -/
theorem innerDistribution_eq_zero_iff {rel : X → X → Fin (d + 1)} {Y : Finset X}
    {i : Fin (d + 1)} : innerDistribution rel Y i = 0 ↔ ∀ x ∈ Y, ∀ y ∈ Y, rel x y ≠ i := by
  obtain rfl | hY := Y.eq_empty_or_nonempty
  · simp
  · rw [innerDistribution_def, div_eq_zero_iff, or_iff_left (Nat.cast_ne_zero.2 hY.card_ne_zero),
      Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    exact ⟨fun h x hx y hy ↦ h (mk_mem_product hx hy),
      fun h p hp ↦ h p.1 (mem_product.1 hp).1 p.2 (mem_product.1 hp).2⟩

/-- The entries of the inner distribution sum to the subset size because every ordered pair
belongs to exactly one class. -/
@[simp]
theorem sum_innerDistribution (rel : X → X → Fin (d + 1)) (Y : Finset X) :
    ∑ i, innerDistribution rel Y i = #Y := by
  have h := sum_card_fiberwise_eq_card_filter (Y ×ˢ Y) univ
    (fun p : X × X ↦ rel p.1 p.2)
  simp only [mem_univ, filter_true, card_product] at h
  simp only [innerDistribution_def]
  rw [← sum_div, ← Nat.cast_sum, h, Nat.cast_mul, mul_self_div_self]

/-- In an association scheme the diagonal is class zero, so a nonempty subset has inner
distribution one at zero. -/
theorem IsAssocScheme.innerDistribution_zero [Fintype X] {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {Y : Finset X} (hY : Y.Nonempty) :
    innerDistribution rel Y 0 = 1 := by
  classical
  have hdiag : ((Y ×ˢ Y).filter fun p ↦ rel p.1 p.2 = 0) = Y.diag := by
    rw [Finset.diag_eq_filter]
    ext p
    simp only [mem_filter, h.rel_eq_zero_iff]
  rw [innerDistribution_def, hdiag, diag_card, div_self (Nat.cast_ne_zero.mpr hY.card_ne_zero)]

/-- The class adjacency quadratic form on the characteristic vector is the subset size
times the corresponding entry of the inner distribution. -/
theorem dotProduct_adjMat_mulVec_indicator [Fintype X] [DecidableEq X]
    (rel : X → X → Fin (d + 1)) (Y : Finset X) (i : Fin (d + 1)) :
    (fun x ↦ if x ∈ Y then (1 : ℝ) else 0) ⬝ᵥ
        (adjMat rel i *ᵥ (fun x ↦ if x ∈ Y then 1 else 0)) =
      (#Y : ℝ) * innerDistribution rel Y i := by
  rw [card_mul_innerDistribution, dot_mulVec_eq_sum_sum, sum_comm, ← Fintype.sum_prod_type']
  have h (p : X × X) :
      (if p.1 ∈ Y then 1 else 0) * adjMat rel i p.1 p.2 * (if p.2 ∈ Y then 1 else 0) =
        if p ∈ (Y ×ˢ Y).filter (fun p ↦ rel p.1 p.2 = i) then 1 else 0 := by
    simp only [adjMat_apply, ite_zero_mul_ite_zero, mul_one, mem_filter, mem_product,
      and_right_comm]
  simp_rw [h, sum_boole]
  rw [filter_mem_eq_of_subset (subset_univ _)]

end TauCeti
