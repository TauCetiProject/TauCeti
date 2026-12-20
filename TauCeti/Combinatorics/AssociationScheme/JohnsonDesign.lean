/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SetFamily.InclusionMatrix
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import TauCeti.Data.Set.PowersetCard

/-!
# Uniform containment counts in the Johnson scheme

This proves the counting step of `isDesign_johnson_iff` in
`DelsarteTheoryOfCodesAndDesigns/README.md`, §3.1. Double counting incident pairs determines
the common count of sampled blocks through a `t`-set. Consequently the sample sums agree with
the ambient sums scaled by the sample density on the entire span of the inclusion rows.
-/

public section

open Finset

namespace Set.powersetCard

variable {α : Type*} [Fintype α] [DecidableEq α] {t k : ℕ}

/-- The number of ambient `k`-sets containing a given `t`-set. -/
theorem card_filter_subset_val (htk : t ≤ k) (T : powersetCard α t) :
    #{B : powersetCard α k | T.val ⊆ B.val} = (Fintype.card α - t).choose (k - t) := by
  rw [card_filter_val k (T.val ⊆ ·),
    card_filter_powersetCard_subset T.val Finset.univ k (Finset.subset_univ _)
      (by rwa [card_eq T]), card_univ, card_eq T]

/-- If every `t`-set lies in `c` sampled blocks, then `c` is the ambient count times the
sample density, with denominators cleared. -/
theorem mul_choose_eq_of_card_filter_subset_eq (htk : t ≤ k) (hk : k ≤ Fintype.card α)
    {Y : Finset (powersetCard α k)} {c : ℕ}
    (h : ∀ T : powersetCard α t, #{B ∈ Y | T.val ⊆ B.val} = c) :
    c * (Fintype.card α).choose k = #Y * (Fintype.card α - t).choose (k - t) := by
  have hpairs : (Fintype.card α).choose t * c = #Y * k.choose t := by
    rw [← fintypeCard t, ← card_univ]
    refine card_mul_eq_card_mul (fun (T : powersetCard α t) (B : powersetCard α k) =>
      T.val ⊆ B.val) (fun T _ => h T) ?_
    intro B _
    have heq : ((Finset.univ : Finset α).powersetCard t).filter (· ⊆ B.val) =
        B.val.powersetCard t := by
      ext S
      simp only [mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, and_comm]
    rw [bipartiteBelow, card_filter_val t (· ⊆ B.val), heq, card_powersetCard, card_eq B]
  apply mul_left_cancel₀ (Nat.choose_ne_zero_iff.mpr (htk.trans hk))
  rw [← mul_assoc, hpairs, mul_assoc, mul_comm (k.choose t), Nat.choose_mul htk,
    mul_left_comm #Y]

/-- Uniform containment counts are equivalent to the sample density sum identity on the
real span of the inclusion rows of all `t`-sets. This includes the empty sample. -/
theorem card_filter_subset_eq_iff_sum_eq_mul_sum (htk : t ≤ k) (hk : k ≤ Fintype.card α)
    (Y : Finset (powersetCard α k)) :
    (∀ T U : powersetCard α t, #{B ∈ Y | T.val ⊆ B.val} = #{B ∈ Y | U.val ⊆ B.val}) ↔
      ∀ f ∈ Submodule.span ℝ (Set.range fun T : powersetCard α t => T.val.containsVec k),
        ∑ B ∈ Y, f B = (#Y : ℝ) / Fintype.card (powersetCard α k) * ∑ B, f B := by
  constructor
  · intro h f hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨T, rfl⟩ := hg
      have hc := mul_choose_eq_of_card_filter_subset_eq htk hk (Y := Y) (fun U => h U T)
      have hne : ((Fintype.card α).choose k : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_ne_zero_iff.mpr hk)
      simp only [containsVec_apply, sum_boole, card_filter_subset_val htk, fintypeCard]
      rw [div_mul_eq_mul_div, eq_div_iff hne]
      exact_mod_cast hc
    | zero => simp
    | add f g _ _ hf hg =>
      simp only [Pi.add_apply, sum_add_distrib, hf, hg, mul_add]
    | smul a f _ hf =>
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hf]
      rw [mul_left_comm a]
  · intro h T U
    have hrow (S : powersetCard α t) := h (S.val.containsVec k)
      (Submodule.subset_span ⟨S, rfl⟩)
    simp only [containsVec_apply, sum_boole, card_filter_subset_val htk] at hrow
    exact_mod_cast (hrow T).trans (hrow U).symm

end Set.powersetCard
