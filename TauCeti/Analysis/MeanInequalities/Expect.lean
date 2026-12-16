/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Hölder's inequality for finite averages

The normalized form of finite Hölder's inequality compares moments on a finite probability
space without cardinality factors. It applies, in particular, to averages over sign cubes.
-/

public section

open Finset
open scoped BigOperators

namespace Real

/-- Hölder's inequality for the uniform average over a finite set. The empty set is allowed. -/
theorem expect_mul_le_rpow_mul_rpow {ι : Type*} (s : Finset ι) {p q : ℝ}
    (hpq : p.HolderConjugate q) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    (𝔼 i ∈ s, f i * g i) ≤ (𝔼 i ∈ s, f i ^ p) ^ (1 / p) *
      (𝔼 i ∈ s, g i ^ q) ^ (1 / q) := by
  by_cases hs : s.Nonempty
  · have hN : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
    have hpow : (s.card : ℝ) ^ (1 / p) * (s.card : ℝ) ^ (1 / q) = s.card := by
      rw [← Real.rpow_add hN, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
    simp only [expect_eq_sum_div_card, Real.div_rpow
      (sum_nonneg fun i hi ↦ Real.rpow_nonneg (hf i hi) _) hN.le,
      Real.div_rpow (sum_nonneg fun i hi ↦ Real.rpow_nonneg (hg i hi) _) hN.le,
      div_mul_div_comm, hpow]
    exact div_le_div_of_nonneg_right (inner_le_Lp_mul_Lq_of_nonneg s hpq hf hg) hN.le
  · simp [not_nonempty_iff_eq_empty.mp hs, hpq.pos.ne', hpq.symm.pos.ne']

end Real
