/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Finsupp.Lex
import TauCeti.Data.Finsupp.Weight

/-!
# Lacunary weights and tail-sum injectivity of `Finsupp.weight`

Building on `Finsupp.weight_lt_weight_of_toLex_lt` in `TauCeti.Data.Finsupp.Weight`, this file
proves that `D`-lacunary sequences (`D * y j < y i` for `i < j`) induce injective weights on every
fixed-degree slice `{α : ι →₀ ℕ | α.degree = d}` with `d ≤ D`, together with the division and
tail-sum criteria.

## Main results

* `Finsupp.injOn_weight_of_lacunary`: if `D * y j < y i` for `i < j`, then `Finsupp.weight y` is
  injective on `{α | α.degree = d}` for every `d ≤ D`.
* `Finsupp.injOn_weight_of_lt_div`: division form (`y j < y i / D` for `i < j`).
* `Finsupp.injOn_weight_tailSum_of_mul_sum_lt`: tail-sum criterion on `Fin N`.

## Provenance

Adapted and generalized from `New.hasNoSmallRelations_of_lacunary` in
`src/Lib/GaloisRep/WeightCongruence.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `cf8d57980d503952316f62ee86a46790e7d60e8c`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace Finsupp

section Lacunary

variable {ι : Type*} [LinearOrder ι]

/-- If `D * y j < y i` for `i < j`, then `Finsupp.weight y` is injective on `{α | α.degree = d}`
for every `d ≤ D`. -/
theorem injOn_weight_of_lacunary {y : ι → ℕ} {D d : ℕ} (hd : d ≤ D)
    (h_gap : ∀ ⦃i j : ι⦄, i < j → D * y j < y i) :
    Set.InjOn (weight y) {α : ι →₀ ℕ | α.degree = d} := by
  intro α hα β hβ heq
  rw [Set.mem_ofPred_eq] at hα hβ
  have hcast (γ : ι →₀ ℕ) : weight (fun i ↦ (y i : ℤ)) γ = (weight y γ : ℤ) := by
    simp only [weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul]
  have hgapZ : ∀ i j : ι, i < j → (D : ℤ) * (y j : ℤ) < (y i : ℤ) :=
    fun i j hij ↦ by exact_mod_cast h_gap hij
  rcases lt_trichotomy (toLex α) (toLex β) with hlt | hEq | hgt
  · exfalso
    have hlt' := weight_lt_weight_of_toLex_lt (fun i ↦ Int.natCast_nonneg (y i)) hgapZ
      (hα.trans hβ.symm) (hβ ▸ hd) hlt
    rw [hcast, hcast, heq] at hlt'
    exact lt_irrefl _ hlt'
  · exact toLex.injective hEq
  · exfalso
    have hgt' := weight_lt_weight_of_toLex_lt (fun i ↦ Int.natCast_nonneg (y i)) hgapZ
      (hβ.trans hα.symm) (hα ▸ hd) hgt
    rw [hcast, hcast, heq] at hgt'
    exact lt_irrefl _ hgt'

/-- Division form: if `y j < y i / D` for `i < j`, then `Finsupp.weight y` is injective on
`{α | α.degree = d}` for `d ≤ D`. -/
theorem injOn_weight_of_lt_div {y : ι → ℕ} {D d : ℕ} (hd : d ≤ D)
    (h_gap : ∀ ⦃i j : ι⦄, i < j → y j < y i / D) :
    Set.InjOn (weight y) {α : ι →₀ ℕ | α.degree = d} :=
  injOn_weight_of_lacunary hd fun i j hij ↦ by
    rcases Nat.eq_zero_or_pos D with rfl | hD
    · exact absurd (h_gap hij) (by simp)
    · have hle := (Nat.mul_le_mul_left D (Nat.succ_le_of_lt (h_gap hij))).trans (Nat.mul_div_le _ _)
      rw [Nat.mul_succ] at hle
      omega

end Lacunary

/-- Tail-sum criterion: if `D * ∑ h ∈ Finset.Ioo j N, f h < f j` for `0 < j < N`, then the tail
sums `j ↦ ∑ h ∈ Finset.Ioo j N, f h` on `Fin N` are injective on `{α | α.degree = d}` for
`d ≤ D`. -/
theorem injOn_weight_tailSum_of_mul_sum_lt {N D d : ℕ} {f : ℕ → ℕ} (hd : d ≤ D)
    (hf : ∀ j : Fin N, 0 < (j : ℕ) → D * ∑ h ∈ Finset.Ioo (j : ℕ) N, f h < f j) :
    Set.InjOn (weight fun j : Fin N ↦ ∑ h ∈ Finset.Ioo (j : ℕ) N, f h)
      {α : Fin N →₀ ℕ | α.degree = d} :=
  injOn_weight_of_lacunary hd fun i j hij ↦ (hf j ((Nat.zero_le (i : ℕ)).trans_lt hij)).trans_le
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_Ioo.mpr ⟨Fin.lt_def.mp hij, j.isLt⟩))

end Finsupp
