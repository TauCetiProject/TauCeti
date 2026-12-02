/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Data.Finset.Basic
import TauCeti.Analysis.Normed.Field.Basic
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Ultrametric norm stability for symmetric Euler factors

In an ultrametric normed division ring, if `‖a‖ = 1`, `‖a - b‖ < ‖b - 1‖`, and
`‖q - 1‖ < ‖b - 1‖`, then `b` and `q` automatically have norm `1`, and every symmetric Euler factor
`(1 - a * q ^ k) * (1 - a⁻¹ * q ^ k)` has norm `‖b - 1‖ ^ 2`
(`TauCeti.norm_one_sub_mul_zpow_mul_inv_eq`). Over an ultrametric normed field, any finite product
of such factors has norm `‖b - 1‖ ^ (2 * s.card)`
(`TauCeti.norm_prod_one_sub_mul_zpow_mul_inv_eq`).

## Main results

* `TauCeti.norm_one_sub_mul_zpow_mul_inv_eq`:
  `‖(1 - a * q ^ k) * (1 - a⁻¹ * q ^ k)‖ = ‖b - 1‖ ^ 2`.
* `TauCeti.norm_prod_one_sub_mul_zpow_mul_inv_eq`:
  `‖∏ i ∈ s, (1 - a * q ^ e i) * (1 - a⁻¹ * q ^ e i)‖ = ‖b - 1‖ ^ (2 * s.card)`.

## Provenance

Adapted from `New.Selmer.ellVal_one_sub_mul_one_sub_inv_le` and `New.Selmer.ellVal_eulerFactor_le`
in `src/New/Congruences/Selmer/StickelbergerLine.lean` of https://github.com/lsernau/grh-lean
(commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from `PadicAlgCl ℓ` to arbitrary ultrametric normed division rings and fields, dropping
the redundant `‖b‖ = 1` and `‖q‖ = 1` hypotheses, and upgraded from valuation inequalities to exact
norm equalities.
-/

public section

namespace TauCeti

/-- In an ultrametric normed division ring, if `‖a‖ = 1`, `‖a - b‖ < ‖b - 1‖`, and
`‖q - 1‖ < ‖b - 1‖`, then for every `k : ℤ` the symmetric Euler factor
`(1 - a * q ^ k) * (1 - a⁻¹ * q ^ k)` has norm `‖b - 1‖ ^ 2`. -/
theorem norm_one_sub_mul_zpow_mul_inv_eq {K : Type*} [NormedDivisionRing K] [IsUltrametricDist K]
    {a b q : K} (ha : ‖a‖ = 1) (hab : ‖a - b‖ < ‖b - 1‖) (hq : ‖q - 1‖ < ‖b - 1‖) (k : ℤ) :
    ‖(1 - a * q ^ k) * (1 - a⁻¹ * q ^ k)‖ = ‖b - 1‖ ^ 2 := by
  have hb : ‖b‖ = 1 := by
    by_contra hne
    have h1 : ‖b - 1‖ = max ‖b‖ 1 := by
      rw [sub_eq_add_neg]
      simpa using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := b) (y := -1) (by simpa)
    have h2 : ‖a - b‖ = max 1 ‖b‖ := by
      rw [sub_eq_add_neg]
      simpa [ha] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a) (y := -b)
        (by simpa [ha] using Ne.symm hne)
    exact hab.ne (h2.trans ((max_comm 1 ‖b‖).trans h1.symm))
  have hb_le : ‖b - 1‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    simpa [hb] using IsUltrametricDist.norm_add_le_max b (-1)
  have hq_norm : ‖q‖ = 1 :=
    norm_eq_one_of_norm_one_sub_lt_one ((norm_sub_rev _ _).trans_lt (hq.trans_le hb_le))
  have hqk : ‖q ^ k - 1‖ < ‖b - 1‖ :=
    (norm_zpow_sub_one_le_of_norm_eq_one hq_norm k).trans_lt hq
  have hb_inv : ‖b⁻¹ - 1‖ = ‖b - 1‖ := by
    simpa using norm_inv_sub_inv_of_norm_eq_one hb norm_one
  have hab_inv : ‖a⁻¹ - b⁻¹‖ < ‖b⁻¹ - 1‖ := by
    rwa [norm_inv_sub_inv_of_norm_eq_one ha hb, hb_inv]
  rw [norm_mul, norm_one_sub_mul_eq ha.le hab hqk,
    norm_one_sub_mul_eq (by simp [ha]) hab_inv (hb_inv.symm ▸ hqk), hb_inv, sq]

/-- Product form of `TauCeti.norm_one_sub_mul_zpow_mul_inv_eq`: in an ultrametric normed field, for
any finite family of integer exponents `e : ι → ℤ`, the product of symmetric Euler factors
`∏ i ∈ s, (1 - a * q ^ e i) * (1 - a⁻¹ * q ^ e i)` has norm `‖b - 1‖ ^ (2 * s.card)`. -/
theorem norm_prod_one_sub_mul_zpow_mul_inv_eq {ι K : Type*} [NormedField K] [IsUltrametricDist K]
    {a b q : K} (ha : ‖a‖ = 1) (hab : ‖a - b‖ < ‖b - 1‖) (hq : ‖q - 1‖ < ‖b - 1‖) (s : Finset ι)
    (e : ι → ℤ) :
    ‖∏ i ∈ s, (1 - a * q ^ e i) * (1 - a⁻¹ * q ^ e i)‖ = ‖b - 1‖ ^ (2 * s.card) := by
  rw [norm_prod, Finset.prod_congr rfl fun i _ ↦ norm_one_sub_mul_zpow_mul_inv_eq ha hab hq (e i)]
  rw [Finset.prod_const, ← pow_mul]

end TauCeti
