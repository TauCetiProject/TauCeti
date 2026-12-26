/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Data.Fintype.Pi
public import TauCeti.Data.SignType.Specializes

/-!
# Alternating counts of sign vectors

The sign vectors `r : ι → SignType` that a fixed sign vector `p` specializes
(`TauCeti.SignSpecializes p r`: they agree with `p` at its nonzero coordinates), counted with the
sign `(-1)` to the number of zero coordinates of `r`, add up to `1`: the sum is a product with one
factor `-1 + 1 + 1 = 1` for each zero coordinate of `p`.

A sum `∑ i, r i * a i` weighted by a sign vector `r` only sees the coordinates in the support of
`r`.

## Main results

* `TauCeti.sum_signSpecializes_neg_one_pow_card_filter_eq_zero_eq_one`: the alternating count is
  `1`.
* `TauCeti.sum_coe_mul_eq_sum_signSupport`: a sum weighted by a sign vector is a sum over its
  support.
-/

public section

open Finset

namespace TauCeti

/-- The sign vectors `r` that `p` specializes, obtained from `p` by replacing some zero coordinates
by `±1`, satisfy `∑ (-1) ^ #{i | r i = 0} = 1`: the sum is a product with one factor `-1 + 1 + 1`
for each zero coordinate of `p`. -/
theorem sum_signSpecializes_neg_one_pow_card_filter_eq_zero_eq_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] (p : ι → SignType) :
    ∑ r : ι → SignType with SignSpecializes p r, (-1 : ℤ) ^ #{i | r i = 0} = 1 := by
  have hset : ({r | SignSpecializes p r} : Finset (ι → SignType)) =
      Fintype.piFinset fun i ↦ if p i = 0 then univ else {p i} := by
    ext r
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, signSpecializes_iff]
    refine forall_congr' fun i ↦ ?_
    split_ifs with h <;> simp [h, eq_comm]
  have hpow : ∀ r : ι → SignType,
      (-1 : ℤ) ^ #{i | r i = 0} = ∏ i, if r i = 0 then -1 else 1 := fun r ↦ by
    rw [prod_ite, prod_const_one, mul_one, prod_const]
  simp_rw [hset, hpow]
  rw [← prod_univ_sum (fun i ↦ if p i = 0 then univ else {p i})
    fun _ a ↦ if a = 0 then (-1 : ℤ) else 1]
  refine prod_eq_one fun i _ ↦ ?_
  split_ifs with h
  · decide
  · simp [h]

/-- A sum weighted by a sign vector `r` is the sum over the support of `r`. -/
theorem sum_coe_mul_eq_sum_signSupport {ι R : Type*} [Fintype ι] [NonAssocRing R]
    (r : ι → SignType) (a : ι → R) :
    ∑ i, (r i : R) * a i = ∑ i ∈ signSupport r, (r i : R) * a i := by
  have hr : signSupport r = ({i | r i ≠ 0} : Finset ι) := by ext; simp
  rw [hr, sum_filter_of_ne]
  exact fun i _ h h0 ↦ h (by simp [h0])

end TauCeti
