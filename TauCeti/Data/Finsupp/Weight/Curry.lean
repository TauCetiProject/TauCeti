/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Weight

/-!
# Weights of finitely supported double families

A finitely supported double family `d : α →₀ β →₀ R` can be weighted by weights `w` on `α` and `u`
on `β`, and the total `∑ a, ∑ b, d a b * u b * w a` can be summed in either order
(`Finsupp.sum_weight_mul_eq_weight_mapRange`).
-/

public section

namespace Finsupp

/-- **Exchanging the order of summation in a weighted double family**: summing the `u`-weights of
the rows `d a`, each multiplied by `w a`, gives the `u`-weight of the family of the `w`-weights of
the columns of `d`. -/
theorem sum_weight_mul_eq_weight_mapRange {α β R : Type*} [CommSemiring R] (u : β → R) (w : α → R)
    (d : α →₀ β →₀ R) :
    d.sum (fun a e ↦ weight u e * w a) =
      weight u ((Finsupp.domCongr (Equiv.prodComm α β) d.uncurry).curry.mapRange (weight w)
        (map_zero _)) := by
  rw [weight_apply, sum_mapRange_index (by simp)]
  simp only [weight_apply, sum_mul, smul_eq_mul]
  rw [sum_curry_index _ (fun i a k ↦ k * w a * u i),
    ← sum_uncurry_index' _ (fun a i k ↦ k * u i * w a), Finsupp.domCongr_apply,
    equivMapDomain_eq_mapDomain, sum_mapDomain_index_inj (Equiv.injective _)]
  exact sum_congr fun p _ ↦ mul_right_comm _ _ _

end Finsupp
