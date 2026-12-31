/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Ramification
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Squares
import TauCeti.RingTheory.Valuation.Basic

/-!
# Integers and their square roots at the places above `2`

Let `B` be a Dedekind domain with fraction field `L`, and `w` a prime of `B` above the prime `2` of
`ℤ`. An integer that is `1` modulo `8` is a square in the completion `L_w`, and a square root in `L`
of an odd integer is `1` modulo `w`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.isSquare_intCast_adicCompletion_of_emod_eight_eq_one`: an
  integer that is `1` modulo `8` is a square in `L_w`.
* `IsDedekindDomain.HeightOneSpectrum.valuation_sub_one_lt_one_of_sq_eq_intCast`: if `x ^ 2` is an
  odd integer, then `x - 1` has valuation less than one at `w`.
-/

public section

namespace IsDedekindDomain.HeightOneSpectrum

variable {B L : Type*} [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L]
  [IsFractionRing B L] (w : HeightOneSpectrum B) [w.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})]

/-- An integer that is `1` modulo `8` is a square in the completion at a place above `2`. -/
theorem isSquare_intCast_adicCompletion_of_emod_eight_eq_one {b : ℤ} (hb : b % 8 = 1) :
    IsSquare (b : w.adicCompletion L) := by
  have : w.asIdeal.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}) := by simpa
  obtain ⟨k, rfl⟩ : ∃ k, b = 8 * k + 1 := ⟨b / 8, by omega⟩
  rw [← map_intCast (algebraMap L (w.adicCompletion L))]
  have h : ((8 * k + 1 : ℤ) : L) - 1 = 4 * (2 * (k : L)) := by
    push_cast
    ring
  by_cases h4 : (4 : L) = 0
  · rw [h4, zero_mul, sub_eq_zero] at h
    simp [h]
  refine w.isSquare_algebraMap_adicCompletion_of_valuation_sub_one_lt ?_
  rw [h, map_mul, map_mul]
  exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr h4))
    (mul_lt_one_of_lt_of_le (w.valuation_natCast_lt_one (p := 2))
      ((w.valuation L).map_intCast_le_one k))

/-- A square root `x` of an odd integer is `1` modulo a place above `2`, since `(x - 1) ^ 2` is a
multiple of `2` in `ℤ[x]`. -/
theorem valuation_sub_one_lt_one_of_sq_eq_intCast {a : ℤ} (ha : Odd a) {x : L} (hx : x ^ 2 = a) :
    w.valuation L (x - 1) < 1 := by
  have : w.asIdeal.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}) := by simpa
  have hx1 : w.valuation L x ≤ 1 := by
    refine (pow_le_one_iff_of_nonneg zero_le two_ne_zero).mp ?_
    rw [← map_pow, hx]
    exact (w.valuation L).map_intCast_le_one a
  obtain ⟨j, hj⟩ := ha
  refine (pow_lt_one_iff_of_nonneg zero_le two_ne_zero).mp ?_
  rw [← map_pow, show (x - 1) ^ 2 = 2 * ((j + 1 : ℤ) - x) by
    rw [hj] at hx; push_cast at hx ⊢; linear_combination hx, map_mul]
  exact mul_lt_one_of_lt_of_le (w.valuation_natCast_lt_one (p := 2)) ((w.valuation L).map_sub_le
    ((w.valuation L).map_intCast_le_one _) hx1)

end IsDedekindDomain.HeightOneSpectrum
