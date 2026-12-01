/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import TauCeti.NumberTheory.NumberField.Ideal.LogNorm
public import TauCeti.NumberTheory.NumberField.ResidueDegree
import TauCeti.NumberTheory.NumberField.Ideal.RamifiedLogWeight
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Ring

/-!
# Rounding divisibility gains into a fractional ideal

At each prime ideal `v`, a real gain expressed in rational-prime units must be multiplied by the
ramification index before rounding down. Dividing a lattice by the resulting integral powers
amounts to multiplying it by the product of the reciprocal prime-ideal powers. The shift computed
from the logarithmic norm of this fractional ideal is smaller than the unrounded shift. Its
error costs at most twice `log p` per rational prime `p`, even when multiple places above `p`
contribute. This is the rounding term in the divided-source slope comparison for theta chains.
The rational scalar analogue is `Finset.log_inverseGainFactor_sub_mem_Icc`.
-/

public section

open Finset IsDedekindDomain NumberField
open scoped nonZeroDivisors

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K]

/-- The error in the degree-normalized logarithmic shift of a division ideal is the sum of
weighted fractional parts. The weight is `2 log(N v) / [K : ℚ]`, in the convention that uses
twice the normalized slope. Gains and losses can both occur: the local gains need not be
nonnegative. -/
theorem roundedDivisionIdeal_shift_sub_eq_sum_fract (S : Finset (HeightOneSpectrum (𝓞 K)))
    (gain : HeightOneSpectrum (𝓞 K) → ℝ) :
    let t := fun v : HeightOneSpectrum (𝓞 K) ↦ (v.asIdeal.ramificationIdx ℤ : ℝ) * gain v
    let I := ∏ v ∈ S, (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ (-⌊t v⌋)
    let d := (Module.finrank ℚ K : ℝ)
    (∑ v ∈ S, (2 * Real.log v.asIdeal.absNorm / d) * t v) -
      (-2 * Real.log (FractionalIdeal.absNorm I : ℝ) / d) =
        ∑ v ∈ S, (2 * Real.log v.asIdeal.absNorm / d) * Int.fract (t v) := by
  intro t I d
  have hI : Real.log (FractionalIdeal.absNorm I : ℝ) =
      ∑ v ∈ S, -(⌊t v⌋ : ℝ) * Real.log v.asIdeal.absNorm := by
    dsimp only [I]
    rw [FractionalIdeal.log_absNorm_prod_zpow]
    · simp only [Int.cast_neg, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]
    · intro v _ _
      simpa using v.ne_bot
  rw [hI, mul_sum, sum_div, ← sum_sub_distrib]
  exact sum_congr rfl fun v _ ↦ by rw [Int.fract]; ring

open scoped Classical in
/-- Bound the error of the rounded division ideal by twice the Chebyshev mass up to `X` plus
twice the log mass of a finite set `E` of exceptions. Only prime ideals in the product whose
rational prime exceeds `X` need to be covered by `E`. No disjointness between the small primes
and `E` is required. -/
theorem roundedDivisionIdeal_shift_sub_mem_Icc (S : Finset (HeightOneSpectrum (𝓞 K)))
    (gain : HeightOneSpectrum (𝓞 K) → ℝ) {X : ℝ} (E : Finset ℕ)
    (hE : ∀ v ∈ S, X < (rationalPrimeBelow v : ℝ) → rationalPrimeBelow v ∈ E) :
    let t := fun v : HeightOneSpectrum (𝓞 K) ↦ (v.asIdeal.ramificationIdx ℤ : ℝ) * gain v
    let I := ∏ v ∈ S, (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ (-⌊t v⌋)
    let d := (Module.finrank ℚ K : ℝ)
    ((∑ v ∈ S, (2 * Real.log v.asIdeal.absNorm / d) * t v) -
      (-2 * Real.log (FractionalIdeal.absNorm I : ℝ) / d)) ∈
        Set.Icc 0 (2 * (Chebyshev.theta X + ∑ p ∈ E, Real.log p)) := by
  intro t I d
  rw [roundedDivisionIdeal_shift_sub_eq_sum_fract S gain]
  let P := S.image rationalPrimeBelow
  let Q := Nat.primesLE ⌊X⌋₊
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hcover : P ⊆ Q ∪ E := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
    by_cases h : (rationalPrimeBelow v : ℝ) ≤ X
    · exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨Nat.le_floor h, prime_rationalPrimeBelow v⟩)
    · exact mem_union_right _ (hE v hv (lt_of_not_ge h))
  have hprime : ∑ p ∈ P, Real.log p ≤ Chebyshev.theta X + ∑ p ∈ E, Real.log p := by
    rw [Chebyshev.theta_eq_sum_primesLE, ← sum_union_inter]
    exact (sum_le_sum_of_subset_of_nonneg hcover (fun p _ _ ↦ Real.log_natCast_nonneg p)).trans
      (le_add_of_nonneg_right (sum_nonneg fun p _ ↦ Real.log_natCast_nonneg p))
  refine ⟨sum_nonneg (fun v _ ↦ by positivity [Int.fract_nonneg (t v)]), ?_⟩
  calc
    _ ≤ ∑ v ∈ S, 2 * Real.log v.asIdeal.absNorm / d := by
      refine sum_le_sum fun v _ ↦ ?_
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (Int.fract_lt_one (t v)).le
        (by positivity : 0 ≤ 2 * Real.log v.asIdeal.absNorm / d)
    _ ≤ 2 * (∑ p ∈ P, Real.log p) := by
      rw [← sum_div, ← mul_sum, div_le_iff₀ hd]
      calc
        _ ≤ 2 * (d * ∑ p ∈ P, Real.log p) := by
          exact mul_le_mul_of_nonneg_left
            (sum_log_absNorm_le_finrank_mul_sum_log_rationalPrimeBelow S) (by norm_num)
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprime (by norm_num)

end TauCeti
