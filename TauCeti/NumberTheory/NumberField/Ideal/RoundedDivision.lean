/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.RingTheory.FractionalIdeal.Norm
public import TauCeti.NumberTheory.NumberField.ResidueDegree
import TauCeti.NumberTheory.NumberField.Ideal.RamifiedLogWeight
import TauCeti.RingTheory.FractionalIdeal.Norm
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Ring

/-!
# Rounding divisibility gains into a fractional ideal

Given real targets `t v` at the prime ideals `v` of a finite set `S`, the rounded division ideal
`roundedDivisionIdeal S t` is the product of the reciprocal prime-ideal powers `v ^ (-⌊t v⌋)`.
Dividing a lattice by the integral powers `v ^ ⌊t v⌋` amounts to multiplying it by this
fractional ideal. In the divided-source slope comparison for theta chains, `t v` is the
ramification index of `v` times a gain expressed in rational-prime units.

The shift computed from the logarithmic norm of this fractional ideal is smaller than the
unrounded shift. Its error costs at most twice `log p` per rational prime `p`, even when multiple
places above `p` contribute. This is the rounding term in the divided-source slope comparison.
The rational scalar analogue is `Finset.log_inverseGainFactor_sub_mem_Icc`.
-/

public section

open Finset IsDedekindDomain NumberField
open scoped nonZeroDivisors

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K]

/-- The rounded division ideal `∏ v ∈ S, v ^ (-⌊t v⌋)` of real targets `t` on a finite set `S`
of prime ideals. Multiplying a lattice by it divides the lattice by `v ^ ⌊t v⌋` at each `v`. -/
noncomputable def roundedDivisionIdeal (S : Finset (HeightOneSpectrum (𝓞 K)))
    (t : HeightOneSpectrum (𝓞 K) → ℝ) : FractionalIdeal (𝓞 K)⁰ K :=
  ∏ v ∈ S, (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ (-⌊t v⌋)

/-- Unfold `roundedDivisionIdeal` into its defining product. -/
theorem roundedDivisionIdeal_eq_prod (S : Finset (HeightOneSpectrum (𝓞 K)))
    (t : HeightOneSpectrum (𝓞 K) → ℝ) :
    roundedDivisionIdeal S t = ∏ v ∈ S, (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ (-⌊t v⌋) := by
  rw [roundedDivisionIdeal]

/-- The logarithmic norm of the rounded division ideal is minus the floor-weighted sum of the
logarithmic norms of the prime ideals. -/
theorem log_absNorm_roundedDivisionIdeal (S : Finset (HeightOneSpectrum (𝓞 K)))
    (t : HeightOneSpectrum (𝓞 K) → ℝ) :
    Real.log (FractionalIdeal.absNorm (roundedDivisionIdeal S t) : ℝ) =
      -∑ v ∈ S, (⌊t v⌋ : ℝ) * Real.log v.asIdeal.absNorm := by
  rw [roundedDivisionIdeal_eq_prod, FractionalIdeal.log_absNorm_prod_zpow, ← sum_neg_distrib]
  · simp only [Int.cast_neg, neg_mul, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]
  · intro v _ _
    simpa using v.ne_bot

/-- The unrounded degree-normalized shift `∑ v ∈ S, (2 log(N v) / [K : ℚ]) * t v` exceeds the
shift `-2 log N(I) / [K : ℚ]` of the rounded division ideal `I` by the sum of weighted fractional
parts. The weight is `2 log(N v) / [K : ℚ]`, in the convention that uses twice the normalized
slope. The targets `t v` may have either sign. -/
theorem sum_add_log_absNorm_roundedDivisionIdeal_eq_sum_fract
    (S : Finset (HeightOneSpectrum (𝓞 K))) (t : HeightOneSpectrum (𝓞 K) → ℝ) :
    (∑ v ∈ S, (2 * Real.log v.asIdeal.absNorm / Module.finrank ℚ K) * t v) +
      2 * Real.log (FractionalIdeal.absNorm (roundedDivisionIdeal S t) : ℝ) /
        Module.finrank ℚ K =
      ∑ v ∈ S, (2 * Real.log v.asIdeal.absNorm / Module.finrank ℚ K) * Int.fract (t v) := by
  rw [log_absNorm_roundedDivisionIdeal, mul_neg, neg_div, ← sub_eq_add_neg, mul_sum, sum_div,
    ← sum_sub_distrib]
  exact sum_congr rfl fun v _ ↦ by rw [Int.fract]; ring

open scoped Classical in
/-- The excess of the unrounded shift over the shift of the rounded division ideal lies between
`0` and twice the Chebyshev mass up to `X` plus twice the log mass of a finite set `E` of
exceptions. Only prime ideals in `S` whose rational prime exceeds `X` need to be covered by `E`.
No disjointness between the small primes and `E` is required. -/
theorem sum_add_log_absNorm_roundedDivisionIdeal_mem_Icc
    (S : Finset (HeightOneSpectrum (𝓞 K))) (t : HeightOneSpectrum (𝓞 K) → ℝ) {X : ℝ}
    (E : Finset ℕ) (hE : ∀ v ∈ S, X < (rationalPrimeBelow v : ℝ) → rationalPrimeBelow v ∈ E) :
    (∑ v ∈ S, (2 * Real.log v.asIdeal.absNorm / Module.finrank ℚ K) * t v) +
      2 * Real.log (FractionalIdeal.absNorm (roundedDivisionIdeal S t) : ℝ) /
        Module.finrank ℚ K ∈
        Set.Icc 0 (2 * (Chebyshev.theta X + ∑ p ∈ E, Real.log p)) := by
  rw [sum_add_log_absNorm_roundedDivisionIdeal_eq_sum_fract S t]
  let d := (Module.finrank ℚ K : ℝ)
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
