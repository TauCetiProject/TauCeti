/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.PiTopology
import TauCeti.Topology.Algebra.InfiniteSum.Sigma

/-!
# The ramified Frobenius coupling expansion

Write `Y = ∑ⱼ X^(p^j)`. The square of `Y` counts each pair of distinct Frobenius indices twice,
and each diagonal pair once. Subtracting half of `X²` modifies only the pair `(0, 0)`. At a
ramified prime this gives the couplings of the reduced exponent of a CM theta function, indexed
by the gap and the smaller of the two Frobenius indices.

The expansion generalizes `New.coeff_primePowerSeries_univ_sq` and
`New.hasSum_primePowerSeries_univ_sq_sub` in `grh/src/Lib/General/Algebra/SeriesCongruences.lean`.
The ramified exponent is the one in `New.CMLattice.exists_exponentSeries_tsum_of_ramified` in
`grh/src/New/Derivatives/FormalGroup/Exponent.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).
-/

public section

open Filter Finset PowerSeries
open scoped PowerSeries.WithPiTopology Topology

namespace TauCeti

/-- The ordered-pair expansion of the lacunary square, before grouping the two orders of
an off-diagonal pair. -/
private theorem hasSum_pow_add_pow_of_hasSum {R : Type*} [Semiring R] [TopologicalSpace R]
    [IsTopologicalSemiring R] {p : ℕ} (hp : 1 < p) {Y : R⟦X⟧}
    (hY : HasSum (fun j : ℕ ↦ (X : R⟦X⟧) ^ p ^ j) Y) :
    HasSum (fun ij : ℕ × ℕ ↦ (X : R⟦X⟧) ^ (p ^ ij.1 + p ^ ij.2)) (Y * Y) := by
  let f (ij : ℕ × ℕ) : R⟦X⟧ := X ^ (p ^ ij.1 + p ^ ij.2)
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  let square (k : ℕ) := range k ×ˢ range k
  have hsize : Tendsto (card : Finset (ℕ × ℕ) → ℕ)
      (SummationFilter.unconditional (ℕ × ℕ)).filter atTop := by
    simpa only [SummationFilter.unconditional_filter] using tendsto_card_atTop_atTop
  have hpartial := (hY.tendsto_sum_nat.mul hY.tendsto_sum_nat).comp hsize
  have hcoeff := ((PowerSeries.WithPiTopology.continuous_coeff R n).tendsto _).comp hpartial
  -- Compare the partial sum on `s` to the square with side length `s.card`.
  refine hcoeff.congr' ?_
  have hlarge : ∀ᶠ s in (SummationFilter.unconditional (ℕ × ℕ)).filter, square n ⊆ s := by
    simpa only [SummationFilter.unconditional_filter] using eventually_ge_atTop (square n)
  filter_upwards [hlarge, hsize.eventually (eventually_ge_atTop n)] with s hs hcard
  simp only [Function.comp_apply, sum_mul_sum, ← pow_add]
  rw [← sum_product (f := f), map_sum]
  -- In degree `n`, both finite sums have stabilized on the square of side `n`.
  have hzero (ij : ℕ × ℕ) (hij : ij ∉ square n) : coeff n (f ij) = 0 := by
    have h₁ : ij.1 < p ^ ij.1 := Nat.lt_pow_self hp
    have h₂ : ij.2 < p ^ ij.2 := Nat.lt_pow_self hp
    simp only [square, mem_product, mem_range] at hij
    have hne : n ≠ p ^ ij.1 + p ^ ij.2 := by omega
    simp only [f, coeff_X_pow, ite_eq_right hne]
  have hsub : square n ⊆ square s.card := product_subset_product
    (range_mono hcard) (range_mono hcard)
  exact sum_congr_of_eq_on_inter
    (fun ij _ hij ↦ hzero ij (fun hmem ↦ hij (hs hmem)))
    (fun ij _ hij ↦ hzero ij (fun hmem ↦ hij (hsub hmem))) (fun _ _ _ ↦ rfl)

/-- Squaring `Y = ∑ⱼ X^(p^j)` gives monomials of degree `(p^e + 1) * p^j`, with multiplicity
one for gap `e = 0` and two for positive gaps. This is a coefficientwise sum, and the identity
holds without assumptions about the characteristic of the coefficient semiring. The
coefficient multiplicities generalize `New.coeff_primePowerSeries_univ_sq` in
`grh/src/Lib/General/Algebra/SeriesCongruences.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207). -/
theorem hasSum_couplings_sq {R : Type*} [Semiring R] [TopologicalSpace R]
    [IsTopologicalSemiring R] {p : ℕ} (hp : 1 < p) {Y : R⟦X⟧}
    (hY : HasSum (fun j : ℕ ↦ (X : R⟦X⟧) ^ p ^ j) Y) :
    HasSum (fun (ej : ℕ × ℕ) ↦ (if ej.1 = 0 then 1 else 2 : R⟦X⟧) *
      X ^ ((p ^ ej.1 + 1) * p ^ ej.2)) (Y ^ 2) := by
  rw [pow_two]
  refine (hasSum_pow_add_pow_of_hasSum hp hY).sum_fiberwise_nat_pair_gap.congr_fun ?_
  intro ⟨e, j⟩
  have hdeg : (p ^ e + 1) * p ^ j = p ^ j + p ^ (j + e) := by ring
  by_cases he : e = 0
  · simp [he, two_mul]
  · simp [he, hdeg, add_comm (p ^ (j + e)), two_mul]

/-- Ramified exponent expansion. In the sum of couplings for `c * (Y² - X²/2)`, the summand
at `(0, 0)` has scalar `c/2`, the other diagonal scalars are `c`, and the off-diagonal scalars
are `2c`. The fraction is written using the inverse of two in the coefficient ring. -/
theorem hasSum_ramified_couplings {R : Type*} [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] [Invertible (2 : R)] {p : ℕ} (hp : 1 < p) {Y : R⟦X⟧}
    (hY : HasSum (fun j : ℕ ↦ (X : R⟦X⟧) ^ p ^ j) Y) (c : R) :
    HasSum (fun (ej : ℕ × ℕ) ↦ C (if ej.1 = 0 then (if ej.2 = 0 then c * ⅟ (2 : R) else c)
      else 2 * c) * X ^ ((p ^ ej.1 + 1) * p ^ ej.2))
      (C c * (Y ^ 2 - C (⅟ (2 : R)) * X ^ 2)) := by
  rw [mul_sub]
  refine (((hasSum_couplings_sq hp hY).mul_left (C c)).sub
    (hasSum_ite_eq ((0, 0) : ℕ × ℕ) (C c * (C (⅟ (2 : R)) * X ^ 2)))).congr_fun ?_
  intro ⟨e, j⟩
  by_cases he : e = 0
  · subst e
    by_cases hj : j = 0
    · subst j
      simp only [↓reduceIte, pow_zero, one_mul, mul_one]
      have hc : c - c * ⅟ (2 : R) = c * ⅟ (2 : R) := by
        simp only [← mul_one_sub, one_sub_invOf_two]
      simp only [← mul_assoc, ← map_mul, ← sub_mul, ← map_sub, hc]
    · simp [hj]
  · simp [he, two_mul, add_mul, mul_add]

end TauCeti
