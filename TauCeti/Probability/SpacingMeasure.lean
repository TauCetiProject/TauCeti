/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.List.CyclicGaps
public import TauCeti.Probability.Process.Empirical.Measure
import Mathlib.Data.Multiset.Fintype
import TauCeti.Algebra.Order.BigOperators.Group.Finset
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# The normalized spacing measure of a multiset of angles

For `N ≥ 1` angles `θ₁ ≤ ⋯ ≤ θ_N` in one half-open period of length `2π`, let `Δ₁, …, Δ_N` be
their cyclic gaps (`Multiset.cyclicGaps`), including zero gaps between repeated angles and the
wrap-around gap `θ₁ + 2π - θ_N`. The **normalized spacing measure**
`μ(θ) = (1 / N) ∑ᵢ δ_{N Δᵢ / (2π)}` is the empirical distribution of the gaps rescaled to have
mean one. Applied to the eigenangles of a unitary matrix, or to the Frobenius eigenangles of an
abelian variety over a finite field, it is the nearest-neighbour spacing statistic that
random-matrix models predict. A positive proportion of repeated angles produces an atom at `0`,
which no absolutely continuous spacing law (such as the GUE spacing law) can match.

## Main definitions

* `Multiset.spacingMeasure θ`: the normalized spacing measure of a multiset of angles; it is the
  zero measure for the empty multiset.

## Main results

* `Multiset.isProbabilityMeasure_spacingMeasure`: for a nonempty multiset it is a probability
  measure.
* `Multiset.integral_id_spacingMeasure`: the normalized gaps have mean one.
* `Multiset.spacingMeasure_Iio_zero`: if no angle exceeds another by more than `2π`, it is
  carried by `[0, ∞)`.
* `Multiset.spacingMeasure_singleton_zero_of_lt`: if any two angles are less than `2π` apart, its
  atom at `0` has mass `(N - #distinct angles) / N`.
* `Multiset.card_sub_card_toFinset_div_card_le_spacingMeasure_singleton_zero`: in general that
  mass is at least `(N - #distinct angles) / N`.
* `Multiset.two_mul_sub_one_div_card_le_measureReal_spacingMeasure_singleton_zero`: two distinct
  angles of multiplicity at least `m` give the atom at `0` mass at least `2(m - 1) / N`.

## References

* M. Lipnowski and J. Tsimerman, *How large is A_g(𝔽_q)?*, Duke Math. J. 167 (2018);
  arXiv:1511.02212v1, Corollary 5.14 and its proof.
-/

public section

noncomputable section

open MeasureTheory Real TauCeti.Probability
open scoped ENNReal

namespace Multiset

/-- The **normalized spacing measure** of a multiset `θ` of `N` angles: the average of the Dirac
masses at the rescaled cyclic gaps `N Δ / (2π)`, for `Δ` running over `θ.cyclicGaps` with
multiplicity. For a nonempty multiset of angles in one half-open period of length `2π` it is a
probability measure on `[0, ∞)` with mean one; for the empty multiset it is the zero measure. -/
def spacingMeasure (θ : Multiset ℝ) : Measure ℝ :=
  ↑(empiricalFiniteMeasure fun x : (↑(θ.cyclicGaps.map fun g ↦ (card θ : ℝ) * g / (2 * π)) :
    Multiset ℝ) ↦ (x : ℝ))

/-- The normalized spacing measure is `1 / N` times the sum of the Dirac masses at the rescaled
cyclic gaps. -/
theorem spacingMeasure_eq_inv_card_smul (θ : Multiset ℝ) :
    θ.spacingMeasure = (card θ : ℝ≥0∞)⁻¹ •
      ((θ.cyclicGaps : Multiset ℝ).map fun g ↦ Measure.dirac ((card θ : ℝ) * g / (2 * π))).sum := by
  rw [spacingMeasure, empiricalFiniteMeasure_toMeasure, ← Finset.smul_sum]
  simp only [Finset.sum_eq_multiset_sum, Multiset.map_univ, Multiset.card_coe, coe_card,
    List.length_map, length_cyclicGaps, Multiset.map_coe, List.map_map, Function.comp_def]

open Classical in
/-- The normalized spacing measure of a set is the proportion of cyclic gaps whose rescaling lies
in it. -/
theorem spacingMeasure_apply (θ : Multiset ℝ) (s : Set ℝ) :
    θ.spacingMeasure s =
      (((θ.cyclicGaps : Multiset ℝ).filter fun g ↦ (card θ : ℝ) * g / (2 * π) ∈ s).card : ℝ≥0∞) /
        card θ := by
  rw [spacingMeasure_eq_inv_card_smul, smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  congr 1
  have := measure_apply_sum_map_dirac
    ((θ.cyclicGaps : Multiset ℝ).map fun g ↦ (card θ : ℝ) * g / (2 * π)) s
  rwa [map_map, Function.comp_def, filter_map, card_map] at this

@[simp]
theorem spacingMeasure_zero : (0 : Multiset ℝ).spacingMeasure = 0 := by
  simp [spacingMeasure_eq_inv_card_smul]

/-- A single angle has one gap, the full circle, so its normalized spacing measure is the Dirac
mass at `1`. -/
@[simp]
theorem spacingMeasure_singleton (a : ℝ) : ({a} : Multiset ℝ).spacingMeasure = Measure.dirac 1 := by
  simp [spacingMeasure_eq_inv_card_smul, pi_ne_zero]

/-- The normalized spacing measure of a nonempty multiset of angles is a probability measure. -/
theorem isProbabilityMeasure_spacingMeasure {θ : Multiset ℝ} (hθ : θ ≠ 0) :
    IsProbabilityMeasure θ.spacingMeasure := by
  have : Nonempty (↑(↑(θ.cyclicGaps.map fun g ↦ (card θ : ℝ) * g / (2 * π)) : Multiset ℝ)) :=
    Fintype.card_pos_iff.mp (by simpa [Multiset.card_coe, card_pos] using hθ)
  exact isProbabilityMeasure_empiricalFiniteMeasure _

/-- Every normalized spacing measure is zero or a probability measure. -/
instance (θ : Multiset ℝ) : IsZeroOrProbabilityMeasure θ.spacingMeasure := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · rw [spacingMeasure_zero]
    infer_instance
  · have := isProbabilityMeasure_spacingMeasure hθ
    infer_instance

/-- The rescaled cyclic gaps of a nonempty multiset of angles have mean one. -/
theorem integral_id_spacingMeasure {θ : Multiset ℝ} (hθ : θ ≠ 0) :
    ∫ x, x ∂θ.spacingMeasure = 1 := by
  rw [spacingMeasure, integral_empiricalFiniteMeasure_of_measurableSingletonClass]
  have hN : (card θ : ℝ) ≠ 0 := by simpa using hθ
  have hsum : (θ.cyclicGaps.map fun g ↦ (card θ : ℝ) * g / (2 * π)).sum = card θ := by
    simp_rw [show ∀ g : ℝ, (card θ : ℝ) * g / (2 * π) = g * (card θ / (2 * π)) from
      fun g ↦ by ring]
    rw [List.sum_map_mul_right, List.map_id', sum_cyclicGaps hθ]
    field_simp
  simp only [Finset.sum_eq_multiset_sum, map_univ_coe, Multiset.card_coe, sum_coe, coe_card,
    List.length_map, length_cyclicGaps, smul_eq_mul]
  rw [hsum, inv_mul_cancel₀ hN]

/-- If no angle exceeds another by more than `2π`, for instance if all angles lie in one closed
period, the normalized spacing measure is carried by `[0, ∞)`. -/
theorem spacingMeasure_Iio_zero {θ : Multiset ℝ} (h : ∀ x ∈ θ, ∀ y ∈ θ, x ≤ y + 2 * π) :
    θ.spacingMeasure (Set.Iio 0) = 0 := by
  classical
  rw [spacingMeasure_apply, filter_eq_nil.mpr, card_zero, Nat.cast_zero, ENNReal.zero_div]
  intro g hg hneg
  have := nonneg_of_mem_cyclicGaps h (mem_coe.mp hg)
  exact (Set.mem_Iio.mp hneg).not_ge (by positivity)

/-- The atom at `0` of the normalized spacing measure is the proportion of zero cyclic gaps. -/
theorem spacingMeasure_singleton_zero (θ : Multiset ℝ) :
    θ.spacingMeasure {0} = (θ.cyclicGaps.count 0 : ℝ≥0∞) / card θ := by
  classical
  rcases eq_or_ne θ 0 with rfl | hθ
  · simp
  rw [spacingMeasure_apply]
  congr 2
  rw [← coe_count, count_eq_card_filter_eq]
  congr 2
  ext g
  rw [Set.mem_singleton_iff, div_eq_zero_iff, mul_eq_zero]
  simp [hθ, pi_ne_zero, eq_comm]

/-- If any two angles are less than `2π` apart, for instance if all angles lie in one half-open
period, the atom at `0` of the normalized spacing measure has mass
`(N - #distinct angles) / N`. -/
theorem spacingMeasure_singleton_zero_of_lt {θ : Multiset ℝ}
    (h : ∀ x ∈ θ, ∀ y ∈ θ, x < y + 2 * π) :
    θ.spacingMeasure {0} = ((card θ - θ.toFinset.card : ℕ) : ℝ≥0∞) / card θ := by
  rw [spacingMeasure_singleton_zero, count_zero_cyclicGaps h]

/-- Each repetition of an angle contributes mass `1 / N` to the atom at `0` of the normalized
spacing measure. -/
theorem card_sub_card_toFinset_div_card_le_spacingMeasure_singleton_zero (θ : Multiset ℝ) :
    ((card θ - θ.toFinset.card : ℕ) : ℝ≥0∞) / card θ ≤ θ.spacingMeasure {0} := by
  rw [spacingMeasure_singleton_zero]
  gcongr
  exact θ.card_sub_card_toFinset_le_count_zero_cyclicGaps

/-- **Zero gap mass from repeated angles.** If two distinct angles `s ≠ t` each occur at least `m`
times among `N` angles, the normalized spacing measure has an atom at `0` of mass at least
`2(m - 1) / N`. -/
theorem two_mul_sub_one_div_card_le_measureReal_spacingMeasure_singleton_zero {θ : Multiset ℝ}
    {s t : ℝ} (hst : s ≠ t) {m : ℕ} (hs : m ≤ θ.count s) (ht : m ≤ θ.count t) :
    2 * ((m : ℝ) - 1) / card θ ≤ θ.spacingMeasure.real {0} := by
  have hle := θ.card_sub_card_toFinset_div_card_le_spacingMeasure_singleton_zero
  rw [measureReal_def]
  refine le_trans ?_ (ENNReal.toReal_mono (measure_ne_top _ _) hle)
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hcount := θ.sum_count_sub_one_le_card_sub_card_toFinset {s, t}
  rw [Finset.sum_pair hst] at hcount
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero]
    linarith [Nat.cast_nonneg (α := ℝ) (card θ - θ.toFinset.card)]
  · have : 2 * (m - 1) ≤ card θ - θ.toFinset.card := by omega
    calc 2 * ((m : ℝ) - 1) = ((2 * (m - 1) : ℕ) : ℝ) := by push_cast [Nat.cast_sub hm]; ring
      _ ≤ _ := by exact_mod_cast this

end Multiset
