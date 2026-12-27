/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Maynard.Radial
public import TauCeti.NumberTheory.Maynard.Variational
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Weighted.Orthant

/-!
# Power profiles in Maynard's variational problem

For the profile `G(s) = (1-s)^a`, both radial integrals are beta integrals.
This gives an explicit family of lower bounds for the variational supremum.
At exponent zero the test function is the indicator of the simplex. The
ratios stay strictly below four, but tend to four along odd square dimensions
when the exponent grows with the square root of the dimension.

## References

* James Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015),
  remark after Lemma 6.3.
-/

@[expose] public noncomputable section

namespace TauCeti.SieveMaynard

open MeasureTheory Set

/-- The power of the unused mass, extended by zero off the coordinate simplex. -/
def maynardPower (k a : ℕ) : (Fin k → ℝ) → ℝ :=
  (coordinateSimplex (Fin k)).indicator fun t ↦ (1 - ∑ i, t i) ^ a

/-- The normalizing integral for a power profile. -/
theorem maynardI_power (k a : ℕ) :
    maynardI (k + 1) (maynardPower (k + 1) a) =
      ((2 * a).factorial : ℝ) / (k + 2 * a + 1).factorial := by
  let G : C(ℝ, ℝ) := ⟨fun x ↦ (1 - x) ^ a, by fun_prop⟩
  change maynardI (k + 1) ((coordinateSimplex _).indicator fun t ↦ G (∑ i, t i)) = _
  rw [maynardI_radial, intervalIntegral.integral_div]
  have h (s : ℝ) : G s ^ 2 * s ^ k = s ^ k * (1 - s) ^ (2 * a) := by
    rw [mul_comm, Nat.mul_comm 2 a, pow_mul]
    rfl
  simp_rw [h]
  rw [integral_pow_mul_one_sub_pow]
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- The coordinate integral for a power profile, including dimension one. -/
theorem maynardJ_power {k : ℕ} (m : Fin (k + 1)) (a : ℕ) :
    maynardJ (k + 1) m (maynardPower (k + 1) a) =
      ((2 * a + 2).factorial : ℝ) / (k + 2 * a + 2).factorial / (a + 1 : ℝ) ^ 2 := by
  let G : C(ℝ, ℝ) := ⟨fun x ↦ (1 - x) ^ a, by fun_prop⟩
  have h (s : ℝ) : (∫ u in s..1, G u) = (1 - s) ^ (a + 1) / (a + 1 : ℝ) := by
    change (∫ u in s..1, (1 - u) ^ a) = _
    rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ a) 1, integral_pow]
    simp
  cases k with
  | zero =>
    unfold maynardPower
    rw [maynardJ_indicator]
    simp only [Fin.sum_insertNth, Finset.univ_eq_empty, Finset.sum_empty, add_zero, sub_zero]
    rw [show (∫ u in (0 : ℝ)..1, (1 - u) ^ a) = _ from h 0]
    have hn : ((2 * a + 2).factorial : ℝ) ≠ 0 := by positivity
    simp [Measure.real, div_self hn]
  | succ k =>
    change maynardJ (k + 2) m ((coordinateSimplex _).indicator fun t ↦ G (∑ i, t i)) = _
    rw [maynardJ_radial, intervalIntegral.integral_div]
    have he (s : ℝ) : (∫ u in s..1, G u) ^ 2 * s ^ k =
        s ^ k * (1 - s) ^ (2 * a + 2) / (a + 1 : ℝ) ^ 2 := by
      rw [h, div_pow, div_mul_eq_mul_div, mul_comm, ← pow_mul, show (a + 1) * 2 = 2 * a + 2 by
        omega]
    simp_rw [he]
    rw [intervalIntegral.integral_div, integral_pow_mul_one_sub_pow,
      show k + (2 * a + 2) + 1 = k + 1 + 2 * a + 2 by omega]
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp

/-- Exact value of the ratio for the power test functions. -/
theorem maynardRatio_power (k a : ℕ) :
    maynardRatio (k + 1) (maynardPower (k + 1) a) =
      2 * (k + 1 : ℝ) * (2 * a + 1) / ((a + 1) * (k + 2 * a + 2)) := by
  simp only [maynardRatio, maynardI_power, maynardJ_power, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.factorial_succ (2 * a + 1), Nat.factorial_succ (2 * a),
    Nat.factorial_succ (k + 2 * a + 1)]
  push_cast
  have ha : ((2 * a).factorial : ℝ) ≠ 0 := by positivity
  have hk : ((k + 2 * a + 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Every natural exponent gives an admissible power test function. -/
theorem isMaynardAdmissible_power (k a : ℕ) :
    IsMaynardAdmissible (k + 1) (maynardPower (k + 1) a) := by
  have hI : maynardI (k + 1) (maynardPower (k + 1) a) ≠ 0 := by
    rw [maynardI_power]
    positivity
  refine ⟨fun _ h ↦ indicator_of_notMem h _, ?_, hI, fun m ↦ ?_⟩
  · have hm : Measurable (maynardPower (k + 1) a) :=
      Measurable.indicator (by fun_prop) (isClosed_coordinateSimplex _).measurableSet
    apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
    by_contra h
    exact hI (integral_undef h)
  · rw [maynardJ_power]
    positivity

/-- Lower bounds from radial power profiles. The case `a = 0` gives `2d/(d+1)` in dimension `d`. -/
theorem maynardPower_bound (k a : ℕ) :
    2 * (k + 1 : ℝ) * (2 * a + 1) / ((a + 1) * (k + 2 * a + 2)) ≤ maynardM (k + 1) :=
  maynardRatio_power k a ▸ (isMaynardAdmissible_power k a).ratio_le_maynardM

/-- No radial power profile reaches the threshold four. -/
theorem maynardRatio_power_lt_four (k a : ℕ) :
    maynardRatio (k + 1) (maynardPower (k + 1) a) < 4 := by
  rw [maynardRatio_power, div_lt_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a : ℝ)]

/-- In dimensions `(2a + 1)²` these profiles approach four as `a` tends to infinity. -/
theorem tendsto_maynardRatio_power :
    Filter.Tendsto (fun a : ℕ ↦
      maynardRatio ((2 * a + 1) ^ 2) (maynardPower ((2 * a + 1) ^ 2) a))
      Filter.atTop (nhds 4) := by
  have h (a : ℕ) : maynardRatio ((2 * a + 1) ^ 2) (maynardPower ((2 * a + 1) ^ 2) a) =
      (2 - 1 / (a + 1 : ℝ)) ^ 2 := by
    rw [show (2 * a + 1) ^ 2 = 4 * a * (a + 1) + 1 by ring, maynardRatio_power]
    push_cast
    field_simp
    ring
  simp_rw [h]
  have hlim : Filter.Tendsto (fun a : ℕ ↦ (a : ℝ) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have ht : Filter.Tendsto (fun a : ℕ ↦ 1 / (a + 1 : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlim
  have hpow := ((tendsto_const_nhds (x := (2 : ℝ))).sub ht).pow 2
  norm_num at hpow
  simpa only [one_div] using hpow

/-- The indicator of the unit interval attains the upper bound. -/
@[simp] theorem maynardM_one : maynardM 1 = 1 := by
  refine le_antisymm (by simpa using maynardM_le 1) ?_
  have h := maynardPower_bound 0 0
  norm_num at h
  exact h

/-- The indicator of the triangle gives the lower bound `4 / 3` in dimension two. -/
theorem four_thirds_le_maynardM_two : 4 / 3 ≤ maynardM 2 := by
  have h := maynardPower_bound 1 0
  norm_num at h
  exact h

end TauCeti.SieveMaynard
