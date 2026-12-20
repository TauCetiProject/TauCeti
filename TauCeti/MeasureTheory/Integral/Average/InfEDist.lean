/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.MeasureTheory.Integral.Average

/-!
# Weighted averages of a function with values in a set lie near the set

Let `u` take values in a set `K` almost everywhere on a set `s` of finite positive measure. An
average of `u` need not lie in `K`, but its distance to `K` is controlled by the mean oscillation
of `u` on `s`. Every point `m` lies within the mean distance `⨍_s ‖m - u‖` of `K`
(`TauCeti.infEDist_le_setLAverage_enorm_sub`), since `u(y) ∈ K` for almost every `y ∈ s`. For a
weighted average `m = ∫ ρ u` whose weight `ρ` has integral one, vanishes off `s` and is bounded by
`c / μ(s)` on `s`,

`infEDist m K ≤ (1 + c) ⨍_s ‖u - u_s‖`,

where `u_s` is the average of `u` over `s` (`TauCeti.infEDist_integral_smul_le`): the weighted
average lies within `c ⨍_s ‖u - u_s‖` of `u_s` (`TauCeti.enorm_integral_smul_sub_setAverage_le`),
and `u_s` within `⨍_s ‖u - u_s‖` of `K`. The weight need not be nonnegative, and its conditions
force `0 < μ(s) < ∞`.

The weights in view are mollifiers at scale `r` centred at a point `x`, `ρ(y) = r⁻ᵈ ζ((x - y) / r)`,
which are bounded by `‖ζ‖_∞ μ(B(0, 1)) / μ(B(x, r))` and vanish off `B(x, r)` when `ζ` vanishes
off the unit ball. When `u` has values in a compact submanifold `K` and small mean oscillation on
small balls, as maps of critical Sobolev regularity do, the mollifications of `u` thus lie in a
tubular neighbourhood of `K`, where the nearest-point retraction onto `K` is defined. This is the
first step of the Schoen–Uhlenbeck approximation of Sobolev maps into manifolds by smooth maps.

## Main declarations

* `TauCeti.infEDist_le_setLAverage_enorm_sub`: the distance to `K` is at most the mean distance
  to the values of `u`.
* `TauCeti.enorm_integral_smul_sub_setAverage_le`: a weighted average is close to the average.
* `TauCeti.infEDist_integral_smul_le`: the distance of a weighted average to `K` is controlled by
  the mean oscillation.

## References

* R. Schoen and K. Uhlenbeck, *Boundary regularity and the Dirichlet problem for harmonic maps*,
  J. Differential Geom. 18 (1983), 253–268, §4.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace TauCeti

variable {α F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F]
  {u : α → F} {K : Set F} {s : Set α}

/-- **Distance to a set containing the values.** If `u` takes values in `K` almost everywhere on a
set `s` of finite positive measure, then every point `m` lies within the mean distance
`⨍_s ‖m - u‖` of `K`. -/
theorem infEDist_le_setLAverage_enorm_sub (hs₀ : μ s ≠ 0) (hs : μ s ≠ ∞)
    (huK : ∀ᵐ y ∂μ.restrict s, u y ∈ K) (m : F) :
    infEDist m K ≤ ⨍⁻ y in s, ‖m - u y‖ₑ ∂μ :=
  calc infEDist m K = ⨍⁻ _ in s, infEDist m K ∂μ := (setLAverage_const hs₀ hs _).symm
    _ ≤ ⨍⁻ y in s, ‖m - u y‖ₑ ∂μ := laverage_mono_ae <| huK.mono fun _ hy =>
        (infEDist_le_edist_of_mem hy).trans_eq (eDist_eq_eNorm_sub _ _)

variable [NormedSpace ℝ F] {ρ : α → ℝ} {c : ℝ≥0}

/-- A weight with integral `1` that vanishes off `s` and is bounded by `c / μ(s)` on `s` forces
`0 < μ(s) < ∞`. -/
private theorem measure_ne_zero_and_ne_top_of_integral_eq_one (hρs : ∀ y ∉ s, ρ y = 0)
    (hρc : ∀ y ∈ s, ‖ρ y‖ ≤ c / μ.real s) (hρ1 : ∫ y, ρ y ∂μ = 1) : μ s ≠ 0 ∧ μ s ≠ ∞ := by
  have hρs' : ∫ y in s, ρ y ∂μ = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hρs, hρ1]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp [Measure.restrict_eq_zero.2 h] at hρs'
  · -- On a set of infinite measure the bound `c / μ.real s` is `0`.
    have h0 : ∀ y ∈ s, ρ y = 0 := fun y hy =>
      norm_le_zero_iff.1 (by simpa [Measure.real, h] using hρc y hy)
    simp [setIntegral_eq_zero_of_forall_eq_zero h0] at hρs'

/-- **A weighted average is close to the average.** Let the weight `ρ` have integral `1`, vanish
off a measurable set `s`, and satisfy `|ρ| ≤ c / μ(s)` on `s`. Then the weighted average `∫ ρ u`
lies within `c` times the mean oscillation `⨍_s ‖u - u_s‖` of `u` on `s` from the average `u_s`. -/
theorem enorm_integral_smul_sub_setAverage_le (hs : MeasurableSet s) (hρs : ∀ y ∉ s, ρ y = 0)
    (hρc : ∀ y ∈ s, ‖ρ y‖ ≤ c / μ.real s) (hρ1 : ∫ y, ρ y ∂μ = 1) :
    ‖∫ y, ρ y • u y ∂μ - ⨍ z in s, u z ∂μ‖ₑ ≤
      c * ⨍⁻ y in s, ‖u y - ⨍ z in s, u z ∂μ‖ₑ ∂μ := by
  obtain ⟨hs₀, hsT⟩ := measure_ne_zero_and_ne_top_of_integral_eq_one hρs hρc hρ1
  set a := ⨍ z in s, u z ∂μ
  -- In an incomplete space both integrals vanish by convention.
  by_cases hF : CompleteSpace F
  swap
  · simp [a, integral_of_not_completeSpace hF, average_of_not_completeSpace hF]
  have hρint : Integrable ρ μ := Integrable.of_integral_ne_zero (by simp [hρ1])
  -- The weight is bounded by `c / μ(s)` on `s` and vanishes off `s`.
  have hρle : ∀ y, ‖ρ y‖ ≤ s.indicator (fun _ => (c : ℝ) / μ.real s) y := fun y => by
    by_cases hy : y ∈ s
    · simpa [indicator_of_mem hy] using hρc y hy
    · simp [indicator_of_notMem hy, hρs y hy]
  have hm : ∫ y, ρ y • u y ∂μ - a = ∫ y, ρ y • (u y - a) ∂μ := by
    by_cases hu : IntegrableOn u s μ
    · -- Off `s` the weight vanishes, so `ρ u = ρ 1_s u`, which is integrable.
      have hρu : Integrable (fun y => ρ y • u y) μ := by
        refine ((hu.integrable_indicator hs).bdd_smul (c / μ.real s)
          hρint.aestronglyMeasurable (ae_of_all _ fun y => (hρle y).trans
            (indicator_le_self' (fun _ _ => by positivity) y))).congr (ae_of_all _ fun y => ?_)
        by_cases hy : y ∈ s
        · simp [indicator_of_mem hy]
        · simp [indicator_of_notMem hy, hρs y hy]
      simp_rw [smul_sub]
      rw [integral_sub hρu (hρint.smul_const a), integral_smul_const, hρ1, one_smul]
    · simp [a, average_undef hu]
  calc ‖∫ y, ρ y • u y ∂μ - a‖ₑ ≤ ∫⁻ y, ‖ρ y • (u y - a)‖ₑ ∂μ :=
        hm ▸ eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ y, s.indicator (fun _ => (c : ℝ≥0∞) / μ s) y * ‖u y - a‖ₑ ∂μ := by
        refine lintegral_mono fun y => ?_
        rw [eNorm_smul]
        gcongr
        by_cases hy : y ∈ s
        · rw [indicator_of_mem hy, ← ofReal_norm, ← ENNReal.ofReal_toReal hsT,
            ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hs₀ hsT)]
          exact ENNReal.ofReal_le_ofReal (hρc y hy)
        · simp [indicator_of_notMem hy, hρs y hy]
    _ = ∫⁻ y in s, (c : ℝ≥0∞) / μ s * ‖u y - a‖ₑ ∂μ := by
        rw [← lintegral_indicator hs]
        congr 1
        funext y
        by_cases hy : y ∈ s <;> simp [hy]
    _ = c * ⨍⁻ y in s, ‖u y - a‖ₑ ∂μ := by
        rw [lintegral_const_mul' _ _ (ENNReal.div_ne_top ENNReal.coe_ne_top hs₀), setLAverage_eq,
          ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
        ring

/-- **Distance of a weighted average to a set containing the values.** Let `u` take values in `K`
almost everywhere on a measurable set `s`. Let the weight `ρ` have integral `1`, vanish off `s`,
and satisfy `|ρ| ≤ c / μ(s)` on `s`. Then the weighted average `∫ ρ u` lies within `(1 + c)` times
the mean oscillation `⨍_s ‖u - u_s‖` of `u` on `s` from `K`. -/
theorem infEDist_integral_smul_le (hs : MeasurableSet s) (huK : ∀ᵐ y ∂μ.restrict s, u y ∈ K)
    (hρs : ∀ y ∉ s, ρ y = 0) (hρc : ∀ y ∈ s, ‖ρ y‖ ≤ c / μ.real s) (hρ1 : ∫ y, ρ y ∂μ = 1) :
    infEDist (∫ y, ρ y • u y ∂μ) K ≤
      (1 + c) * ⨍⁻ y in s, ‖u y - ⨍ z in s, u z ∂μ‖ₑ ∂μ := by
  obtain ⟨hs₀, hsT⟩ := measure_ne_zero_and_ne_top_of_integral_eq_one hρs hρc hρ1
  set a := ⨍ z in s, u z ∂μ
  set m := ∫ y, ρ y • u y ∂μ
  calc infEDist m K ≤ ⨍⁻ y in s, ‖m - u y‖ₑ ∂μ := infEDist_le_setLAverage_enorm_sub hs₀ hsT huK m
    _ ≤ ⨍⁻ y in s, (‖u y - a‖ₑ + ‖m - a‖ₑ) ∂μ := laverage_mono_ae <| ae_of_all _ fun y => by
        simp only [← eDist_eq_eNorm_sub, edist_comm (u y), add_comm (edist a (u y))]
        exact edist_triangle _ _ _
    _ = ⨍⁻ y in s, ‖u y - a‖ₑ ∂μ + ‖m - a‖ₑ := setLAverage_add_const hs₀ hsT _ _
    _ ≤ ⨍⁻ y in s, ‖u y - a‖ₑ ∂μ + c * ⨍⁻ y in s, ‖u y - a‖ₑ ∂μ := by
        gcongr
        exact enorm_integral_smul_sub_setAverage_le hs hρs hρc hρ1
    _ = (1 + c) * ⨍⁻ y in s, ‖u y - a‖ₑ ∂μ := by ring

end TauCeti
