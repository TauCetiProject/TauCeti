/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.MeasureTheory.Measure.Doubling
import TauCeti.MeasureTheory.Integral.SelfImprovement
import TauCeti.MeasureTheory.Measure.Muckenhoupt.ReverseHolder

/-!
# The reverse Hölder inequality from an `A_∞` condition

Let `μ` be a doubling measure on a pseudometric space with its Borel σ-algebra, and `w` an almost
everywhere measurable weight such that `w dμ` is doubling. If `w` satisfies the `(α, β)` `A_∞`
condition on balls, with `α > 0` and `β < 1`, then there are `ε > 0` and `C < ∞` with

`(⨍_B w ^ (1 + ε) dμ) ^ (1 / (1 + ε)) ≤ C ⨍_B w dμ`

for every ball `B` (`TauCeti.exists_setLAverage_rpow_rpow_inv_le_mul_setLAverage_of_aInfty`). The
numbers `ε` and `C` depend only on `α`, `β` and the two doubling constants. The `(α, β)` condition
on a ball `B'` says that `μ(E) ≤ α μ(B')` implies `w(E) ≤ β w(B')` for every measurable `E ⊆ B'`;
for the inequality on `B(x, r)` it is needed on the balls contained in `B(x, 2 r)`.

## References

* R. R. Coifman, C. Fefferman, *Weighted norm inequalities for maximal functions and singular
  integrals*, Studia Math. **51** (1974), 241–250.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

universe u

namespace TauCeti

/-- From a bound for `∫_B w ^ (1 + ε)` by integrals over a larger set `B'` to averages over `B`,
when `w dμ` gives `B'` at most `Dw` times the mass of `B`. -/
private theorem setLAverage_rpow_rpow_inv_le_mul_setLAverage_of_setLIntegral_le {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {w : α → ℝ≥0∞} {B B' : Set α} (hBB' : B ⊆ B')
    {ε : ℝ} (hε : 0 ≤ ε) {C K Dw : ℝ≥0}
    (hB' : ∫⁻ z in B', w z ∂μ ≤ Dw * ∫⁻ z in B, w z ∂μ)
    (h : ∫⁻ z in B, w z ^ (1 + ε) ∂μ ≤
      C * (K * ⨍⁻ z in B', w z ∂μ) ^ ε * ∫⁻ z in B', w z ∂μ) :
    (⨍⁻ z in B, w z ^ (1 + ε) ∂μ) ^ (1 + ε)⁻¹ ≤
      ((C * (K * Dw) ^ ε * Dw) ^ (1 + ε)⁻¹ : ℝ≥0) * ⨍⁻ z in B, w z ∂μ := by
  have hε' : 0 < 1 + ε := by linarith
  have hav : ⨍⁻ z in B', w z ∂μ ≤ Dw * ⨍⁻ z in B, w z ∂μ := by
    rw [setLAverage_eq, setLAverage_eq, ← mul_div_assoc]
    exact ENNReal.div_le_div hB' (measure_mono hBB')
  rw [ENNReal.rpow_inv_le_iff hε', ENNReal.mul_rpow_of_nonneg _ _ hε'.le,
    ← ENNReal.coe_rpow_of_nonneg _ hε'.le, NNReal.rpow_inv_rpow hε'.ne']
  calc ⨍⁻ z in B, w z ^ (1 + ε) ∂μ
      ≤ C * (K * (Dw * ⨍⁻ z in B, w z ∂μ)) ^ ε * (Dw * ∫⁻ z in B, w z ∂μ) / μ B := by
        rw [setLAverage_eq μ (fun z ↦ w z ^ (1 + ε))]
        gcongr
        exact h.trans (by gcongr)
    _ = C * (K * Dw * ⨍⁻ z in B, w z ∂μ) ^ ε * (Dw * ⨍⁻ z in B, w z ∂μ) := by
        rw [setLAverage_eq μ w B, mul_div_assoc, mul_div_assoc, mul_assoc (K : ℝ≥0∞)]
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hε, ENNReal.rpow_add_of_nonneg _ _ zero_le_one hε,
          ENNReal.rpow_one]
        push_cast [ENNReal.coe_rpow_of_nonneg _ hε]
        ring

/-- **Reverse Hölder inequality from an `A_∞` condition.** Let `D` and `Dw` be finite, `α > 0` and
`β < 1`. There are `ε > 0` and a finite `C`, depending only on these four constants, such that the
following holds on every pseudometric space with its Borel σ-algebra. Let `μ` be doubling with
constant `D`, let `w` be almost everywhere measurable, and let `ν = w dμ` be doubling with constant
`Dw`. If on every ball `B'` contained in `B(x, 2 r)` each measurable `E ⊆ B'` with
`μ(E) ≤ α μ(B')` has `ν(E) ≤ β ν(B')`, then for `B = B(x, r)`

`(⨍_B w ^ (1 + ε) dμ) ^ (1 / (1 + ε)) ≤ C ⨍_B w dμ`. -/
theorem exists_setLAverage_rpow_rpow_inv_le_mul_setLAverage_of_aInfty (D Dw : ℝ≥0)
    {α β : ℝ≥0∞} (hα : α ≠ 0) (hβ : β < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0, ∀ {X : Type u} [PseudoMetricSpace X] [MeasurableSpace X]
      [BorelSpace X] {μ : Measure X} {w : X → ℝ≥0∞}, IsDoubling μ D →
      IsDoubling (μ.withDensity w) Dw → AEMeasurable w μ → ∀ (x : X) (r : ℝ),
      (∀ (y : X) (ρ : ℝ), ball y ρ ⊆ ball x (2 * r) → ∀ E : Set X, MeasurableSet E →
        E ⊆ ball y ρ → μ E ≤ α * μ (ball y ρ) →
        (μ.withDensity w) E ≤ β * (μ.withDensity w) (ball y ρ)) →
      (⨍⁻ z in ball x r, w z ^ (1 + ε) ∂μ) ^ (1 + ε)⁻¹ ≤ C * ⨍⁻ z in ball x r, w z ∂μ := by
  have hA : (Dw : ℝ≥0∞) * D * α⁻¹ ≠ ∞ := by finiteness
  have hc : (1 - β) / 2 ≠ 0 := (ENNReal.half_pos (tsub_pos_of_lt hβ).ne').ne'
  set γ := Real.logb 2 D
  obtain ⟨ε, hε, C, hC⟩ := exists_lintegral_rpow_le_of_setLIntegral_lt_le_mul_measure_lt.{u} hA hc γ
  have hε' : 0 < 1 + ε := by linarith
  set K : ℝ≥0 := (D ^ 2 * 4 ^ γ : ℝ).toNNReal
  -- Adding `1` to the constant covers weights with infinite integral over the ball.
  refine ⟨ε, hε, (C * (K * Dw) ^ ε * Dw) ^ (1 + ε)⁻¹ + 1,
    fun {X _ _ _ μ w} hD hDw hw x r hαβ ↦ ?_⟩
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr, hε']
  rcases eq_or_ne (μ (ball x r)) ∞ with hμ | hμ
  · simp [setLAverage_eq, hμ, hε']
  have hν (ρ : ℝ) : (μ.withDensity w) (ball x ρ) = ∫⁻ z in ball x ρ, w z ∂μ :=
    withDensity_apply _ measurableSet_ball
  rcases eq_or_ne (∫⁻ z in ball x r, w z ∂μ) ∞ with hI | hI
  · rw [setLAverage_eq μ w, hI, ENNReal.top_div_of_ne_top hμ, ENNReal.mul_top (by simp)]
    exact le_top
  have hI2 : ∫⁻ z in ball x (2 * r), w z ∂μ ≤ Dw * ∫⁻ z in ball x r, w z ∂μ := by
    simpa only [hν] using hDw.measure_ball_two_mul_le x r
  have hμ2 : μ (ball x (2 * r)) ≠ ∞ :=
    ne_top_of_le_ne_top (by finiteness) (hD.measure_ball_two_mul_le x r)
  -- The threshold of the level-set estimate, as a power of the gap `d` between the radii.
  set a := ENNReal.ofReal (D ^ 2 * (2 * (2 * r)) ^ γ) * ⨍⁻ z in ball x (2 * r), w z ∂μ
  have ha (d : ℝ) (hd : 0 < d) : a * ENNReal.ofReal (d ^ (-γ)) =
      ENNReal.ofReal (D ^ 2 * (2 * (2 * r) / d) ^ γ) * ⨍⁻ z in ball x (2 * r), w z ∂μ := by
    rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity), mul_assoc, Real.rpow_neg hd.le,
      ← div_eq_mul_inv, ← Real.div_rpow (by positivity) hd.le]
  have key := hC (m := fun ρ ↦ μ.restrict (ball x ρ)) (w := w) (a := a) (by linarith : r < 2 * r)
    (fun ρ hρ ↦ Measure.restrict_mono (ball_subset_ball hρ.2) le_rfl) hw.restrict
    (ne_top_of_le_ne_top (by finiteness) hI2) fun ρ s _ hρs hs t _ ht ↦ by
      have hlevel {m : Measure X} (hm : AEMeasurable w m) (c : ℝ≥0∞) :
          NullMeasurableSet {z | c < w z} m := nullMeasurableSet_lt aemeasurable_const hm
      rw [ha _ (sub_pos.2 hρs)] at ht
      have hF := hD.withDensity_ball_inter_lt_le_of_aInfty hDw hw hβ hρs hs hμ2
        (fun y ρ' hy ↦ hαβ y ρ' (hy.trans (ball_subset_ball hs))) ht
      rwa [withDensity_apply₀ _ (measurableSet_ball.nullMeasurableSet.inter (hlevel hw _)),
        inter_comm, inter_comm (ball x s), ← Measure.restrict_restrict₀ (hlevel hw.restrict _),
        ← Measure.restrict_apply₀ (hlevel hw.restrict _)] at hF
  rw [show 2 * r - r = r by ring, ha r hr, show 2 * (2 * r) / r = 4 by field_simp; norm_num,
    ← ENNReal.ofNNReal_toNNReal] at key
  refine (setLAverage_rpow_rpow_inv_le_mul_setLAverage_of_setLIntegral_le (K := K)
    (ball_subset_ball (by linarith)) hε.le hI2 key).trans ?_
  gcongr
  exact le_self_add

end TauCeti
