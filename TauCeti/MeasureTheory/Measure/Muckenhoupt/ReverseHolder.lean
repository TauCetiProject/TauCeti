/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Doubling
public import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Stopping-ball estimates for the reverse Hölder inequality

Stopping-set, stopping-ball, and `A_∞` level-set estimates for the reverse Hölder inequality on
doubling spaces.

Throughout this file, the `(α, β)` `A_∞` condition on a set `B` means: for every measurable
`E ⊆ B`, `μ E ≤ α * μ B → ν E ≤ β * ν B`, where `ν = μ.withDensity w`, imposed only on the single
set `B` with no restriction on `α, β`.

## Main results

* `MeasurableSet.mul_measure_lt_inter_lt_of_aInfty`: on a measurable set `B` with
  `t * μ B < ν B < ∞`, the `(α, β)` `A_∞` condition on `B` with `β + c < 1` forces
  `α * μ B < μ (B ∩ {c * t < w})`.
* `MeasurableSet.withDensity_le_of_aInfty_stopping`: for measurable sets `B ⊆ P` with
  `μ P ≤ D * μ B`, the `(α, β)` `A_∞` condition on `B` with `β < 1`, and
  `⨍⁻_B w > t ≥ ⨍⁻_P w`, bounds `(μ.withDensity w) P` by
  `D * α⁻¹ * t * μ (B ∩ {((1 - β) / 2) * t < w})`.
* `TauCeti.withDensity_ball_four_mul_le_of_stopping_ball`: for doubling `μ` (`D`) and
  `μ.withDensity w` (`Dw`), under the `(α, β)` `A_∞` condition on `B = B(y, ρ)` with `β < 1`
  and `⨍⁻_B w > t ≥ ⨍⁻_{2B} w`, bounds `(μ.withDensity w) (4B)` by
  `Dw * D * α⁻¹ * t * μ (B ∩ {((1 - β) / 2) * t < w})` (including `α = 0`, where `0⁻¹ = ∞`).

## References

* R. R. Coifman and C. Fefferman, Studia Math. **51** (1974), 241–250.
* F. W. Gehring, Acta Math. **130** (1973), 265–277 (Lemma 3).
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace TauCeti

section Stopping

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {w : X → ℝ≥0∞}

/-- On a measurable set `B` with `t * μ B < ν B < ∞` (where `ν = μ.withDensity w`), the
`(α, β)` `A_∞` condition on `B` with `β + c < 1` forces `α * μ B < μ (B ∩ {c * t < w})`. -/
theorem _root_.MeasurableSet.mul_measure_lt_inter_lt_of_aInfty {B : Set X} (hB : MeasurableSet B)
    {α β c t : ℝ≥0∞} (hβc_lt : β + c < 1)
    (hνB_fin : (μ.withDensity w) B ≠ ∞)
    (hνB_gt : t * μ B < (μ.withDensity w) B)
    (hαβ : ∀ E : Set X, MeasurableSet E → E ⊆ B →
      μ E ≤ α * μ B → (μ.withDensity w) E ≤ β * (μ.withDensity w) B) :
    α * μ B < μ (B ∩ {z | c * t < w z}) := by
  set ν : Measure X := μ.withDensity w
  by_contra hle; push Not at hle
  obtain ⟨E, hsub, hEB, hE, hμE⟩ := exists_measurable_superset_of_subset μ inter_subset_left hB
  have hνE : ν E ≤ β * ν B := hαβ E hE hEB (hμE.trans_le hle)
  have hbound : ν B ≤ (β + c) * ν B := calc
    ν B = ∫⁻ z in B, w z ∂μ := withDensity_apply _ hB
    _ ≤ (∫⁻ z in E, w z ∂μ) + c * t * μ (B \ E) :=
      setLIntegral_le_add_mul_measure_sdiff E <| .of_forall fun z hz ↦
        not_lt.1 fun hlt ↦ hz.2 (hsub ⟨hz.1, hlt⟩)
    _ ≤ β * ν B + c * (t * μ B) := by
      rw [← withDensity_apply _ hE, mul_assoc]
      exact add_le_add hνE (mul_le_mul_right (mul_le_mul_right (measure_mono sdiff_subset) t) c)
    _ ≤ (β + c) * ν B := by
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_mul_right hνB_gt.le c)
  exact lt_irrefl (ν B) <| calc
    ν B ≤ (β + c) * ν B := hbound
    _ < 1 * ν B := ENNReal.mul_lt_mul_left (zero_le.trans_lt hνB_gt).ne' hνB_fin hβc_lt
    _ = ν B := one_mul _

/-- Single stopping-set estimate: for measurable sets `B ⊆ P` with `μ P ≤ D * μ B`, a weight
`w` satisfying `⨍⁻_B w > t ≥ ⨍⁻_P w`, and the `(α, β)` `A_∞` condition on `B` with
`β < 1`, yields `(μ.withDensity w) P ≤ D * α⁻¹ * t * μ (B ∩ {((1 - β) / 2) * t < w})`
(including `α = 0`, where `0⁻¹ = ∞`). -/
theorem _root_.MeasurableSet.withDensity_le_of_aInfty_stopping {B P : Set X}
    (hB : MeasurableSet B) (hP : MeasurableSet P) (hBP : B ⊆ P)
    {D : ℝ≥0} {α β t : ℝ≥0∞} (hβ1 : β < 1) (hμP : μ P ≤ D * μ B)
    (hαβ : ∀ E : Set X, MeasurableSet E → E ⊆ B →
      μ E ≤ α * μ B → (μ.withDensity w) E ≤ β * (μ.withDensity w) B)
    (hgt : t < ⨍⁻ z in B, w z ∂μ) (hle : ⨍⁻ z in P, w z ∂μ ≤ t) :
    (μ.withDensity w) P ≤
      (D : ℝ≥0∞) * α⁻¹ * t * μ (B ∩ {z | ((1 - β) / 2) * t < w z}) := by
  set ν : Measure X := μ.withDensity w; set c : ℝ≥0∞ := (1 - β) / 2
  have hβc_lt : β + c < 1 := (ENNReal.add_lt_add_left (hβ1.trans ENNReal.one_lt_top).ne
    (ENNReal.half_lt_self (tsub_pos_of_lt hβ1).ne'
      (tsub_le_self.trans_lt ENNReal.one_lt_top).ne)).trans_eq (add_tsub_cancel_of_le hβ1.le)
  have hgt' : t < (∫⁻ z in B, w z ∂μ) / μ B := by rwa [setLAverage_eq] at hgt
  have hμB_fin : μ B ≠ ∞ := (ENNReal.div_pos_iff.mp (zero_le.trans_lt hgt')).2
  have hνB_gt : t * μ B < ν B := by
    rw [withDensity_apply _ hB]; exact ENNReal.mul_lt_of_lt_div hgt'
  have hμP_fin : μ P ≠ ∞ :=
    (hμP.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hμB_fin.lt_top)).ne
  have hνP : ν P ≤ t * μ P := by
    rw [withDensity_apply _ hP, ← measure_mul_setLAverage _ hμP_fin, mul_comm]
    exact mul_le_mul_left hle _
  have hνB_fin : ν B ≠ ∞ :=
    (((measure_mono hBP).trans hνP).trans_lt
      (ENNReal.mul_lt_top hgt.ne_top.lt_top hμP_fin.lt_top)).ne
  have hbig := hB.mul_measure_lt_inter_lt_of_aInfty hβc_lt hνB_fin hνB_gt hαβ
  have hμB_le : μ B ≤ α⁻¹ * μ (B ∩ {z | c * t < w z}) := by
    rw [← ENNReal.div_eq_inv_mul]
    exact ((ENNReal.lt_div_iff_mul_lt (.inr hμB_fin)
      (.inr (measure_pos_of_lt_setLAverage hgt).ne')).2 (mul_comm α _ ▸ hbig)).le
  calc ν P ≤ t * μ P := hνP
    _ ≤ t * ((D : ℝ≥0∞) * (α⁻¹ * μ (B ∩ {z | c * t < w z}))) := by
      gcongr; exact hμP.trans (by gcongr)
    _ = (D : ℝ≥0∞) * α⁻¹ * t * μ (B ∩ {z | c * t < w z}) := by ring

end Stopping

section Doubling

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable {μ : Measure X} {D Dw : ℝ≥0} {w : X → ℝ≥0∞}

/-- Single stopping-ball estimate: for a `D`-doubling measure `μ`, a weight `w` with
`Dw`-doubling `ν = μ.withDensity w`, and a ball `B = B(y, ρ)` with `⨍⁻_B w > t ≥ ⨍⁻_{2B} w`,
the `(α, β)` `A_∞` condition on `B` with `β < 1` yields
`ν (4B) ≤ Dw * D * α⁻¹ * t * μ (B ∩ {((1 - β) / 2) * t < w})`
(including `α = 0`, where `0⁻¹ = ∞`). -/
theorem withDensity_ball_four_mul_le_of_stopping_ball
    (hD : IsDoubling μ D) {α β t : ℝ≥0∞} (hβ1 : β < 1)
    (hDw : IsDoubling (μ.withDensity w) Dw) {y : X} {ρ : ℝ}
    (hαβ : ∀ E : Set X, MeasurableSet E → E ⊆ ball y ρ →
      μ E ≤ α * μ (ball y ρ) → (μ.withDensity w) E ≤ β * (μ.withDensity w) (ball y ρ))
    (hgt : t < ⨍⁻ z in ball y ρ, w z ∂μ) (hle : ⨍⁻ z in ball y (2 * ρ), w z ∂μ ≤ t) :
    (μ.withDensity w) (ball y (4 * ρ)) ≤
      (Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹ * t * μ (ball y ρ ∩ {z | ((1 - β) / 2) * t < w z}) := by
  have hρ : 0 < ρ := not_le.1 fun h ↦
    (measure_pos_of_lt_setLAverage hgt).ne' (by rw [ball_eq_empty.2 h, measure_empty])
  calc (μ.withDensity w) (ball y (4 * ρ))
      ≤ (Dw : ℝ≥0∞) * (μ.withDensity w) (ball y (2 * ρ)) := by
        simpa [show (2 : ℝ) * (2 * ρ) = 4 * ρ by ring] using hDw.measure_ball_two_mul_le y (2 * ρ)
    _ ≤ (Dw : ℝ≥0∞) * ((D : ℝ≥0∞) * α⁻¹ * t *
          μ (ball y ρ ∩ {z | ((1 - β) / 2) * t < w z})) := by
        gcongr
        exact measurableSet_ball.withDensity_le_of_aInfty_stopping measurableSet_ball
          (ball_subset_ball (by linarith)) hβ1 (hD.measure_ball_two_mul_le y ρ) hαβ hgt hle
    _ = (Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹ * t *
          μ (ball y ρ ∩ {z | ((1 - β) / 2) * t < w z}) := by ring

end Doubling

end TauCeti
