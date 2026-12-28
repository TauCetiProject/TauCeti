/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Doubling
public import TauCeti.MeasureTheory.Integral.Average
import TauCeti.Data.Real.Supremum
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Covering.Vitali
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
* `TauCeti.IsDoubling.withDensity_ball_inter_lt_le_of_aInfty`: the level-set estimate. For
  doubling `μ` (`D`) and `μ.withDensity w` (`Dw`) with `w` a.e. measurable, `r < s ≤ R`,
  `μ (B(x₀, R)) < ∞` and `t` at least `D² * (2 * R / (s - r)) ^ (log₂ D)` times the average of `w`
  over `B(x₀, R)`, the `(α, β)` `A_∞` condition with `β < 1` on the balls inside `B(x₀, s)` bounds
  `(μ.withDensity w) (B(x₀, r) ∩ {t < w})` by
  `Dw * D * α⁻¹ * t * μ (B(x₀, s) ∩ {((1 - β) / 2) * t < w})`.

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

section LevelSet

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} {D Dw : ℝ≥0} {w : X → ℝ≥0∞}

/-- The Vitali step of the level-set estimate, for `D`-doubling `μ` and an a.e. measurable `w` with
`Dw`-doubling `ν = μ.withDensity w`. Let `T` be a measurable set that contains the balls
`B(y, 2 * a)` with `y ∈ S`, and let the `(α, β)` `A_∞` condition with `β < 1` hold on every ball
inside `T`. Suppose that every `y ∈ S` is the centre of a ball of radius at most `a` on which the
average of `w` exceeds `t`, while the averages over the balls `B(y, ρ)` with `a < ρ ≤ 2 * a` are at
most `t`. Then `S` lies in a measurable set `U` with
`ν U ≤ Dw * D * α⁻¹ * t * μ (T ∩ {((1 - β) / 2) * t < w})`. -/
private theorem exists_superset_withDensity_le_of_aInfty [TopologicalSpace.SeparableSpace X]
    (hD : IsDoubling μ D) (hDw : IsDoubling (μ.withDensity w) Dw) (hw : AEMeasurable w μ)
    {α β t : ℝ≥0∞} (hβ1 : β < 1) {S T : Set X} {a : ℝ} (hT : MeasurableSet T)
    (hST : ∀ y ∈ S, ball y (2 * a) ⊆ T)
    (hsmall : ∀ y ∈ S, ∃ ρ, 0 < ρ ∧ ρ ≤ a ∧ t < ⨍⁻ z in ball y ρ, w z ∂μ)
    (hlarge : ∀ y ∈ S, ∀ ρ, a < ρ → ρ ≤ 2 * a → ⨍⁻ z in ball y ρ, w z ∂μ ≤ t)
    (hαβ : ∀ (y : X) (ρ : ℝ), ball y ρ ⊆ T → ∀ E : Set X, MeasurableSet E → E ⊆ ball y ρ →
      μ E ≤ α * μ (ball y ρ) → (μ.withDensity w) E ≤ β * (μ.withDensity w) (ball y ρ)) :
    ∃ U, MeasurableSet U ∧ S ⊆ U ∧ (μ.withDensity w) U ≤
      (Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹ * t * μ (T ∩ {z | ((1 - β) / 2) * t < w z}) := by
  choose! ρ hρ hρle using fun y hy ↦
    Real.exists_lt_and_forall_mul_le one_lt_two (hsmall y hy) (hlarge y hy)
  set c := (Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹ * t
  set A := {z | ((1 - β) / 2) * t < w z}
  have hF {B : Set X} (hB : MeasurableSet B) :
      ∫⁻ z in B, A.indicator (fun _ ↦ c) z ∂μ = c * μ (B ∩ A) := by
    rw [lintegral_indicator_const₀ (nullMeasurableSet_lt aemeasurable_const hw.restrict),
      Measure.restrict_apply' hB, inter_comm]
  have hsub (y : X) (hy : y ∈ S) : ball y (ρ y) ⊆ T :=
    (ball_subset_ball (by linarith [(hρ y hy).1, (hρ y hy).2.1])).trans (hST y hy)
  obtain ⟨U, hU, hSU, hle⟩ := exists_superset_setLIntegral_le (μ := μ) (G := w)
    (F := A.indicator fun _ ↦ c) (fun y hy ↦ ⟨(hρ y hy).1, (hρ y hy).2.1⟩) hsub fun y hy ↦ by
      rw [hF measurableSet_ball, ← withDensity_apply _ measurableSet_ball]
      exact withDensity_ball_four_mul_le_of_stopping_ball hD hβ1 hDw (hαβ y _ (hsub y hy))
        (hρ y hy).2.2 (hρle y hy _ le_rfl (by linarith [(hρ y hy).2.1]))
  exact ⟨U, hU, hSU, by rwa [hF hT, ← withDensity_apply _ hU] at hle⟩

/-- **Level-set estimate.** Let `μ` be `D`-doubling and finite on `B(x₀, R)`, let `w` be an a.e.
measurable weight for which `ν = μ.withDensity w` is `Dw`-doubling, and let `r < s ≤ R`. Suppose
that the `(α, β)` `A_∞` condition with `β < 1` holds on every ball inside `B(x₀, s)`, and that
`D² * (2 * R / (s - r)) ^ (log₂ D) * ⨍⁻_{B(x₀, R)} w ≤ t`. Then
`ν (B(x₀, r) ∩ {t < w}) ≤ Dw * D * α⁻¹ * t * μ (B(x₀, s) ∩ {((1 - β) / 2) * t < w})`
(including `α = 0`, where `0⁻¹ = ∞`). -/
theorem IsDoubling.withDensity_ball_inter_lt_le_of_aInfty (hD : IsDoubling μ D)
    (hDw : IsDoubling (μ.withDensity w) Dw) (hw : AEMeasurable w μ) {α β t : ℝ≥0∞} (hβ1 : β < 1)
    {x₀ : X} {r s R : ℝ} (hrs : r < s) (hsR : s ≤ R) (hR : μ (ball x₀ R) ≠ ∞)
    (hαβ : ∀ (y : X) (ρ : ℝ), ball y ρ ⊆ ball x₀ s → ∀ E : Set X, MeasurableSet E →
      E ⊆ ball y ρ → μ E ≤ α * μ (ball y ρ) →
        (μ.withDensity w) E ≤ β * (μ.withDensity w) (ball y ρ))
    (ht : ENNReal.ofReal (D ^ 2 * (2 * R / (s - r)) ^ Real.logb 2 D) *
      ⨍⁻ z in ball x₀ R, w z ∂μ ≤ t) :
    (μ.withDensity w) (ball x₀ r ∩ {z | t < w z}) ≤
      (Dw : ℝ≥0∞) * (D : ℝ≥0∞) * α⁻¹ * t * μ (ball x₀ s ∩ {z | ((1 - β) / 2) * t < w z}) := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  rcases eq_or_ne t ∞ with rfl | htop
  · simp
  have hR0 : 0 < R := by linarith
  have := hD.isOpenPosMeasure hμ
  have := hD.isLocallyFiniteMeasure_of_measure_ball_ne_top hR0 hR
  -- Off-centre growth: `B(x₀, R)` against the balls of radius `(s - r) / 2` with centre in it.
  have hgrowth (y : X) (hy : y ∈ ball x₀ R) :=
    hD.measure_ball_le_sq_mul_div_rpow_logb_mul_of_mem_closedBall (half_pos (sub_pos.2 hrs))
      (by linarith : (s - r) / 2 ≤ R) (ball_subset_closedBall hy)
  simp only [show R / ((s - r) / 2) = 2 * R / (s - r) by field_simp] at hgrowth
  set K : ℝ≥0∞ := ENNReal.ofReal (D ^ 2 * (2 * R / (s - r)) ^ Real.logb 2 D)
  -- The average of `w` over `B(x₀, R)` is finite, so `μ.withDensity w` is locally finite.
  have hν : (μ.withDensity w) (ball x₀ R) ≠ ∞ := by
    have hK : K ≠ 0 := fun h ↦ (measure_ball_pos μ x₀ hR0).ne' <| nonpos_iff_eq_zero.1 <|
      (hgrowth x₀ (mem_ball_self hR0)).trans (by simp [h])
    rw [withDensity_apply _ measurableSet_ball, ← measure_mul_setLAverage _ hR]
    exact ENNReal.mul_ne_top hR
      (ENNReal.lt_top_of_mul_ne_top_right (ne_top_of_le_ne_top htop ht) hK).ne
  have := hDw.isLocallyFiniteMeasure_of_measure_ball_ne_top hR0 hν
  have := isUnifLocDoublingMeasure_of_isDoubling hD
  have := secondCountableTopology_of_isDoubling hD
  have hsub (y : X) (hy : y ∈ ball x₀ r) : ball y (2 * ((s - r) / 2)) ⊆ ball x₀ s :=
    ball_subset_ball' (by linarith [mem_ball.1 hy])
  obtain ⟨U, -, hSU, hU⟩ := exists_superset_withDensity_le_of_aInfty hD hDw hw hβ1
    (S := {y ∈ ball x₀ r | ∃ ρ, 0 < ρ ∧ ρ ≤ (s - r) / 2 ∧ t < ⨍⁻ z in ball y ρ, w z ∂μ})
    measurableSet_ball (fun y hy ↦ hsub y hy.1) (fun y hy ↦ hy.2) (fun y hy ρ h1 h2 ↦ by
      -- The averages over the balls of radius between `(s - r) / 2` and `s - r` are at most `t`.
      refine (setLAverage_le_div_mul_setLAverage_of_subset (((ball_subset_ball h2).trans
        (hsub y hy.1)).trans (ball_subset_ball hsR)) hR).trans (le_trans ?_ ht)
      gcongr
      exact ENNReal.div_le_of_le_mul ((hgrowth y (ball_subset_ball (by linarith) hy.1)).trans
        (by gcongr))) hαβ
  -- By Lebesgue's differentiation theorem, almost every point of the level set lies in `U`.
  refine (measure_mono_ae ?_).trans hU
  filter_upwards [withDensity_absolutelyContinuous μ w
    (IsUnifLocDoublingMeasure.ae_tendsto_setLAverage_ball μ hw)] with y hy ⟨hyr, hyt⟩
  obtain ⟨ρ, h1, h2, h3⟩ := ((hy.eventually (lt_mem_nhds hyt)).and
    (Filter.eventually_mem_set.2 (Ioo_mem_nhdsGT (half_pos (sub_pos.2 hrs))))).exists
  exact hSU ⟨hyr, ρ, h2, h3.le, h1⟩

end LevelSet

end TauCeti
