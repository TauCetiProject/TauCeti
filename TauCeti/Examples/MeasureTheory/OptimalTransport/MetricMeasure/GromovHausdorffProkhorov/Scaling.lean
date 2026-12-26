/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Scaling

/-!
# Worked examples: scaling and the Gromov–Hausdorff–Prokhorov distance

* The constant `max a 1` of `DenseRange.ghpEDist_map_map_le_max_mul_of_edist_eq_mul` cannot be
  lowered for `0 < a ≤ 1`: on the real line, some pairs of measures are at the same positive
  distance before and after scaling by `a`.
* The intervals `[0, a]` and `[0, b]` with the point mass at `0`, which are `[0, 1]` scaled by `a`
  and by `b`, are at distance at most `|a - b|`.
* Scaling by `1` keeps the measured-isometry class when the scaling map is onto, and `[0, 1]` scaled
  by `1` is not measured-isometric to a point.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Examples.GromovHausdorffProkhorov

/-! ### The constant `max a 1` -/

-- For `0 < a ≤ 1` and masses `t ≤ s` with `s + t = 1` and `2 * t ≤ a`, the point mass at `0` and
-- the measure with masses `s` at `0` and `t` at `1` are at distance `t` on the line, before and
-- after the surjection `x ↦ a * x`, which multiplies all distances by `a`.
example {a : ℝ≥0} (ha₀ : a ≠ 0) (ha₁ : a ≤ 1) {s t : ℝ≥0∞} (hst : s + t = 1) (hts : t ≤ s)
    (hta : 2 * t ≤ a) :
    Function.Surjective (fun x : ℝ ↦ a * x) ∧
      (∀ x x' : ℝ, edist (a * x) (a * x') = a * edist x x') ∧
      ghpEDist (Measure.dirac (0 : ℝ)) (s • Measure.dirac (0 : ℝ) + t • Measure.dirac 1) = t ∧
      ghpEDist ((Measure.dirac (0 : ℝ)).map fun x : ℝ ↦ a * x)
        ((s • Measure.dirac (0 : ℝ) + t • Measure.dirac 1).map fun x : ℝ ↦ a * x) = t := by
  have hga (x x' : ℝ) : edist (a * x) (a * x') = a * edist x x' := by
    simp [edist_dist, ENNReal.ofReal_mul]
  have h01 : edist (0 : ℝ) 1 = 1 := by simp [edist_dist]
  have hgm : Measurable fun x : ℝ ↦ a * x := measurable_const_mul _
  refine ⟨mul_left_surjective₀ (by exact_mod_cast ha₀), hga, ?_, ?_⟩
  · exact ghpEDist_dirac_smul_dirac_add_smul_dirac hst hts
      (hta.trans (h01 ▸ ENNReal.coe_le_one_iff.2 ha₁))
  · rw [Measure.map_add _ _ hgm, Measure.map_smul _ hgm.aemeasurable,
      Measure.map_smul _ hgm.aemeasurable, Measure.map_dirac' hgm, Measure.map_dirac' hgm]
    exact ghpEDist_dirac_smul_dirac_add_smul_dirac hst hts (by rwa [hga, h01, mul_one])

-- The masses `3/4` and `1/4`, for points at distance at least `1/2`: the distance is `1/4`.
example {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {p q : X}
    (hpq : 2⁻¹ ≤ dist p q) :
    ghpEDist (Measure.dirac p)
      (ENNReal.ofReal (3 / 4) • Measure.dirac p + ENNReal.ofReal (1 / 4) • Measure.dirac q) =
        ENNReal.ofReal (1 / 4) := by
  refine ghpEDist_dirac_smul_dirac_add_smul_dirac ?_ (ENNReal.ofReal_le_ofReal (by norm_num)) ?_
  · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  · rw [edist_dist, two_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ### Intervals -/

-- `([0, 1], δ₀)` scaled by `a` and by `b`: the intervals `[0, a]` and `[0, b]`, with the point mass
-- at `0`, are at distance at most `|a - b|`.
example {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ghpDist (Measure.dirac (⟨0, left_mem_Icc.2 ha⟩ : Icc 0 a))
      (Measure.dirac (⟨0, left_mem_Icc.2 hb⟩ : Icc 0 b)) ≤ |a - b| := by
  have hm {c : ℝ} (hc : 0 ≤ c) : MapsTo (c * ·) (Icc 0 1) (Icc 0 c) := fun x hx ↦
    ⟨mul_nonneg hc hx.1, mul_le_of_le_one_right hc hx.2⟩
  have hs {c : ℝ} (hc : 0 ≤ c) : Function.Surjective (hm hc).restrict :=
    (hm hc).restrict_surjective_iff.2
      (by rw [SurjOn, image_mul_left_Icc hc zero_le_one, mul_zero, mul_one])
  have hmeas {c : ℝ} (hc : 0 ≤ c) : Measurable (hm hc).restrict :=
    ((continuous_const_mul c).restrict (hm hc)).measurable
  have hdist {c : ℝ} (hc : 0 ≤ c) (x x' : Icc (0 : ℝ) 1) :
      dist ((hm hc).restrict _ _ _ x) ((hm hc).restrict _ _ _ x') = c * dist x x' := by
    simp [Subtype.dist_eq, abs_of_nonneg hc]
  have hdiam : Metric.diam (univ : Set (Icc (0 : ℝ) 1)) = 1 := by
    rw [← isometry_subtypeVal.diam_range, Subtype.range_coe, Real.diam_Icc zero_le_one, sub_zero]
  have h := (hs ha).denseRange.ghpDist_map_map_le_abs_sub_mul_diam (hs hb).denseRange
    (μ := Measure.dirac ⟨0, left_mem_Icc.2 zero_le_one⟩) (hmeas ha).aemeasurable
    (hmeas hb).aemeasurable (hdist ha) (hdist hb)
  rw [Measure.map_dirac' (hmeas ha), Measure.map_dirac' (hmeas hb), hdiam, mul_one] at h
  convert h using 3 <;> exact Subtype.ext (by simp)

/-! ### The factor `1` -/

-- Scaling by `1` along a surjection keeps the measured-isometry class. Dense range would not do:
-- the inclusion of `ℚ` in `ℝ` multiplies distances by `1`, but `ℚ` and `ℝ` are not isometric.
example {X X' : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MetricSpace X'] [MeasurableSpace X'] [BorelSpace X'] {μ : Measure X} {g : X → X'}
    (hg : Function.Surjective g) (hgm : AEMeasurable g μ)
    (hg1 : ∀ x x', edist (g x) (g x') = 1 * edist x x') : AreMeasuredIsometric μ (μ.map g) := by
  simpa using (AreMeasuredIsometric.refl μ).map_of_edist_eq_mul Function.surjective_id hg
    aemeasurable_id hgm (by simp) hg1

-- `([0, 1], δ₀)` scaled by `1` is not measured-isometric to a point.
example {X : Type*} [MetricSpace X] [MeasurableSpace X] {g : Icc (0 : ℝ) 1 → X}
    (hg1 : ∀ x x', dist (g x) (g x') = 1 * dist x x') :
    ¬ AreMeasuredIsometric ((Measure.dirac 0).map g) (Measure.dirac ()) := by
  intro h
  obtain ⟨e, -⟩ := areMeasuredIsometric_iff.1 h
  have h01 := hg1 0 1
  rw [e.injective (Subsingleton.elim (e (g 0)) (e (g 1))), dist_self, Subtype.dist_eq] at h01
  norm_num at h01

end TauCeti.Examples.GromovHausdorffProkhorov
