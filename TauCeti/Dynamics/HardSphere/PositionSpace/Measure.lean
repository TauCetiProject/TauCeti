/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.PositionSpace

/-!
# Volume of a flat position space

Local volume preservation identifies small balls with Euclidean balls and makes
small spheres null. The position measure is regular additive Haar measure, and
free transport preserves it.
-/

public section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace TauCeti.HardSphere.FlatPositionSpace

variable {d : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X]
  [BorelSpace X] [flat : FlatPositionSpace d X]

/-- The short lift is Borel measurable. -/
@[fun_prop]
theorem measurable_shortLift : Measurable (shortLift (d := d) (X := X)) := by
  classical
  let B : Set X := Metric.eball 0 (radius d X)
  let z : X → EuclideanSpace ℝ (Fin d) := fun _ ↦ 0
  have hm : Measurable (B.piecewise (shortLift (d := d)) z) :=
    continuousOn_shortLift.measurable_piecewise continuousOn_const
      Metric.isOpen_eball.measurableSet
  convert hm using 1
  funext x
  by_cases hx : x ∈ B
  · rw [piecewise_eq_of_mem (s := B) (f := shortLift (d := d)) (g := z) hx]
  · rw [piecewise_eq_of_notMem (s := B) (f := shortLift (d := d)) (g := z) hx]
    exact shortLift_eq_zero_of_radius_le (by
      simpa [B, Metric.mem_eball, edist_dist, dist_eq_norm, ofReal_norm] using hx)

/-- The cover preserves volume between the open injectivity balls of the Euclidean
cover and the position space. -/
theorem measurePreserving_cover_restrict :
    MeasurePreserving (cover (d := d) (X := X))
      (volume.restrict (Metric.eball 0 (radius d X)))
      (volume.restrict (Metric.eball 0 (radius d X))) := by
  have hm := (lipschitzWith_cover (d := d) (X := X)).continuous.measurable
  refine ⟨hm, Measure.ext fun T hT ↦ ?_⟩
  rw [Measure.map_apply hm hT, Measure.restrict_apply (hm hT), Measure.restrict_apply hT]
  have he := image_eball_cover (X := X) (0 : EuclideanSpace ℝ (Fin d)) (r := radius d X) le_rfl
  rw [map_zero] at he
  rw [← he, ← image_preimage_inter]
  exact (volume_image_cover _ ((hm hT).inter Metric.isOpen_eball.measurableSet) <| by
    rw [← eball_zero_eq]
    exact inter_subset_right).symm

/-- Balls up to the injectivity radius have the volume of the corresponding Euclidean ball. -/
theorem volume_eball_eq (x : X) {r : ℝ≥0∞} (hr : r ≤ radius d X) :
    volume (Metric.eball x r) = volume (Metric.eball (0 : EuclideanSpace ℝ (Fin d)) r) := by
  have := isAddLeftInvariant_volume (d := d) (X := X)
  have hp : (x + ·) ⁻¹' Metric.eball x r = Metric.eball (0 : X) r := by
    ext y
    simp [Metric.mem_eball, edist_dist, dist_eq_norm]
  rw [← measure_preimage_add volume x (Metric.eball x r), hp]
  rw [← (cover (d := d) (X := X)).map_zero, ← image_eball_cover 0 hr]
  have hsub : Metric.eball (0 : EuclideanSpace ℝ (Fin d)) r ⊆
      {a | ENNReal.ofReal ‖a‖ < radius d X} := by
    rw [← eball_zero_eq]
    exact Metric.eball_subset_eball hr
  exact volume_image_cover _ Metric.isOpen_eball.measurableSet hsub

/-- The metric-ball version of the local volume identity. -/
theorem volume_ball_eq (x : X) {r : ℝ} (hr : ENNReal.ofReal r ≤ radius d X) :
    volume (Metric.ball x r) = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) := by
  simpa only [Metric.eball_ofReal] using volume_eball_eq x hr

/-- A closed ball strictly inside the injectivity radius has the Euclidean closed-ball volume. -/
theorem volume_closedBall_eq (x : X) {r : ℝ} (hr : ENNReal.ofReal r < radius d X) :
    volume (Metric.closedBall x r) =
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) := by
  have := isAddLeftInvariant_volume (d := d) (X := X)
  have hp : (x + ·) ⁻¹' Metric.closedBall x r = Metric.closedBall (0 : X) r := by
    ext y
    simp [Metric.mem_closedBall, dist_eq_norm]
  have hsmall : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆
      {a | ENNReal.ofReal ‖a‖ < radius d X} := fun a ha ↦
    (ENNReal.ofReal_le_ofReal
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using ha)).trans_lt hr
  have himage : (cover (d := d) (X := X)) '' Metric.closedBall 0 r = Metric.closedBall 0 r := by
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      rwa [Metric.mem_closedBall, dist_zero_right, norm_cover_eq (hsmall ha), ← dist_zero_right,
        ← Metric.mem_closedBall]
    · intro hy
      have hy' : ‖y‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
      obtain ⟨a, hay, ha⟩ := exists_lift (d := d) y ((ENNReal.ofReal_le_ofReal hy').trans_lt hr)
      exact ⟨a, by rwa [Metric.mem_closedBall, dist_zero_right, ha], hay⟩
  rw [← measure_preimage_add volume x (Metric.closedBall x r), hp, ← himage,
    volume_image_cover _ Metric.isClosed_closedBall.measurableSet hsmall]

/-- Spheres of positive radius below the injectivity radius have volume zero. -/
theorem volume_sphere_eq_zero (x : X) {r : ℝ} (hr0 : 0 < r)
    (hr : ENNReal.ofReal r < radius d X) : volume (Metric.sphere x r) = 0 := by
  have := isAddLeftInvariant_volume (d := d) (X := X)
  have hp : (x + ·) ⁻¹' Metric.sphere x r = Metric.sphere (0 : X) r := by
    ext y
    simp
  have hnorm (a : EuclideanSpace ℝ (Fin d)) (ha : a ∈ Metric.sphere 0 r) : ‖a‖ = r := by
    simpa only [Metric.mem_sphere, dist_zero_right] using ha
  have himage : (cover (d := d) (X := X)) '' Metric.sphere 0 r = Metric.sphere 0 r := by
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [Metric.mem_sphere, dist_zero_right,
        norm_cover_eq ((hnorm a ha).symm ▸ hr), hnorm a ha]
    · intro hy
      have hy' : ‖y‖ = r := by simpa only [Metric.mem_sphere, dist_zero_right] using hy
      obtain ⟨a, hay, ha⟩ := exists_lift (d := d) y (hy'.symm ▸ hr)
      exact ⟨a, by rw [Metric.mem_sphere, dist_zero_right, ha, hy'], hay⟩
  have hsmall : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) r ⊆
      {a | ENNReal.ofReal ‖a‖ < radius d X} := by
    intro a ha
    rwa [mem_ofPred_eq, hnorm a ha]
  rw [← measure_preimage_add volume x (Metric.sphere x r), hp, ← himage,
    volume_image_cover _ Metric.isClosed_sphere.measurableSet hsmall]
  exact addHaar_sphere_of_ne_zero volume 0 hr0.ne'

include flat in
/-- The position measure is additive Haar measure. -/
theorem isAddHaarMeasure_volume : IsAddHaarMeasure (volume : Measure X) := by
  have hinv := isAddLeftInvariant_volume (d := d) (X := X)
  obtain ⟨s, hs0, hsρ⟩ := exists_between (radius_pos (d := d) (X := X))
  have hsFin : s ≠ ∞ := ne_top_of_lt hsρ
  have hloc : IsLocallyFiniteMeasure (volume : Measure X) := ⟨fun x ↦ by
    refine ⟨Metric.eball x s, Metric.eball_mem_nhds _ hs0, ?_⟩
    rw [volume_eball_eq x hsρ.le, ← ENNReal.ofReal_toReal hsFin, Metric.eball_ofReal]
    exact measure_ball_lt_top⟩
  have hopen : IsOpenPosMeasure (volume : Measure X) := by
    constructor
    rintro U hU ⟨x, hx⟩
    obtain ⟨r, hr0, hrU⟩ := EMetric.isOpen_iff.1 hU x hx
    have hball := volume_eball_eq x (min_le_right r (radius d X))
    have hpos : 0 < volume (Metric.eball x (min r (radius d X))) := by
      rw [hball]
      exact Metric.isOpen_eball.measure_pos volume
        ⟨0, Metric.mem_eball_self (lt_min hr0 (radius_pos (d := d) (X := X)))⟩
    exact (hpos.trans_le (measure_mono
      ((Metric.eball_subset_eball (min_le_left _ _)).trans hrU))).ne'
  exact
    { toIsFiniteMeasureOnCompacts := inferInstance
      toIsAddLeftInvariant := hinv
      toIsOpenPosMeasure := hopen }

include flat in
/-- The position measure is σ-finite. -/
theorem sigmaFinite_volume : SigmaFinite (volume : Measure X) := by
  have := isAddHaarMeasure_volume (d := d) (X := X)
  infer_instance

include flat in
/-- Bounded sets have finite position measure. -/
theorem volume_lt_top_of_isBounded {s : Set X} (hs : Bornology.IsBounded s) :
    volume s < ∞ := by
  have := isAddHaarMeasure_volume (d := d) (X := X)
  exact hs.measure_lt_top

include flat in
/-- The position measure is regular. -/
theorem regular_volume : Regular (volume : Measure X) := by
  have := isAddHaarMeasure_volume (d := d) (X := X)
  have := secondCountableTopology_of_cover (d := d) (X := X)
  infer_instance

/-- Free transport at fixed time and velocity preserves the position measure. -/
theorem measurePreserving_freeTransport (t : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (freeTransport (X := X) t v) volume volume := by
  have := isAddLeftInvariant_volume (d := d) (X := X)
  have h : (freeTransport (X := X) t v : X → X) = (· + cover (t • v)) :=
    funext (freeTransport_apply t v)
  rw [h]
  exact measurePreserving_add_right (volume : Measure X) (cover (t • v))

end TauCeti.HardSphere.FlatPositionSpace
