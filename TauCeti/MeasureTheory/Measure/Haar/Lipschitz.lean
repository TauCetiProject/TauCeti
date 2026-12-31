/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TauCeti.MeasureTheory.Function.LusinN.Basic
public import TauCeti.MeasureTheory.Measure.Hausdorff
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.LocallyNull
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Hausdorff measure and null-set transport under Lipschitz maps

A map from a finite-dimensional real normed space to one of at least the same dimension that is
Lipschitz on a set `s` sends `s` to a null set whenever `s` is null, for any additive Haar measures
on the source and the target. In dimension `d` the Hausdorff measure `μH[d]` is an additive Haar
measure, so every additive Haar measure is mutually absolutely continuous with it. Lipschitz maps
increase the Hausdorff `d`-measure by at most the factor `K ^ d`
(`LipschitzOnWith.hausdorffMeasure_image_le`), and a set of zero Hausdorff `d`-measure has zero
Hausdorff `d'`-measure for every `d' ≥ d`. The same factor `K ^ d` bounds the growth of the
normalized Euclidean Hausdorff measure `μHE[d]`, a constant multiple of `μH[d]`.
Inverse-Lipschitz maps on a parameter set give the reverse measure bound. Together these
bounds give null-set and almost-everywhere equivalences for bi-Lipschitz parametrizations,
for normalized Hausdorff measure and for additive Haar measure on the source. The raw
Hausdorff transport results are in `TauCeti.MeasureTheory.Measure.Hausdorff`.
No measurability of the parameter set or its image is required. One-sided a.e. transport
uses only Lipschitz control in the forward direction and inverse-Lipschitz control in reverse.

## Main statements

* `LipschitzOnWith.addHaar_image_eq_zero` — a map Lipschitz on a Haar-null set has a Haar-null
  image, from a finite-dimensional real normed space to one of at least the same dimension.
* `LipschitzOnWith.addHaar_image_le` — a `K`-Lipschitz self-map of a finite-dimensional real
  normed space increases every additive Haar measure by at most the factor `K ^ dim E`.
* `LipschitzOnWith.euclideanHausdorffMeasure_image_le` — a `K`-Lipschitz map increases `μHE[d]`
  by at most the factor `K ^ d`.
* `LipschitzOnWith.locallyIntegrable_indicator_image_of_antilipschitz` — for `f` bi-Lipschitz
  on a subset `s` of a finite-dimensional real inner product space, the indicator of a
  measurable image `f '' s` is locally integrable for normalized Hausdorff measure in the
  source dimension.
* `LipschitzOnWith.euclideanHausdorffMeasure_image_inter_cone_div_le` — for a map `K`-Lipschitz
  on a set in a `k`-dimensional inner product space, the `μHE[k]` measure of the image of the
  parameters in a thin cone `{v | |ψ v| ≤ t ‖v‖}` within the ball of radius `c r`, divided by the
  volume of the ball of radius `r`, is at most `K ^ k c ^ k` times the share of the cone in the
  unit ball.
* `AntilipschitzWith.le_euclideanHausdorffMeasure_image_of_domRestrict` — localized lower bound.
* `AntilipschitzWith.addHaar_preimage_le`, `AntilipschitzWith.map_addHaar_le_smul` — an
  inverse-Lipschitz self-map of `E` increases the Haar measure of preimages by at most
  `L ^ finrank ℝ E`, where `L` is the inverse-Lipschitz constant, so it pushes Haar measure forward
  to at most this multiple.
* `LipschitzOnWith.euclideanHausdorffMeasure_image_eq_zero_iff` — bi-Lipschitz null-set transport.
* `LipschitzOnWith.ae_euclideanHausdorffMeasure_image_iff` — bi-Lipschitz a.e. transport.
* `LipschitzOnWith.euclideanHausdorffMeasure_image_eq_zero_iff_addHaar`,
  `LipschitzOnWith.ae_euclideanHausdorffMeasure_exists_of_addHaar`, and
  `LipschitzOnWith.ae_image_iff_addHaar` — the corresponding source Haar-measure transport and
  equivalences.
* `LocallyLipschitzOn.hasLusinN` — a map locally Lipschitz on `s` sends every Haar-null subset
  of `s` to a Haar-null set when the source is finite-dimensional and the target has at least
  the same finite rank.
* `LipschitzOnWith.hasLusinN` — the same result for a single Lipschitz constant on `s`.
* `LocallyLipschitzOn.addHaar_inter_preimage_eq_zero_of_leftInvOn`,
  `LocallyLipschitzOn.ae_comp_of_leftInvOn` — for `φ : s → t` with a left inverse locally Lipschitz
  on `t`, from a space to one of at most the same dimension, preimages of Haar-null sets are
  Haar-null and almost-everywhere properties on `t` pull back along `φ`.
* `LocallyLipschitzOn.addHaar_inter_preimage_eq_zero_iff_of_leftInvOn` — for mutually inverse
  locally Lipschitz maps between spaces of equal dimension, exceptional null sets correspond in both
  directions.
-/

public section

open MeasureTheory MeasureTheory.Measure Module Set
open scoped NNReal ENNReal

namespace LipschitzOnWith

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- **Lipschitz maps preserve Haar-null sets.** If `f : E → F` is Lipschitz on a set `s` that is
null for an additive Haar measure `μ` on `E`, and `E` and `F` are finite-dimensional real normed
spaces with `finrank ℝ E ≤ finrank ℝ F`, then `f '' s` is null for every additive Haar measure `ν`
on `F`. -/
theorem addHaar_image_eq_zero (μ : Measure E) [IsAddHaarMeasure μ] (ν : Measure F)
    [IsAddHaarMeasure ν] (hdim : finrank ℝ E ≤ finrank ℝ F) {K : ℝ≥0} {f : E → F}
    {s : Set E} (hf : LipschitzOnWith K f s) (hs : μ s = 0) : ν (f '' s) = 0 := by
  -- With `d = finrank ℝ E`, `s` is `μH[d]`-null, hence so is its Lipschitz image; that image is
  -- then `μH[finrank ℝ F]`-null, and `ν` is absolutely continuous with respect to this measure.
  have hsE : μH[finrank ℝ E] s = 0 := absolutelyContinuous_isAddHaarMeasure _ μ hs
  have himage : μH[finrank ℝ E] (f '' s) = 0 := by
    simpa [hsE] using hf.hausdorffMeasure_image_le (finrank ℝ E).cast_nonneg
  exact absolutelyContinuous_isAddHaarMeasure ν μH[finrank ℝ F] <|
    nonpos_iff_eq_zero.1 ((hausdorffMeasure_mono (Nat.cast_le.2 hdim) _).trans_eq himage)

/-- **Lipschitz maps expand Haar measure by at most the dimension power of the constant.** If
`f : E → E` is `K`-Lipschitz on a subset `s` of a finite-dimensional real normed space `E`, then
`μ (f '' s) ≤ K ^ finrank ℝ E * μ s` for every additive Haar measure `μ`, and more generally for
every left-invariant measure that is finite on compact sets. Neither `s` nor its image needs to be
measurable. -/
theorem addHaar_image_le (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [μ.IsAddLeftInvariant]
    {K : ℝ≥0} {f : E → E} {s : Set E} (hf : LipschitzOnWith K f s) :
    μ (f '' s) ≤ (K : ℝ≥0∞) ^ finrank ℝ E * μ s := by
  -- `μ` is a constant multiple of the Haar measure `μH[finrank ℝ E]`.
  rw [isAddLeftInvariant_eq_smul μ μH[finrank ℝ E]]
  simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [mul_left_comm]
  gcongr
  simpa only [ENNReal.rpow_natCast] using hf.hausdorffMeasure_image_le (finrank ℝ E).cast_nonneg

variable {X Y : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- A map that is `K`-Lipschitz on `s` increases the `d`-dimensional Euclidean Hausdorff measure
of `s` by at most the factor `K ^ d`. -/
theorem euclideanHausdorffMeasure_image_le {K : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : LipschitzOnWith K f s) (d : ℕ) :
    μHE[d] (f '' s) ≤ (K : ℝ≥0∞) ^ d * μHE[d] s := by
  simp_rw [euclideanHausdorffMeasure_def, _root_.smul_apply, mul_smul_comm,
    ← ENNReal.rpow_natCast]
  gcongr
  exact hf.hausdorffMeasure_image_le d.cast_nonneg

/-- A measurable bi-Lipschitz image of a subset of a finite-dimensional real inner product
space has locally integrable indicator for normalized Hausdorff measure in the source
dimension. No finiteness of the parameter volume is required. -/
theorem locallyIntegrable_indicator_image_of_antilipschitz
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [MeasurableSpace U] [BorelSpace U] [MetricSpace W] [MeasurableSpace W] [BorelSpace W]
    {f : U → W} {s : Set U} {K L : ℝ≥0} (hf : LipschitzOnWith K f s)
    (hi : AntilipschitzWith L (s.domRestrict f)) (hm : MeasurableSet (f '' s)) :
    LocallyIntegrable ((f '' s).indicator (1 : W → ℝ)) μHE[finrank ℝ U] := by
  intro y
  let A := Metric.ball y 1
  refine ⟨A, Metric.ball_mem_nhds y zero_lt_one,
    (integrableOn_indicator_iff hm.nullMeasurableSet).mpr ?_⟩
  have hb : Bornology.IsBounded (s ∩ f ⁻¹' A) := by
    have hb' := (LipschitzWith.subtypeVal s).isBounded_image
      (hi.isBounded_preimage (Metric.isBounded_ball : Bornology.IsBounded A))
    rwa [domRestrict_eq, preimage_comp, Subtype.image_preimage_coe] at hb'
  have hle := (hf.mono (inter_subset_left : s ∩ f ⁻¹' A ⊆ s)).euclideanHausdorffMeasure_image_le
    (finrank ℝ U)
  rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume, image_inter_preimage] at hle
  exact integrableOn_const (hle.trans_lt (ENNReal.mul_lt_top (by finiteness)
    (hb.measure_lt_top (μ := volume)))).ne

/-- The normalized Hausdorff measure on the image of a Lipschitz map is dominated by its
pushforward from the source, with the Lipschitz constant raised to the Hausdorff degree. -/
theorem restrict_euclideanHausdorffMeasure_image_le_smul_map {K : ℝ≥0}
    {f : X → Y} {s : Set X} (hf : LipschitzOnWith K f s) (d : ℕ)
    (hs : NullMeasurableSet s μHE[d]) :
    μHE[d].restrict (f '' s) ≤ ((K : ℝ≥0∞) ^ d) • (μHE[d].restrict s).map f := by
  refine Measure.le_iff.2 fun t ht ↦ ?_
  rw [Measure.restrict_apply ht, smul_apply,
    Measure.map_apply_of_aemeasurable (hf.continuousOn.aemeasurable₀ hs) ht,
    Measure.restrict_apply₀' hs, smul_eq_mul]
  rw [← image_preimage_inter]
  exact (hf.mono inter_subset_right).euclideanHausdorffMeasure_image_le d

/-- An inverse with Lipschitz constant `K` bounds the pushforward of normalized Hausdorff
measure by the corresponding multiple of Hausdorff measure on the image. -/
theorem map_restrict_euclideanHausdorffMeasure_le_smul_of_leftInvOn {K : ℝ≥0}
    {f : X → Y} {g : Y → X} {s : Set X}
    (hg : LipschitzOnWith K g (f '' s)) (hgf : LeftInvOn g f s) (hf : ContinuousOn f s) (d : ℕ)
    (hs : NullMeasurableSet s μHE[d]) :
    (μHE[d].restrict s).map f ≤ ((K : ℝ≥0∞) ^ d) • μHE[d].restrict (f '' s) := by
  refine Measure.le_iff.2 fun t ht ↦ ?_
  rw [Measure.map_apply_of_aemeasurable (hf.aemeasurable₀ hs) ht,
    Measure.restrict_apply₀' hs, smul_apply, Measure.restrict_apply ht, smul_eq_mul]
  have himage : g '' (t ∩ f '' s) = f ⁻¹' t ∩ s := by
    rw [← image_preimage_inter]
    exact hgf.image_image' inter_subset_right
  rw [← himage]
  exact (hg.mono inter_subset_right).euclideanHausdorffMeasure_image_le d

end LipschitzOnWith

/-- If the inverse chart is `K`-Lipschitz on the target, the chart pushes volume on the
source forward to at most `K ^ d` times volume on the target in dimension `d`. -/
theorem OpenPartialHomeomorph.map_restrict_volume_le_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : OpenPartialHomeomorph E E) {K : ℝ≥0} (hi : LipschitzOnWith K e.symm e.target) :
    (volume.restrict e.source).map e ≤ (K : ℝ≥0∞) ^ finrank ℝ E • volume.restrict e.target := by
  have hi' : LipschitzOnWith K e.symm (e '' e.source) := e.image_source_eq_target.symm ▸ hi
  simpa only [InnerProductSpace.euclideanHausdorffMeasure_eq_volume, e.image_source_eq_target]
    using hi'.map_restrict_euclideanHausdorffMeasure_le_smul_of_leftInvOn e.leftInvOn
      e.continuousOn (finrank ℝ E) e.open_source.measurableSet.nullMeasurableSet

namespace LipschitzOnWith

open Metric Set

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Let `f` be `K`-Lipschitz on `s ⊆ E`, with `E` of dimension `k`. Take the parameters `u ∈ s`
with `u - u₀` in the part of a cone `|ψ v| ≤ t ‖v‖` in the closed ball of radius `c r`. The
`μHE[k]` measure of their image, divided by the volume of the ball of radius `r` in `E`, is at most
`K ^ k c ^ k` times the share of the cone in the unit ball. -/
theorem euclideanHausdorffMeasure_image_inter_cone_div_le {f : E → Y} {K : ℝ≥0} {s : Set E}
    (hf : LipschitzOnWith K f s) (u₀ : E) (ψ : E →L[ℝ] ℝ) (t : ℝ) {c r : ℝ} (hc : 0 < c)
    (hr : 0 < r) :
    μHE[finrank ℝ E]
        (f '' (s ∩ (fun u ↦ u - u₀) ⁻¹' (closedBall 0 (c * r) ∩ {v | |ψ v| ≤ t * ‖v‖}))) /
        volume (closedBall (0 : E) r) ≤
      (K : ℝ≥0∞) ^ finrank ℝ E * ENNReal.ofReal (c ^ finrank ℝ E) *
        volume (closedBall (0 : E) 1 ∩ {v | |ψ v| ≤ t * ‖v‖}) / volume (ball (0 : E) 1) := by
  set k := finrank ℝ E
  have hcr : 0 < c * r := by positivity
  have himage := (hf.mono (inter_subset_left (t := (fun u ↦ u - u₀) ⁻¹'
    (closedBall 0 (c * r) ∩ {v | |ψ v| ≤ t * ‖v‖})))).euclideanHausdorffMeasure_image_le k
  have hvol : μHE[k] (s ∩ (fun u ↦ u - u₀) ⁻¹' (closedBall 0 (c * r) ∩ {v | |ψ v| ≤ t * ‖v‖})) ≤
      ENNReal.ofReal ((c * r) ^ k) * volume (closedBall (0 : E) 1 ∩ {v | |ψ v| ≤ t * ‖v‖}) := by
    rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
      ← Measure.addHaar_closedBall_inter_setOf_abs_le_mul_norm volume ψ t hcr]
    refine (measure_mono inter_subset_right).trans_eq ?_
    simp only [sub_eq_add_neg]
    exact measure_preimage_add_right _ _ _
  rw [Measure.addHaar_closedBall _ _ hr.le]
  calc μHE[k] (f '' (s ∩ (fun u ↦ u - u₀) ⁻¹' (closedBall 0 (c * r) ∩ {v | |ψ v| ≤ t * ‖v‖}))) /
        (ENNReal.ofReal (r ^ k) * volume (ball (0 : E) 1))
      ≤ (K : ℝ≥0∞) ^ k * (ENNReal.ofReal ((c * r) ^ k) *
          volume (closedBall (0 : E) 1 ∩ {v | |ψ v| ≤ t * ‖v‖})) /
          (ENNReal.ofReal (r ^ k) * volume (ball (0 : E) 1)) := by
        gcongr
        exact himage.trans (by gcongr)
    _ = ENNReal.ofReal (r ^ k) * ((K : ℝ≥0∞) ^ k * ENNReal.ofReal (c ^ k) *
          volume (closedBall (0 : E) 1 ∩ {v | |ψ v| ≤ t * ‖v‖})) /
          (ENNReal.ofReal (r ^ k) * volume (ball (0 : E) 1)) := by
        rw [mul_pow, ENNReal.ofReal_mul (by positivity)]
        ac_rfl
    _ = _ := ENNReal.mul_div_mul_left _ _
          (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top

end LipschitzOnWith

namespace AntilipschitzWith

variable {X Y : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {L : ℝ≥0} {f : X → Y} {s : Set X}

/-- Inverse-Lipschitz control on `s` bounds its normalized Hausdorff measure by its image. -/
theorem le_euclideanHausdorffMeasure_image_of_domRestrict
    (hi : AntilipschitzWith L (s.domRestrict f)) (d : ℕ) :
    μHE[d] s ≤ (L : ℝ≥0∞) ^ d * μHE[d] (f '' s) := by
  simp_rw [euclideanHausdorffMeasure_def, _root_.smul_apply, mul_smul_comm,
    ← ENNReal.rpow_natCast]
  gcongr
  exact hi.le_hausdorffMeasure_image_of_domRestrict d.cast_nonneg

/-- An inverse-Lipschitz map bounds the normalized Hausdorff measure of its source set
by the measure of its image, with the inverse Lipschitz constant to the dimension. -/
theorem le_euclideanHausdorffMeasure_image (hf : AntilipschitzWith L f) (d : ℕ) (s : Set X) :
    μHE[d] s ≤ (L : ℝ≥0∞) ^ d * μHE[d] (f '' s) :=
  (hf.domRestrict s).le_euclideanHausdorffMeasure_image_of_domRestrict d

/-- Inverse-Lipschitz control pulls image-a.e. assertions back for normalized Hausdorff
measure, with no Lipschitz hypothesis on the parametrization. -/
theorem ae_euclideanHausdorffMeasure_of_image
    (hi : AntilipschitzWith L (s.domRestrict f)) (d : ℕ) {p : Y → Prop}
    (h : ∀ᵐ y ∂(μHE[d] : Measure Y), y ∈ f '' s → p y) :
    ∀ᵐ x ∂(μHE[d] : Measure X), x ∈ s → p (f x) := by
  simp only [ae_iff, euclideanHausdorffMeasure_def, _root_.smul_apply, ENNReal.smul_def,
    smul_eq_mul, mul_eq_zero, ENNReal.coe_eq_zero,
    addHaarScalarFactor_volume_hausdorffMeasure_ne_zero, false_or] at h ⊢
  exact hi.ae_hausdorffMeasure_of_image d.cast_nonneg h

section AddHaar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {f : E → E}

/-- **Preimages under inverse-Lipschitz maps.** If `f : E → E` is inverse-Lipschitz with constant
`L` on a finite-dimensional real normed space `E`, then `μ (f ⁻¹' s) ≤ L ^ finrank ℝ E * μ s` for
every left-invariant measure `μ` that is finite on compact sets. -/
theorem addHaar_preimage_le (hf : AntilipschitzWith L f) (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] [μ.IsAddLeftInvariant] (s : Set E) :
    μ (f ⁻¹' s) ≤ (L : ℝ≥0∞) ^ finrank ℝ E * μ s := by
  rw [isAddLeftInvariant_eq_smul μ μH[finrank ℝ E]]
  simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [mul_left_comm]
  gcongr
  simpa only [ENNReal.rpow_natCast] using
    hf.hausdorffMeasure_preimage_le (finrank ℝ E).cast_nonneg s

/-- **The pushforward of Haar measure under an inverse-Lipschitz map.** If `f : E → E` is measurable
and inverse-Lipschitz with constant `L`, it pushes `μ` forward to at most `L ^ finrank ℝ E • μ`. -/
theorem map_addHaar_le_smul (hf : AntilipschitzWith L f) (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] [μ.IsAddLeftInvariant] (hfm : AEMeasurable f μ) :
    μ.map f ≤ (L : ℝ≥0∞) ^ finrank ℝ E • μ :=
  Measure.le_iff.2 fun s hs => by
    rw [Measure.map_apply_of_aemeasurable hfm hs]
    exact hf.addHaar_preimage_le μ s

end AddHaar

end AntilipschitzWith

namespace LipschitzOnWith

variable {X Y : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {K L : ℝ≥0} {f : X → Y} {s : Set X}

/-- A bi-Lipschitz parametrization preserves and reflects normalized Hausdorff null sets.
Neither the source set nor its image needs to be measurable. -/
theorem euclideanHausdorffMeasure_image_eq_zero_iff
    (hf : LipschitzOnWith K f s) (hi : AntilipschitzWith L (s.domRestrict f)) (d : ℕ) :
    μHE[d] (f '' s) = 0 ↔ μHE[d] s = 0 := by
  simpa only [euclideanHausdorffMeasure_def, _root_.smul_apply, ENNReal.smul_def, smul_eq_mul,
    ENNReal.coe_eq_zero, mul_eq_zero,
    addHaarScalarFactor_volume_hausdorffMeasure_ne_zero, false_or] using
    hf.hausdorffMeasure_image_eq_zero_iff hi d.cast_nonneg

/-- Lipschitz maps send parameter-a.e. assertions to image-a.e. assertions for normalized
Hausdorff measure, without an injectivity hypothesis. -/
theorem ae_euclideanHausdorffMeasure_image (hf : LipschitzOnWith K f s) (d : ℕ)
    {p : Y → Prop} (h : ∀ᵐ x ∂(μHE[d] : Measure X), x ∈ s → p (f x)) :
    ∀ᵐ y ∂(μHE[d] : Measure Y), y ∈ f '' s → p y := by
  simp only [ae_iff, euclideanHausdorffMeasure_def, _root_.smul_apply, ENNReal.smul_def,
    smul_eq_mul, mul_eq_zero, ENNReal.coe_eq_zero,
    addHaarScalarFactor_volume_hausdorffMeasure_ne_zero, false_or] at h ⊢
  exact hf.ae_hausdorffMeasure_image d.cast_nonneg h

/-- Almost-everywhere assertions on a bi-Lipschitz image are equivalent to their pullbacks
for normalized Hausdorff measure, without measurability assumptions on the parameter set. -/
theorem ae_euclideanHausdorffMeasure_image_iff (hf : LipschitzOnWith K f s)
    (hi : AntilipschitzWith L (s.domRestrict f)) (d : ℕ) {p : Y → Prop} :
    (∀ᵐ y ∂(μHE[d] : Measure Y), y ∈ f '' s → p y) ↔
      ∀ᵐ x ∂(μHE[d] : Measure X), x ∈ s → p (f x) := by
  exact ⟨hi.ae_euclideanHausdorffMeasure_of_image d, hf.ae_euclideanHausdorffMeasure_image d⟩

/-- On a finite-dimensional real normed parameter space, the null-set correspondence for a
bi-Lipschitz parametrization also holds for any additive Haar measure on the source. -/
theorem euclideanHausdorffMeasure_image_eq_zero_iff_addHaar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → Y} {s : Set E}
    (hf : LipschitzOnWith K f s) (hi : AntilipschitzWith L (s.domRestrict f))
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    μHE[finrank ℝ E] (f '' s) = 0 ↔ μ s = 0 := by
  rw [hf.euclideanHausdorffMeasure_image_eq_zero_iff hi]
  exact ⟨fun h => Measure.absolutelyContinuous_isAddHaarMeasure μ μHE[finrank ℝ E] h,
    fun h => Measure.absolutelyContinuous_isAddHaarMeasure μHE[finrank ℝ E] μ h⟩

/-- A Lipschitz parametrization sends source-Haar-a.e. assertions to normalized
Hausdorff-a.e. assertions on its image, without requiring injectivity. -/
theorem ae_euclideanHausdorffMeasure_image_of_addHaar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → Y} {s : Set E}
    (hf : LipschitzOnWith K f s) (μ : Measure E) [μ.IsAddHaarMeasure] {p : Y → Prop}
    (h : ∀ᵐ x ∂μ, x ∈ s → p (f x)) :
    ∀ᵐ y ∂(μHE[finrank ℝ E] : Measure Y), y ∈ f '' s → p y :=
  hf.ae_euclideanHausdorffMeasure_image _
    ((Measure.absolutelyContinuous_isAddHaarMeasure μHE[finrank ℝ E] μ).ae_le h)

/-- A Lipschitz parametrization transports source-Haar-a.e. parameter assertions `p : E → Prop` to
normalized Hausdorff-a.e. existence of a good preimage in `s`, without requiring injectivity. -/
theorem ae_euclideanHausdorffMeasure_exists_of_addHaar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → Y} {s : Set E}
    (hf : LipschitzOnWith K f s) (μ : Measure E) [μ.IsAddHaarMeasure] {p : E → Prop}
    (h : ∀ᵐ x ∂μ, x ∈ s → p x) :
    ∀ᵐ y ∂(μHE[finrank ℝ E] : Measure Y), y ∈ f '' s → ∃ x ∈ s, f x = y ∧ p x :=
  hf.ae_euclideanHausdorffMeasure_image_of_addHaar μ
    (h.mono fun x hx hxs => ⟨x, hxs, rfl, hx hxs⟩)

/-- Inverse-Lipschitz control pulls normalized Hausdorff-a.e. assertions on the image
back to any source Haar measure, without requiring Lipschitz regularity. -/
theorem _root_.AntilipschitzWith.ae_addHaar_of_euclideanHausdorffMeasure_image
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → Y} {s : Set E}
    (hi : AntilipschitzWith L (s.domRestrict f)) (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : Y → Prop} (h : ∀ᵐ y ∂(μHE[finrank ℝ E] : Measure Y), y ∈ f '' s → p y) :
    ∀ᵐ x ∂μ, x ∈ s → p (f x) :=
  (Measure.absolutelyContinuous_isAddHaarMeasure μ μHE[finrank ℝ E]).ae_le
    (hi.ae_euclideanHausdorffMeasure_of_image _ h)

/-- A.e. assertions on a bi-Lipschitz image for normalized Hausdorff measure are equivalent
to their pullbacks for any additive Haar measure on a finite-dimensional parameter space. -/
theorem ae_image_iff_addHaar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → Y} {s : Set E}
    (hf : LipschitzOnWith K f s) (hi : AntilipschitzWith L (s.domRestrict f))
    (μ : Measure E) [μ.IsAddHaarMeasure] {p : Y → Prop} :
    (∀ᵐ y ∂(μHE[finrank ℝ E] : Measure Y), y ∈ f '' s → p y) ↔
      ∀ᵐ x ∂μ, x ∈ s → p (f x) := by
  exact ⟨hi.ae_addHaar_of_euclideanHausdorffMeasure_image μ,
    hf.ae_euclideanHausdorffMeasure_image_of_addHaar μ⟩

end LipschitzOnWith

section

open TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace F] {f : E → F} {s : Set E}

/-- With a finite-dimensional source and a target of at least the same finite rank,
it suffices to prove property (N) for finite-dimensional targets. For a subsingleton
source, positivity on open sets rules out every nonempty null set. -/
theorem TauCeti.hasLusinN_of_finiteDimensional_target_imp_hasLusinN
    {μ : Measure E} [μ.IsOpenPosMeasure] {ν : Measure F}
    (hdim : finrank ℝ E ≤ finrank ℝ F)
    (h : FiniteDimensional ℝ F → HasLusinN f s μ ν) : HasLusinN f s μ ν := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine hasLusinN_def.mpr fun t _ h0 ↦ ?_
    simp [(isOpen_discrete t).eq_empty_of_measure_zero h0]
  exact h (Module.finite_of_finrank_pos (Module.finrank_pos.trans_le hdim))

variable [BorelSpace E] [BorelSpace F]

/-- A map locally Lipschitz on `s` has Lusin's property (N) for additive Haar measures
if the target has at least the finite rank of the finite-dimensional source. -/
theorem LocallyLipschitzOn.hasLusinN (hf : LocallyLipschitzOn s f)
    (hdim : finrank ℝ E ≤ finrank ℝ F := by rfl)
    (μ : Measure E := by volume_tac) (ν : Measure F := by volume_tac)
    [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] : HasLusinN f s μ ν := by
  refine hasLusinN_of_finiteDimensional_target_imp_hasLusinN hdim fun _ ↦ ?_
  refine hasLusinN_def.mpr fun N hNs hN ↦ ?_
  refine TauCeti.measure_image_null_of_locally_null (HereditarilyLindelofSpace.isLindelof N)
    fun x hx ↦ ?_
  obtain ⟨K, v, hv, hfv⟩ := hf (hNs hx)
  exact ⟨N ∩ v, Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_mono x hNs hv),
    (hfv.mono inter_subset_right).addHaar_image_eq_zero μ ν hdim
      (measure_mono_null inter_subset_left hN)⟩

/-- A map Lipschitz on `s` has Lusin's property (N) for additive Haar measures
if the target has at least the finite rank of the finite-dimensional source. -/
theorem LipschitzOnWith.hasLusinN {K : ℝ≥0} (hf : LipschitzOnWith K f s)
    (hdim : finrank ℝ E ≤ finrank ℝ F := by rfl)
    (μ : Measure E := by volume_tac) (ν : Measure F := by volume_tac)
    [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] : HasLusinN f s μ ν :=
  hf.locallyLipschitzOn.hasLusinN hdim μ ν

end

namespace LocallyLipschitzOn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]
  {s : Set E} {t : Set F} {φ : E → F} {ψ : F → E}

omit [FiniteDimensional ℝ E] in
/-- An assertion holding at `ν`-almost every parameter of `t` holds at `φ τ` for `μ`-almost every
`τ ∈ s`, for a change of parameter `φ : s → t` with a left inverse `ψ` locally Lipschitz on `t`,
when `finrank ℝ F ≤ finrank ℝ E`. -/
theorem ae_comp_of_leftInvOn (hdim : finrank ℝ F ≤ finrank ℝ E) (hψ : LocallyLipschitzOn t ψ)
    (hst : MapsTo φ s t) (hinv : LeftInvOn ψ φ s) {p : F → Prop} (hp : ∀ᵐ u ∂ν, u ∈ t → p u) :
    ∀ᵐ τ ∂μ, τ ∈ s → p (φ τ) :=
  (hψ.hasLusinN hdim ν μ).ae_comp_of_leftInvOn hst hinv hp

omit [FiniteDimensional ℝ E] in
/-- The preimage, under a change of parameter `φ : s → t` with a left inverse `ψ` locally Lipschitz
on `t`, of a `ν`-null set is `μ`-null, when `finrank ℝ F ≤ finrank ℝ E`. -/
theorem addHaar_inter_preimage_eq_zero_of_leftInvOn (hdim : finrank ℝ F ≤ finrank ℝ E)
    (hψ : LocallyLipschitzOn t ψ) (hst : MapsTo φ s t) (hinv : LeftInvOn ψ φ s) {N : Set F}
    (hN : ν N = 0) : μ (s ∩ φ ⁻¹' N) = 0 := by
  rw [measure_eq_zero_iff_ae_notMem] at hN ⊢
  filter_upwards [hψ.ae_comp_of_leftInvOn μ ν hdim hst hinv (hN.mono fun _ hu _ ↦ hu)]
    with τ hτ hmem
  exact hτ hmem.1 hmem.2

/-- **Null sets correspond in both directions.** For mutually inverse changes of parameter
`φ : s → t` and `ψ : t → s`, both locally Lipschitz, between spaces of equal dimension,
`s ∩ φ ⁻¹' N` is `μ`-null exactly when `t ∩ N` is `ν`-null. -/
theorem addHaar_inter_preimage_eq_zero_iff_of_leftInvOn (hdim : finrank ℝ E = finrank ℝ F)
    (hφ : LocallyLipschitzOn s φ) (hψ : LocallyLipschitzOn t ψ) (hst : MapsTo φ s t)
    (hts : MapsTo ψ t s) (hinv : LeftInvOn ψ φ s) (hinv' : LeftInvOn φ ψ t) {N : Set F} :
    μ (s ∩ φ ⁻¹' N) = 0 ↔ ν (t ∩ N) = 0 := by
  constructor
  · intro h
    have hsub : t ∩ N ⊆ t ∩ ψ ⁻¹' (s ∩ φ ⁻¹' N) := fun u hu ↦
      ⟨hu.1, hts hu.1, by rw [mem_preimage, hinv' hu.1]; exact hu.2⟩
    exact measure_mono_null hsub
      (hφ.addHaar_inter_preimage_eq_zero_of_leftInvOn ν μ hdim.le hts hinv' h)
  · intro h
    have hsub : s ∩ φ ⁻¹' N ⊆ s ∩ φ ⁻¹' (t ∩ N) := fun τ hτ ↦ ⟨hτ.1, hst hτ.1, hτ.2⟩
    exact measure_mono_null hsub
      (hψ.addHaar_inter_preimage_eq_zero_of_leftInvOn μ ν hdim.ge hst hinv h)

end LocallyLipschitzOn
