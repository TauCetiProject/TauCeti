/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Function.Coarea.Eilenberg
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Polar integration against Hausdorff measure on spheres

Let `E` be a nontrivial real inner product space of dimension `n`. This file proves the polar
integration formula with respect to the normalized `(n - 1)`-dimensional Hausdorff measure
`μHE[n - 1]` on spheres:

`∫ x, f x = ∫ r in (0, ∞), ∫ y in sphere c r, f y ∂μHE[n - 1]`.

No radial Jacobian appears: the factor `r ^ (n - 1)` of polar coordinates is absorbed into the
Hausdorff measure of the sphere of radius `r`. The nonnegative version holds for every measurable
function and allows infinite integrals. For an integrable function, almost every sphere carries an
integrable restriction, the sphere integrals are integrable in the radius, and the Bochner formula
holds. The ball versions integrate over the radii `r ∈ (0, R)`.

Slicing by spheres is compatible with null sets: a Lebesgue-null set meets almost every sphere in
a Hausdorff-null set, so a.e. equal sets have the same spherical slices for almost every radius.
For a Lebesgue-measurable set `s` the volume `m(r) = volume (s ∩ ball c r)` is therefore the
integral of the slice measures `μHE[n - 1] (s ∩ sphere c ρ)` over `ρ ∈ (0, r)`, and by Lebesgue's
differentiation theorem on the line

`m'(r) = μHE[n - 1] (s ∩ sphere c r)` for almost every `r`.

The mean of a function over `sphere c r` is its integral divided by the area `n ω_n rⁿ⁻¹` of the
sphere, where `ω_n` is the volume of the unit ball. Locally integrable functions on `E` have locally
integrable spherical means on `(0, ∞)`.

More generally, the integral of a locally integrable function over `ball c r` has derivative its
integral over `sphere c r` at almost every radius. This identifies the growth rate of the volume in
balls appearing in density estimates for sets of finite perimeter with a boundary measure.

The inputs are the polar decomposition of volume, Mathlib's
`MeasureTheory.Measure.measurePreserving_homeomorphUnitSphereProd` and its integral forms such
as `TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi`, the identification of its surface
measure with Hausdorff measure, `TauCeti.euclideanHausdorffMeasure_restrict_sphere`, and
the rescaling of Hausdorff measure on spheres,
`TauCeti.euclideanHausdorffMeasure_restrict_sphere_eq_smul_map`. Null spherical slices come from
Eilenberg's inequality for the distance to the centre,
`LipschitzOnWith.ae_euclideanHausdorffMeasure_inter_preimage_eq_zero`, and the radial derivatives
from Mathlib's Lebesgue differentiation theorem on the line,
`LocallyIntegrable.ae_hasDerivAt_integral`.

## Main results

* `TauCeti.setIntegral_sphere_eq_smul_integral_toSphere`: integration against Hausdorff measure on
  `sphere c r` is integration against `volume.toSphere` on the unit sphere, scaled by
  `r ^ (n - 1)`.
* `TauCeti.lintegral_eq_lintegral_Ioi_setLIntegral_sphere`,
  `TauCeti.setLIntegral_ball_eq_lintegral_Ioo_setLIntegral_sphere`: nonnegative polar integration
  over the whole space and over balls.
* `TauCeti.ae_integrableOn_sphere`, `TauCeti.integrableOn_Ioi_setIntegral_sphere`: integrability on
  almost every sphere and of the sphere integrals.
* `TauCeti.setAverage_sphere_eq`: the mean over `sphere c r` is the integral divided by the area
  of the sphere.
* `TauCeti.locallyIntegrableOn_Ioi_setAverage_sphere`: local integrability in the radius of the
  spherical means of a locally integrable function.
* `TauCeti.integral_eq_integral_Ioi_setIntegral_sphere`,
  `TauCeti.setIntegral_ball_eq_integral_Ioo_setIntegral_sphere`,
  `TauCeti.setIntegral_ball_sdiff_closedBall_eq_integral_Ioo_setIntegral_sphere`: Bochner polar
  integration over the whole space, over balls, and over spherical shells.
* `ContinuousOn.setIntegral_sphere`: continuity in the radius of sphere integrals of a function
  continuous on a closed spherical shell.
* `TauCeti.integral_fun_norm_eq_roundSphereVolume_smul`: Mathlib's polar coordinates for radial
  integrands on an `n`-dimensional inner product space, with the explicit constant
  `|Sⁿ⁻¹| = TauCeti.roundSphereVolume (n - 1)`: `∫ f(‖x‖) dx = |Sⁿ⁻¹| ∫₀^∞ y^{n-1} f(y) dy`.
* `TauCeti.integral_fun_sum_sq`: the same formula on `Fin n → ℝ` for integrands in the sum of
  squares of the coordinates: `∫ G(∑ vᵢ²) dv = |Sⁿ⁻¹| ∫₀^∞ r^{n-1} G(r²) dr`.
* `TauCeti.integral_Ioi_pow_smul_comp_add_sq`: the substitution `u = c + r² k / 2` in such a
  radial integral.

## References

* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition,
  §3.4 (the coarea formula and integration in polar coordinates).
-/

public section

noncomputable section

open MeasureTheory Measure Module Set Metric
open scoped Pointwise ENNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Integration against Mathlib's surface measure on the unit sphere, transported to the sphere
`sphere c r` by `u ↦ c + r • u`, is integration against Hausdorff measure on `sphere c r`. -/
private lemma setLIntegral_sphere_eq_mul_lintegral_toSphere (c : E) {r : ℝ} (hr : 0 < r)
    (f : E → ℝ≥0∞) :
    ∫⁻ y in sphere c r, f y ∂μHE[finrank ℝ E - 1] =
      ENNReal.ofReal (r ^ (finrank ℝ E - 1)) *
        ∫⁻ u : sphere (0 : E) 1, f (c + r • (u : E)) ∂(volume : Measure E).toSphere := by
  rw [setLIntegral_sphere_eq_mul_setLIntegral_sphere_zero_one _ c hr,
    euclideanHausdorffMeasure_restrict_sphere,
    (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).lintegral_map,
    ENNReal.ofReal_pow hr.le]

/-- Integration against Mathlib's surface measure on the unit sphere, transported to the sphere
`sphere c r` by `u ↦ c + r • u`, is integration against Hausdorff measure on `sphere c r`. -/
theorem setIntegral_sphere_eq_smul_integral_toSphere (c : E) {r : ℝ} (hr : 0 < r)
    (f : E → F) :
    ∫ y in sphere c r, f y ∂μHE[finrank ℝ E - 1] = r ^ (finrank ℝ E - 1) •
      ∫ u : sphere (0 : E) 1, f (c + r • (u : E)) ∂(volume : Measure E).toSphere := by
  rw [setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one _ c hr,
    euclideanHausdorffMeasure_restrict_sphere,
    (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).integral_map]

/-- **Integration in polar coordinates against Hausdorff measure.** In a nontrivial real inner
product space of dimension `n`, the integral of a measurable nonnegative function is the integral
over the radii `r ∈ (0, ∞)` of its integrals against `(n - 1)`-dimensional Hausdorff measure on
the spheres `sphere c r`. -/
theorem lintegral_eq_lintegral_Ioi_setLIntegral_sphere [Nontrivial E] (c : E)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ y in sphere c r, f y ∂μHE[finrank ℝ E - 1] := by
  have hfc : Measurable fun x ↦ f (c + x) := hf.comp (measurable_const_add c)
  -- Translate to the origin, pass to polar coordinates, and swap the two integrals.
  rw [← lintegral_add_left_eq_self f c, lintegral_eq_lintegral_toSphere_lintegral_Ioi hfc,
    lintegral_lintegral_swap (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [setLIntegral_sphere_eq_mul_lintegral_toSphere c hr f,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- **Integration over a ball in polar coordinates against Hausdorff measure.** In a nontrivial
real inner product space of dimension `n`, the integral of a measurable nonnegative function over
the ball `ball c R` is the integral over the radii `r ∈ (0, R)` of its integrals against
`(n - 1)`-dimensional Hausdorff measure on the spheres `sphere c r`. -/
theorem setLIntegral_ball_eq_lintegral_Ioo_setLIntegral_sphere [Nontrivial E] (c : E) (R : ℝ)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in ball c R, f x =
      ∫⁻ r in Ioo 0 R, ∫⁻ y in sphere c r, f y ∂μHE[finrank ℝ E - 1] := by
  rw [← lintegral_indicator measurableSet_ball,
    lintegral_eq_lintegral_Ioi_setLIntegral_sphere c (hf.indicator measurableSet_ball),
    ← Ioi_inter_Iio, inter_comm (Ioi _), ← restrict_restrict measurableSet_Iio,
    ← lintegral_indicator measurableSet_Iio]
  -- On the sphere of radius `r`, the truncation agrees with `f` if `r < R` and vanishes otherwise.
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  by_cases hrR : r < R
  · rw [indicator_of_mem (mem_Iio.2 hrR)]
    refine setLIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ indicator_of_mem ?_ f
    rwa [mem_ball, mem_sphere.1 hy]
  · rw [indicator_of_notMem (by simpa using hrR)]
    refine (setLIntegral_congr_fun isClosed_sphere.measurableSet
      fun y hy ↦ indicator_of_notMem ?_ f).trans lintegral_zero
    rwa [mem_ball, mem_sphere.1 hy]

/-- An integrable function is integrable against `(n - 1)`-dimensional Hausdorff measure on the
sphere `sphere c r` for almost every radius `r > 0`. -/
theorem ae_integrableOn_sphere (c : E) {f : E → F} (hf : Integrable f) :
    ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      IntegrableOn f (sphere c r) μHE[finrank ℝ E - 1] := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [sphere_eq_empty_of_subsingleton (ne_of_gt hr)]
    exact integrableOn_empty
  have hint := (integrable_and_integral_eq_integral_prod_toSphere (μ := volume)
    (fun x ↦ f (c + (x : E))) (hf.comp_add_left c)).1
  -- Almost every radius for the radial measure, which has a positive density on `(0, ∞)`.
  have hae : ∀ᵐ r : Ioi (0 : ℝ) ∂(volume.comap ((↑) : Ioi (0 : ℝ) → ℝ)),
      Integrable (fun u : sphere (0 : E) 1 ↦ f (c + (r : ℝ) • (u : E)))
        (volume : Measure E).toSphere :=
    absolutelyContinuous_withDensity_ofReal (measurable_subtypeVal.pow_const _).aemeasurable
      (ae_of_all _ fun r ↦ pow_pos r.property _) hint.prod_left_ae
  rw [ae_restrict_iff_subtype measurableSet_Ioi]
  filter_upwards [hae] with r hr
  rw [integrableOn_sphere_iff _ c r.property, IntegrableOn,
      euclideanHausdorffMeasure_restrict_sphere,
    (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).integrable_map_iff]
  exact hr

/-- For an integrable function, the integrals against `(n - 1)`-dimensional Hausdorff measure on
the spheres `sphere c r` are integrable in the radius `r ∈ (0, ∞)`. -/
theorem integrableOn_Ioi_setIntegral_sphere (c : E) {f : E → F} (hf : Integrable f) :
    IntegrableOn (fun r ↦ ∫ y in sphere c r, f y ∂μHE[finrank ℝ E - 1]) (Ioi 0) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine integrableOn_zero.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    rw [sphere_eq_empty_of_subsingleton (ne_of_gt hr), restrict_empty, integral_zero_measure]
  have hint := (integrable_and_integral_eq_integral_prod_toSphere (μ := volume)
    (fun x ↦ f (c + (x : E))) (hf.comp_add_left c)).1.integral_prod_right
  rw [volumeIoiPow, integrable_withDensity_iff_integrable_smul'
      (measurable_subtypeVal.pow_const _).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint
  rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
  refine hint.congr (ae_of_all _ fun r ↦ ?_)
  simp only [Function.comp_apply, ENNReal.toReal_ofReal (pow_nonneg (le_of_lt r.property) _)]
  exact (setIntegral_sphere_eq_smul_integral_toSphere c r.property f).symm

/-- **Integration in polar coordinates against Hausdorff measure.** In a nontrivial real inner
product space of dimension `n`, the integral of an integrable function is the integral over the
radii `r ∈ (0, ∞)` of its integrals against `(n - 1)`-dimensional Hausdorff measure on the
spheres `sphere c r`. -/
theorem integral_eq_integral_Ioi_setIntegral_sphere [Nontrivial E] (c : E) {f : E → F}
    (hf : Integrable f) :
    ∫ x, f x = ∫ r in Ioi (0 : ℝ), ∫ y in sphere c r, f y ∂μHE[finrank ℝ E - 1] := by
  rw [← integral_add_left_eq_self f c,
    integral_eq_integral_Ioi_integral_toSphere _ (hf.comp_add_left c)]
  exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦
    (setIntegral_sphere_eq_smul_integral_toSphere c hr f).symm

/-- **Integration over a ball in polar coordinates against Hausdorff measure.** In a nontrivial
real inner product space of dimension `n`, the integral over the ball `ball c R` of a function
integrable there is the integral over the radii `r ∈ (0, R)` of its integrals against
`(n - 1)`-dimensional Hausdorff measure on the spheres `sphere c r`. -/
theorem setIntegral_ball_eq_integral_Ioo_setIntegral_sphere [Nontrivial E] (c : E) (R : ℝ)
    {f : E → F} (hf : IntegrableOn f (ball c R)) :
    ∫ x in ball c R, f x =
      ∫ r in Ioo 0 R, ∫ y in sphere c r, f y ∂μHE[finrank ℝ E - 1] := by
  -- Translate the ball to the origin and use polar integration over balls about the origin.
  have hmp := measurePreserving_add_left (volume : Measure E) c
  have hpre : (c + ·) ⁻¹' ball c R = ball 0 R := by rw [preimage_add_ball, sub_self]
  rw [← hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft c), hpre,
    setIntegral_ball_zero_eq_integral_Ioo
      (hpre ▸ (hmp.integrableOn_comp_preimage (measurableEmbedding_addLeft c)).2 hf)]
  exact setIntegral_congr_fun measurableSet_Ioo fun r hr ↦
    (setIntegral_sphere_eq_smul_integral_toSphere c hr.1 f).symm

/-- **Integration over a spherical shell in polar coordinates against Hausdorff measure.**
For `0 ≤ r₁` and a function `f` integrable on the open shell `ball c r₂ \ closedBall c r₁`, its
integral over the shell is the integral over the radii `r ∈ (r₁, r₂)` of its integrals against
`(n - 1)`-dimensional Hausdorff measure on the spheres `sphere c r`. -/
theorem setIntegral_ball_sdiff_closedBall_eq_integral_Ioo_setIntegral_sphere (c : E)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) {f : E → F}
    (hf : IntegrableOn f (ball c r₂ \ closedBall c r₁)) :
    ∫ x in ball c r₂ \ closedBall c r₁, f x =
      ∫ r in Ioo r₁ r₂, ∫ y in sphere c r, f y ∂μHE[finrank ℝ E - 1] := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hempty : ball c r₂ \ closedBall c r₁ = ∅ := eq_empty_of_forall_notMem fun x hx ↦
      hx.2 (by simpa [Subsingleton.elim x c] using hr₁)
    rw [hempty, Measure.restrict_empty, integral_zero_measure]
    refine (setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_).symm
    rw [sphere_eq_empty_of_subsingleton (hr₁.trans_lt hr.1).ne', Measure.restrict_empty,
      integral_zero_measure]
  have hmp := measurePreserving_add_left (volume : Measure E) c
  have hpre : (c + ·) ⁻¹' (ball c r₂ \ closedBall c r₁) = ball 0 r₂ \ closedBall 0 r₁ := by
    rw [preimage_sdiff, preimage_add_ball, preimage_add_closedBall, sub_self]
  rw [← hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft c), hpre,
    setIntegral_ball_sdiff_closedBall_zero_eq_integral_Ioo hr₁
      (hpre ▸ (hmp.integrableOn_comp_preimage (measurableEmbedding_addLeft c)).2 hf)]
  exact setIntegral_congr_fun measurableSet_Ioo fun r hr ↦
    (setIntegral_sphere_eq_smul_integral_toSphere c (hr₁.trans_lt hr.1) f).symm

/-- For a function `φ` continuous on a closed spherical shell `r₁ ≤ dist x c ≤ r₂` with `0 < r₁`,
the sphere integral `s ↦ ∫ x in sphere c s, φ x ∂μHE[finrank ℝ E - 1]` is continuous on
`[r₁, r₂]`. -/
theorem _root_.ContinuousOn.setIntegral_sphere {φ : E → F} {c : E} {r₁ r₂ : ℝ}
    (hφ : ContinuousOn φ (closedBall c r₂ \ ball c r₁)) (hr₁ : 0 < r₁) :
    ContinuousOn (fun s : ℝ ↦ ∫ x in sphere c s, φ x ∂μHE[finrank ℝ E - 1]) (Icc r₁ r₂) := by
  have hφ' : ContinuousOn (fun x ↦ φ (c + x)) (closedBall (0 : E) r₂ \ ball 0 r₁) :=
    hφ.comp (continuousOn_const.add continuousOn_id) fun x hx ↦ by
      simpa [dist_eq_norm] using hx
  have hI : ContinuousOn (fun s : ℝ ↦ ∫ θ : sphere (0 : E) 1,
      φ (c + s • (θ : E)) ∂(volume : Measure E).toSphere) (Icc r₁ r₂) :=
    ContinuousOn.integral_toSphere_smul_uncurry hr₁.le (g := fun x _ ↦ φ (c + x))
      (hφ'.comp continuousOn_fst fun _ hp ↦ hp.1)
  refine ((continuousOn_id.pow (finrank ℝ E - 1)).smul hI).congr fun s hs ↦ ?_
  exact setIntegral_sphere_eq_smul_integral_toSphere c (hr₁.trans_le hs.1) φ

/-- **Null sets meet almost every sphere in a null set.** If `N` is Lebesgue-null, then for almost
every radius `r` the slice `N ∩ sphere c r` is null for `(n - 1)`-dimensional Hausdorff measure.
No measurability of `N` is needed. -/
theorem ae_euclideanHausdorffMeasure_inter_sphere_eq_zero (c : E) {N : Set E}
    (hN : volume N = 0) : ∀ᵐ r : ℝ, μHE[finrank ℝ E - 1] (N ∩ sphere c r) = 0 := by
  have hne : ∀ᵐ r : ℝ, r ≠ 0 := by simp [ae_iff, measure_singleton]
  rcases subsingleton_or_nontrivial E with hE | hE
  · filter_upwards [hne] with r hr
    rw [sphere_eq_empty_of_subsingleton hr, inter_empty, measure_empty]
  -- Spheres about `c` are the fibers of the `1`-Lipschitz map `x ↦ dist x c`, so Eilenberg's
  -- inequality shows that almost every fiber of a null set is null.
  have hN' : μHE[finrank ℝ ℝ + (finrank ℝ E - 1)] N = 0 := by
    rwa [finrank_self, add_comm, Nat.sub_add_cancel finrank_pos,
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  have hfib (r : ℝ) : N ∩ (fun x ↦ dist x c) ⁻¹' {r} = N ∩ sphere c r := by
    ext x
    simp [dist_eq_norm]
  simpa only [hfib] using
    (LipschitzWith.dist_left c).lipschitzOnWith.ae_euclideanHausdorffMeasure_inter_preimage_eq_zero
      volume hN'

/-- Lebesgue-a.e. equal sets have, for almost every radius `r`, the same
`(n - 1)`-dimensional Hausdorff measure on the sphere `sphere c r`. No measurability of the sets
is needed. -/
theorem ae_euclideanHausdorffMeasure_inter_sphere_eq_of_ae_eq (c : E) {s t : Set E}
    (hst : s =ᵐ[volume] t) :
    ∀ᵐ r : ℝ, μHE[finrank ℝ E - 1] (s ∩ sphere c r) = μHE[finrank ℝ E - 1] (t ∩ sphere c r) := by
  obtain ⟨hst', hts'⟩ := ae_eq_set.1 hst
  filter_upwards [ae_euclideanHausdorffMeasure_inter_sphere_eq_zero c hst',
    ae_euclideanHausdorffMeasure_inter_sphere_eq_zero c hts'] with r h₁ h₂
  refine measure_congr (ae_eq_set.2 ⟨measure_mono_null (fun x hx ↦ ?_) h₁,
    measure_mono_null (fun x hx ↦ ?_) h₂⟩) <;>
  exact ⟨⟨hx.1.1, fun h ↦ hx.2 ⟨h, hx.1.2⟩⟩, hx.1.2⟩

/-- **Volume in a ball by spherical slices.** In a nontrivial real inner product space of
dimension `n`, the volume of a Lebesgue-measurable set `s` in the ball `ball c R` is the integral
over the radii `r ∈ (0, R)` of the `(n - 1)`-dimensional Hausdorff measures of its slices
`s ∩ sphere c r`. -/
theorem volume_inter_ball_eq_lintegral_Ioo_euclideanHausdorffMeasure_inter_sphere
    [Nontrivial E] (c : E) (R : ℝ) {s : Set E} (hs : NullMeasurableSet s volume) :
    volume (s ∩ ball c R) = ∫⁻ r in Ioo 0 R, μHE[finrank ℝ E - 1] (s ∩ sphere c r) := by
  set t := toMeasurable volume s
  have ht : MeasurableSet t := measurableSet_toMeasurable _ _
  have hst : s =ᵐ[volume] t := hs.toMeasurable_ae_eq.symm
  have h := setLIntegral_ball_eq_lintegral_Ioo_setLIntegral_sphere c R
    (measurable_one.indicator ht)
  simp_rw [lintegral_indicator_one ht, Measure.restrict_apply ht] at h
  rw [measure_congr (hst.inter Filter.EventuallyEqSet.rfl), h]
  exact lintegral_congr_ae (ae_restrict_of_ae
    ((ae_euclideanHausdorffMeasure_inter_sphere_eq_of_ae_eq c hst).mono fun r hr ↦ hr.symm))

/-- Below a fixed radius `R`, the ball integrals of a locally integrable function are primitives
of its sphere integrals, so Lebesgue's differentiation theorem on the line differentiates them. -/
private theorem ae_hasDerivAt_setIntegral_ball_of_lt [CompleteSpace F] [Nontrivial E] (c : E)
    {f : E → F} (hf : LocallyIntegrable f volume) (R : ℝ) :
    ∀ᵐ r : ℝ, r < R → HasDerivAt (fun ρ ↦ ∫ x in ball c ρ, f x)
      (∫ y in sphere c r, f y ∂μHE[finrank ℝ E - 1]) r := by
  have hfR : Integrable ((ball c R).indicator f) :=
    (integrable_indicator_iff measurableSet_ball).2
      ((hf.integrableOn_isCompact (isCompact_closedBall c R)).mono_set ball_subset_closedBall)
  -- The sphere integrals of `f` cut off outside `ball c R`, extended by zero to `r ≤ 0`.
  set G : ℝ → F := (Ioi 0).indicator fun r ↦
    ∫ y in sphere c r, (ball c R).indicator f y ∂μHE[finrank ℝ E - 1] with hGdef
  have hG : Integrable G :=
    (integrable_indicator_iff measurableSet_Ioi).2 (integrableOn_Ioi_setIntegral_sphere c hfR)
  have hcut (r : ℝ) (hr : r < R) :
      ∫ y in sphere c r, (ball c R).indicator f y ∂μHE[finrank ℝ E - 1] =
        ∫ y in sphere c r, f y ∂μHE[finrank ℝ E - 1] :=
    setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦
      indicator_of_mem (by rwa [mem_ball, mem_sphere.1 hy]) f
  -- Below `R`, the ball integrals of `f` are the primitive of `G` vanishing at zero.
  have hFG (ρ : ℝ) (hρ : ρ < R) : ∫ x in ball c ρ, f x = ∫ t in 0..ρ, G t := by
    rcases le_or_gt ρ 0 with h | h
    · rw [ball_eq_empty.2 h, Measure.restrict_empty, integral_zero_measure,
        intervalIntegral.integral_of_ge h, setIntegral_eq_zero_of_forall_eq_zero
          fun t (ht : t ∈ Ioc ρ 0) ↦ indicator_of_notMem (not_lt.2 ht.2) _, neg_zero]
    · rw [setIntegral_ball_eq_integral_Ioo_setIntegral_sphere c ρ
          ((hf.integrableOn_isCompact (isCompact_closedBall c ρ)).mono_set ball_subset_closedBall),
        intervalIntegral.integral_of_le h.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [hGdef, indicator_of_mem ht.1, hcut t (ht.2.trans hρ)]
  have hne : ∀ᵐ r : ℝ, r ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hG.locallyIntegrable, hne]
    with r hr hr0 hrR
  have hd := (hr 0).congr_of_eventuallyEq ((eventually_lt_nhds hrR).mono fun ρ hρ ↦ hFG ρ hρ)
  convert hd using 1
  rcases hr0.lt_or_gt with h | h
  · rw [sphere_eq_empty_of_neg h, Measure.restrict_empty, integral_zero_measure, hGdef,
      indicator_of_notMem (not_lt.2 h.le)]
  · rw [hGdef, indicator_of_mem h, hcut r hrR]

/-- **Differentiating ball integrals in the radius.** For a locally integrable function `f`, at
almost every radius `r` the integral of `f` over the ball `ball c r` has derivative equal to the
integral of `f` against `(n - 1)`-dimensional Hausdorff measure on the sphere `sphere c r`. -/
theorem ae_hasDerivAt_setIntegral_ball [CompleteSpace F] (c : E) {f : E → F}
    (hf : LocallyIntegrable f volume) :
    ∀ᵐ r : ℝ, HasDerivAt (fun ρ ↦ ∫ x in ball c ρ, f x)
      (∫ y in sphere c r, f y ∂μHE[finrank ℝ E - 1]) r := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In a trivial space spheres of nonzero radius are empty, and balls only depend on the sign
    -- of the radius.
    have hball (ρ : ℝ) : ball c ρ = {_x | 0 < ρ} := by
      ext x
      simp [Subsingleton.elim x c]
    have hne : ∀ᵐ r : ℝ, r ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with r hr
    rw [sphere_eq_empty_of_subsingleton hr, Measure.restrict_empty, integral_zero_measure]
    refine (hasDerivAt_const r (∫ x in ball c r, f x)).congr_of_eventuallyEq ?_
    rcases hr.lt_or_gt with h | h
    · filter_upwards [eventually_lt_nhds h] with ρ hρ
      simp only [hball, not_lt.2 hρ.le, not_lt.2 h.le]
    · filter_upwards [eventually_gt_nhds h] with ρ hρ
      simp only [hball, hρ, h]
  -- Every radius lies below some natural number.
  filter_upwards [ae_all_iff.2 fun n : ℕ ↦ ae_hasDerivAt_setIntegral_ball_of_lt c hf n]
    with r hr
  obtain ⟨n, hn⟩ := exists_nat_gt r
  exact hr n hn

/-- **The radial derivative of the volume in balls.** For a Lebesgue-measurable set `s`, at almost
every radius `r` the volume `m(ρ) = volume (s ∩ ball c ρ)` has derivative
`m'(r) = μHE[n - 1] (s ∩ sphere c r)`, the `(n - 1)`-dimensional Hausdorff measure of the slice of
`s` by the sphere `sphere c r`. -/
theorem ae_hasDerivAt_measureReal_inter_ball (c : E) {s : Set E}
    (hs : NullMeasurableSet s volume) :
    ∀ᵐ r : ℝ, HasDerivAt (fun ρ ↦ volume.real (s ∩ ball c ρ))
      (μHE[finrank ℝ E - 1].real (s ∩ sphere c r)) r := by
  set t := toMeasurable volume s
  have ht : MeasurableSet t := measurableSet_toMeasurable _ _
  have hst : s =ᵐ[volume] t := hs.toMeasurable_ae_eq.symm
  have hm : (fun ρ ↦ volume.real (s ∩ ball c ρ)) = fun ρ ↦ ∫ x in ball c ρ, t.indicator 1 x := by
    funext ρ
    rw [integral_indicator_one ht, measureReal_restrict_apply ht,
      measureReal_congr (hst.inter Filter.EventuallyEqSet.rfl)]
  filter_upwards [ae_hasDerivAt_setIntegral_ball (f := t.indicator 1) c
      ((locallyIntegrable_const (1 : ℝ)).indicator ht),
    ae_euclideanHausdorffMeasure_inter_sphere_eq_of_ae_eq c hst] with r hr hr'
  rw [hm, measureReal_def, hr', ← measureReal_def, ← measureReal_restrict_apply ht,
    ← integral_indicator_one ht]
  exact hr

/-! ### Spherical means -/

/-- The mean over `sphere c r` against `(n - 1)`-dimensional Hausdorff measure is the integral
divided by the area `n ω_n rⁿ⁻¹` of the sphere, where `ω_n` is the volume of the unit ball. -/
theorem setAverage_sphere_eq (c : E) (f : E → F) {r : ℝ} (hr : 0 < r) :
    ⨍ y in sphere c r, f y ∂μHE[finrank ℝ E - 1] =
      (finrank ℝ E * volume.real (ball (0 : E) 1) * r ^ (finrank ℝ E - 1))⁻¹ •
        ∫ y in sphere c r, f y ∂μHE[finrank ℝ E - 1] := by
  simp [setAverage_eq, measureReal_def, euclideanHausdorffMeasure_sphere c hr, hr.le]

/-- For a locally integrable function, the means against `(n - 1)`-dimensional Hausdorff measure
over the spheres `sphere c r` are locally integrable in the radius `r ∈ (0, ∞)`. -/
theorem locallyIntegrableOn_Ioi_setAverage_sphere [Nontrivial E] (c : E) {f : E → F}
    (hf : LocallyIntegrable f volume) :
    LocallyIntegrableOn (fun r ↦ ⨍ y in sphere c r, f y ∂μHE[finrank ℝ E - 1]) (Ioi 0) := by
  refine (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).2 fun K hK hKc ↦ ?_
  obtain ⟨b, hb⟩ := hKc.bddAbove
  -- Cut `f` off outside `closedBall c b`, which contains every sphere meeting `K`, to apply polar
  -- integration to an integrable function.
  have hf' : Integrable ((closedBall c b).indicator f) :=
    (hf.integrableOn_isCompact (isCompact_closedBall c b)).integrable_indicator
      measurableSet_closedBall
  have hT : IntegrableOn (fun r ↦ ∫ y in sphere c r, f y ∂μHE[finrank ℝ E - 1]) K := by
    refine ((integrableOn_Ioi_setIntegral_sphere c hf').mono_set hK).congr_fun
      (fun r hr ↦ setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ ?_)
      hKc.measurableSet
    rw [indicator_of_mem (by rw [mem_closedBall, mem_sphere.1 hy]; exact hb hr)]
  refine (hT.continuousOn_smul ((continuousOn_const.mul (continuousOn_id.pow _)).inv₀
    fun r hr ↦ ?_) hKc).congr_fun (fun r hr ↦ (setAverage_sphere_eq c f (hK hr)).symm)
    hKc.measurableSet
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 finrank_pos.ne')
    (Metric.measureReal_ball_pos volume 0 one_pos).ne') (pow_ne_zero _ (hK hr).ne')

/-! ### Radial integrands on `ℝⁿ` -/

/-- **Polar coordinates** for a radial integrand on a finite-dimensional real inner product space
`E` of dimension `n ≥ 1`, with the explicit area `|Sⁿ⁻¹|` of the unit sphere:
`∫ f(‖x‖) dx = |Sⁿ⁻¹| ∫₀^∞ y^{n-1} f(y) dy`. -/
theorem integral_fun_norm_eq_roundSphereVolume_smul [Nontrivial E] (f : ℝ → F) :
    ∫ x : E, f ‖x‖ =
      roundSphereVolume (finrank ℝ E - 1) • ∫ y in Ioi (0 : ℝ), y ^ (finrank ℝ E - 1) • f y := by
  rw [integral_fun_norm_addHaar volume f, ← finrank_mul_volume_real_ball_eq_roundSphereVolume,
    mul_smul, Nat.cast_smul_eq_nsmul]

/-- **Polar coordinates** on `Fin n → ℝ` for an integrand depending on the squared Euclidean norm
`∑ vᵢ²`: `∫ G(∑ vᵢ²) dv = |Sⁿ⁻¹| ∫₀^∞ r^{n-1} G(r²) dr`. -/
theorem integral_fun_sum_sq {n : ℕ} (hn : n ≠ 0) (G : ℝ → F) :
    ∫ v : Fin n → ℝ, G (∑ i, v i ^ 2) =
      roundSphereVolume (n - 1) • ∫ r in Ioi (0 : ℝ), r ^ (n - 1) • G (r ^ 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have h := integral_fun_norm_eq_roundSphereVolume_smul (E := EuclideanSpace ℝ (Fin n))
    (fun r ↦ G (r ^ 2))
  rw [finrank_euclideanSpace_fin] at h
  rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp', ← h]
  simp [EuclideanSpace.real_norm_sq_eq]

/-- The substitution `u = c + r² k / 2` in a radial integral of degree `m - 1`: for `m ≥ 1` and
`k > 0`, `∫₀^∞ r^{m-1} g(c + r² k / 2) dr = ((k / 2)^{m/2-1} k)⁻¹ ∫_c^∞ (u - c)^{m/2-1} g(u) du`.
Combined with `TauCeti.integral_fun_sum_sq`, it turns the integral over `ℝᵐ` of a function of
`c + |v|² k / 2` into a one-dimensional integral over `(c, ∞)`. -/
theorem integral_Ioi_pow_smul_comp_add_sq {m : ℕ} (hm : m ≠ 0) {k : ℝ} (hk : 0 < k)
    (c : ℝ) (g : ℝ → F) :
    ∫ r in Ioi (0 : ℝ), r ^ (m - 1) • g (c + r ^ 2 * k / 2) =
      ((k / 2) ^ ((m : ℝ) / 2 - 1) * k)⁻¹ •
        ∫ u in Ioi c, (u - c) ^ ((m : ℝ) / 2 - 1) • g u := by
  set a : ℝ := (m : ℝ) / 2 - 1
  set φ : ℝ → ℝ := fun r ↦ c + r ^ 2 * k / 2
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (r * k) (Ioi 0) r := fun r _ ↦ by
    have := (((hasDerivAt_pow 2 r).mul_const k).div_const 2).const_add c
    convert this.hasDerivWithinAt using 1
    ring
  have hinj : InjOn φ (Ioi 0) := fun r hr r' hr' h ↦ by
    have : r ^ 2 = r' ^ 2 := by
      have := congrArg (fun u ↦ (u - c) * 2 / k) h
      simpa [φ, hk.ne'] using this
    exact (pow_left_inj₀ (le_of_lt hr) (le_of_lt hr') two_ne_zero).1 this
  have himage : φ '' Ioi 0 = Ioi c := by
    ext u
    refine ⟨?_, fun hu ↦ ?_⟩
    · rintro ⟨r, hr, rfl⟩
      have : 0 < r ^ 2 * k / 2 := by have := hr.out; positivity
      exact lt_add_of_pos_right c this
    · have hu' : 0 < 2 * (u - c) / k := by have := sub_pos.2 hu.out; positivity
      refine ⟨√(2 * (u - c) / k), Real.sqrt_pos.2 hu', ?_⟩
      simp only [φ, Real.sq_sqrt hu'.le]
      field_simp
      ring
  have hpt : ∀ r ∈ Ioi (0 : ℝ), |r * k| • ((φ r - c) ^ a • g (φ r)) =
      ((k / 2) ^ a * k) • (r ^ (m - 1) • g (φ r)) := fun r hr ↦ by
    have hr : 0 < r := hr
    -- The one real step: `(r²)^a r = r^{2a+1} = r^{m-1}`.
    have hpow : (r ^ 2) ^ a * r = r ^ (m - 1) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, ← Real.rpow_add_one hr.ne',
        ← Real.rpow_natCast, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hm)]
      congr 1
      simp only [a]
      push_cast
      ring
    have hφ : φ r - c = r ^ 2 * (k / 2) := by simp only [φ]; ring
    rw [hφ, abs_of_pos (by positivity), Real.mul_rpow (by positivity) (by positivity), ← hpow]
    simp only [smul_smul]
    congr 1
    ring
  rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
    setIntegral_congr_fun measurableSet_Ioi hpt, integral_smul, inv_smul_smul₀]
  positivity

end TauCeti
