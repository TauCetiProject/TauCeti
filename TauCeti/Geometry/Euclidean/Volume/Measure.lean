/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Regular
public import TauCeti.MeasureTheory.Measure.Hausdorff
import TauCeti.Analysis.InnerProductSpace.OfLinearIsometry
public import TauCeti.Geometry.Euclidean.Volume.UnitBall
import TauCeti.Analysis.Normed.Group.Submodule
import TauCeti.LinearAlgebra.AffineSpace.AffineSubspace
import TauCeti.MeasureTheory.Constructions.BorelSpace.AffineSubspace
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Covering.HausdorffDensity
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.Isodiametric

/-!
# Comparing Euclidean and raw Hausdorff measures

Mathlib's Euclidean Hausdorff measure `μHE[d]` is the raw Hausdorff measure `μH[d]` rescaled by
the constant that makes it agree with Lebesgue measure on `d`-dimensional Euclidean space. This
constant is positive and finite, so the two normalizations have the same null sets, the same
almost-everywhere filters, also after restriction to a set
(`MeasureTheory.Measure.ae_euclideanHausdorffMeasure`,
`MeasureTheory.Measure.ae_restrict_euclideanHausdorffMeasure`), the same sets of finite measure,
and lower Lebesgue integrals pull out this finite scalar factor
(`TauCeti.lintegral_euclideanHausdorffMeasure`); statements of either kind may be proved with
either normalization. Since `μHE[finrank ℝ E]` is Lebesgue volume on a finite-dimensional real
inner product space `E` and Hausdorff measure decreases with the dimension parameter, every
Lebesgue-null set in `E` is `μH[d]`- and `μHE[d]`-null for `d ≥ finrank ℝ E`
(`TauCeti.hausdorffMeasure_eq_zero_of_volume_eq_zero`,
`TauCeti.euclideanHausdorffMeasure_eq_zero_of_volume_eq_zero`); conversely, every subset of `E`
with finite `μHE[d]` measure for `d < finrank ℝ E` has Lebesgue volume zero
(`TauCeti.volume_eq_zero_of_euclideanHausdorffMeasure_ne_top`). In dimension zero, Hausdorff
measure is counting measure (`TauCeti.hausdorffMeasure_zero_eq_count`), so `μHE[0]` gives `encard`
on every set (`TauCeti.euclideanHausdorffMeasure_zero_apply`). In dimension one the
normalizing constant is `1`, because `μH[1]` already agrees with Lebesgue measure on `ℝ`. Hence
`μHE[1] = μH[1]` on every extended metric space, so length statements may be proved with either
normalization.

In every dimension `k` the normalizing constant is `ω_k / 2 ^ k`, where `ω_k` is the volume of the
unit ball of `EuclideanSpace ℝ (Fin k)`: `μHE[k] = (ω_k / 2 ^ k) • μH[k]` on every extended metric
space (`TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure`). This constant is `1` exactly
for `k ≤ 1` (`EuclideanSpace.volume_ball_div_two_pow_eq_one_iff`): for `k ≥ 2` the unit ball misses
the corners of the cube `(-1, 1) ^ k`, so `ω_k < 2 ^ k` (`TauCeti.unitBallVolume_lt_two_pow`),
and `μHE[k]` is strictly smaller than `μH[k]` on every set of positive finite measure
(`TauCeti.euclideanHausdorffMeasure_lt_hausdorffMeasure`). On `EuclideanSpace ℝ (Fin k)`
itself, the density comparison of `TauCeti.MeasureTheory.Covering.HausdorffDensity` applied to
volume gives one inequality, and the isodiametric inequality the other
(`EuclideanSpace.volume_eq_smul_hausdorffMeasure`). In this normalization the density comparison
reads `c * μHE[k] A ≤ μ U` whenever `μ (closedBall x r) ≥ c ω_k r ^ k` along arbitrarily small radii
at every `x ∈ A` (`MeasureTheory.Measure.mul_euclideanHausdorffMeasure_le_measure_of_isOpen`),
conversely `μ A ≤ 2 ^ k c μHE[k] A` whenever `μ (closedBall x r) ≤ c ω_k r ^ k` for all small radii
at every `x ∈ A` (`MeasureTheory.Measure.measure_le_mul_euclideanHausdorffMeasure`), and a
null-measurable set `A` of finite `μHE[k]` measure satisfies
`μHE[k] (A ∩ closedBall x r) / (ω_k r ^ k) → 0` for `μHE[k]`-almost every `x ∉ A`
(`TauCeti.ae_tendsto_euclideanHausdorffMeasure_inter_closedBall_div`). In a proper metric space,
local finiteness of the restricted measure suffices for this zero-density assertion
(`TauCeti.ae_tendsto_euclideanHausdorffMeasure_inter_closedBall_div_of_isLocallyFiniteMeasure`).

On a nonempty affine subspace `s` of a Euclidean affine space, volume on the direction of `s`,
transported to `s` by adding a base point, is the Euclidean Hausdorff measure of the dimension
of `s` (`AffineSubspace.volume_preimage_coe_vadd`). These coordinates `v ↦ v +ᵥ q` are Mathlib's
`IsometryEquiv.vaddConst q` followed by the inclusion of `s`
(`AffineSubspace.val_comp_vaddConst`), so they form an isometry onto `s`
(`AffineSubspace.isometry_coe_vadd`, `AffineSubspace.range_coe_vadd`). Balls of the same radius
in two real inner product spaces of the same dimension, such as a `k`-dimensional one and
`EuclideanSpace ℝ (Fin k)`, have the same volume (`TauCeti.volume_ball_eq_of_finrank_eq`).
Hence the isodiametric inequality holds on `s`:
`μHE[k] (t ∩ s) ≤ (ediam t / 2) ^ k ω_k` for every set `t`, where `k` is the dimension of `s`
(`AffineSubspace.euclideanHausdorffMeasure_inter_le_ediam_div_two_pow_mul`). In particular, for a
unit vector `ν` of a finite-dimensional real inner product space of dimension `n`, the
restriction of `μHE[n - 1]` to the hyperplane `{x | ⟪x, ν⟫ = c}` is the image of the Lebesgue
measure of the orthogonal complement `(ℝ ∙ ν)ᗮ` under `y ↦ c • ν + y`
(`TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq`), so integrals over the hyperplane
are integrals over `(ℝ ∙ ν)ᗮ` (`TauCeti.setIntegral_setOf_inner_eq`), the disc cut from the
hyperplane by a ball of radius `r` centred on it has measure `ω_{n-1} r ^ (n - 1)`
(`TauCeti.euclideanHausdorffMeasure_ball_inter_setOf_inner_eq`), in dimension `n ≥ 2` the
hyperplane itself has infinite `μHE[n - 1]` measure
(`TauCeti.euclideanHausdorffMeasure_setOf_inner_eq_eq_top`), and the isodiametric
inequality holds on the hyperplane (`TauCeti.euclideanHausdorffMeasure_inter_setOf_inner_eq_le`).

Isometries carry restricted Euclidean Hausdorff measure to its restriction on the image
(`Isometry.map_euclideanHausdorffMeasure_restrict`), and an isometric equivalence carries it
restricted to the frontier of a preimage to its restriction to the frontier of the set
(`IsometryEquiv.measurePreserving_euclideanHausdorffMeasure_restrict_frontier`). For an affine
isometry of a finite-dimensional space `F` onto `ℝ × E`, the dimensions `dim F - 1` and `dim E`
agree, which gives the form used for surface measure on domains of `F`:
`AffineIsometryEquiv.measurePreserving_euclideanHausdorffMeasure_finrank_sub_one_restrict_frontier`.

For a finite-dimensional linear subspace `U` of a real inner product space and a point `a`, the
restriction of `μHE[finrank ℝ U]` to the affine subspace through `a` with direction `U` is the image
of the Lebesgue measure of `U` under `v ↦ a + v`
(`Submodule.euclideanHausdorffMeasure_restrict_mk'_eq_map`). It is locally finite, so the indicator
of this affine subspace is locally integrable (`Submodule.locallyIntegrable_indicator_mk'`). It
gives balls about points of the affine subspace the volume of the balls of the same radius in
`EuclideanSpace ℝ (Fin (finrank ℝ U))`, and spheres of nonzero radius about them measure zero
(`Submodule.euclideanHausdorffMeasure_restrict_mk'_apply_ball`,
`Submodule.euclideanHausdorffMeasure_restrict_mk'_apply_sphere`).

For a finite-dimensional linear subspace `T`, of dimension `k`, of a real inner product space,
`μHE[k]⌞T` is the image of the Lebesgue measure of `T` under the inclusion
(`Submodule.euclideanHausdorffMeasure_restrict_eq_map`). It is locally finite, gives balls about
points of `T` the volume of the balls of the same radius in `EuclideanSpace ℝ (Fin k)`
(`Submodule.euclideanHausdorffMeasure_restrict_apply_ball`,
`Submodule.euclideanHausdorffMeasure_restrict_apply_closedBall`), hence gives every ball of
radius `R` mass at most `ω_k Rᵏ` (`Submodule.euclideanHausdorffMeasure_restrict_apply_ball_le`),
and gives spheres of nonzero radius about points of `T` measure zero
(`Submodule.euclideanHausdorffMeasure_restrict_apply_sphere`). Among subspaces of finrank `k`,
the measure determines `T` (`Submodule.eq_of_euclideanHausdorffMeasure_restrict_eq`).
Translating by a base point, the same
bound `ω_k Rᵏ` holds for every ball and the measure `μHE[k]⌞s` of an affine subspace `s` of
dimension `k`, including the empty one
(`AffineSubspace.euclideanHausdorffMeasure_restrict_apply_ball_le`).

The intrinsic Lᵖ seminorm comparisons for Lipschitz images and inverse-Lipschitz pullbacks
use `μHE[n]` and the factor `(K ^ n) ^ (1 / p).toReal`, where `K` is the corresponding
Lipschitz constant (`LipschitzOnWith.eLpNorm_restrict_image_euclideanHausdorffMeasure_le`
and `AntilipschitzWith.eLpNorm_comp_restrict_euclideanHausdorffMeasure_le`).

## References

* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition,
  Theorem 2.10 and Theorem 2.4 (the normalization of Hausdorff measure).
-/

public section

open MeasureTheory Module Set
open scoped ENNReal NNReal

section LpSeminorm

variable {X Y : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {K : ℝ≥0} {f : X → Y} {s : Set X}
  {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] {g : Y → ε}

/-- Pullback by a map with inverse Lipschitz constant `K` on `s` increases the
Euclidean Hausdorff Lᵖ seminorm by at most `(K ^ n) ^ (1 / p).toReal`. -/
theorem AntilipschitzWith.eLpNorm_comp_restrict_euclideanHausdorffMeasure_le
    (hf : AntilipschitzWith K (s.domRestrict f)) (n : ℕ)
    (hfm : AEMeasurable f (μH[(n : ℝ)].restrict s)) (p : ℝ≥0∞) :
    eLpNorm (g ∘ f) p (μHE[n].restrict s) ≤
      ((K : ℝ≥0∞) ^ (n : ℝ)) ^ (1 / p).toReal * eLpNorm g p (μHE[n].restrict (f '' s)) := by
  simpa only [Measure.euclideanHausdorffMeasure_def] using
    hf.eLpNorm_comp_restrict_smul_hausdorffMeasure_le hfm n.cast_nonneg (g := g) p

/-- The Euclidean Hausdorff Lᵖ seminorm on a `K`-Lipschitz image is at most
`(K ^ n) ^ (1 / p).toReal` times the seminorm of the pullback. -/
theorem LipschitzOnWith.eLpNorm_restrict_image_euclideanHausdorffMeasure_le
    (hf : LipschitzOnWith K f s) (n : ℕ)
    (hfm : AEMeasurable f (μH[(n : ℝ)].restrict s))
    (hg : AEStronglyMeasurable g ((μHE[n].restrict s).map f)) (p : ℝ≥0∞) :
    eLpNorm g p (μHE[n].restrict (f '' s)) ≤
      ((K : ℝ≥0∞) ^ (n : ℝ)) ^ (1 / p).toReal * eLpNorm (g ∘ f) p (μHE[n].restrict s) := by
  simpa only [Measure.euclideanHausdorffMeasure_def] using
    hf.eLpNorm_restrict_image_smul_hausdorffMeasure_le hfm n.cast_nonneg
      (by simpa only [Measure.euclideanHausdorffMeasure_def] using hg) p

end LpSeminorm

namespace MeasureTheory.Measure

section Comparison

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A set is null for the Euclidean Hausdorff measure `μHE[d]` if and only if it is null for the
raw Hausdorff measure `μH[d]`. -/
@[simp]
theorem euclideanHausdorffMeasure_eq_zero_iff {d : ℕ} {s : Set X} :
    μHE[d] s = 0 ↔ μH[d] s = 0 := by
  rw [euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul, mul_eq_zero,
    ENNReal.coe_eq_zero,
    or_iff_right (addHaarScalarFactor_volume_hausdorffMeasure_ne_zero d)]

/-- A set has finite Euclidean Hausdorff measure `μHE[d]` if and only if it has finite raw
Hausdorff measure `μH[d]`. -/
@[simp]
theorem euclideanHausdorffMeasure_lt_top_iff {d : ℕ} {s : Set X} :
    μHE[d] s < ∞ ↔ μH[d] s < ∞ := by
  rw [euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul]
  simp [lt_top_iff_ne_top, ENNReal.mul_eq_top, addHaarScalarFactor_volume_hausdorffMeasure_ne_zero]

/-- The Euclidean Hausdorff measure `μHE[d]` and the raw Hausdorff measure `μH[d]` have the same
almost-everywhere filter. -/
theorem ae_euclideanHausdorffMeasure {d : ℕ} : ae (μHE[d] : Measure X) = ae μH[d] := by
  rw [euclideanHausdorffMeasure_def,
    ae_smul_measure_eq (addHaarScalarFactor_volume_hausdorffMeasure_ne_zero d)]

/-- The restrictions of the Euclidean Hausdorff measure `μHE[d]` and of the raw Hausdorff measure
`μH[d]` to any set have the same almost-everywhere filter. -/
theorem ae_restrict_euclideanHausdorffMeasure {d : ℕ} (s : Set X) :
    ae ((μHE[d] : Measure X).restrict s) = ae (μH[d].restrict s) := by
  rw [euclideanHausdorffMeasure_def, restrict_smul,
    ae_smul_measure_eq (addHaarScalarFactor_volume_hausdorffMeasure_ne_zero d)]

end Comparison

/-- The one-dimensional Euclidean Hausdorff measure is the raw one-dimensional Hausdorff measure,
on every extended metric space. -/
theorem euclideanHausdorffMeasure_one {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] : (μHE[1] : Measure X) = μH[1] := by
  have hℝ : (μHE[1] : Measure ℝ) = μH[1] := by
    rw [hausdorffMeasure_real, ← InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
      Module.finrank_self]
  have hreal : (μH[((1 : ℕ) : ℝ)] : Measure ℝ) = volume := by
    rw [Nat.cast_one, hausdorffMeasure_real]
  have hc : addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      μH[((1 : ℕ) : ℝ)] = 1 := by
    have h := congr($hℝ (Icc (0 : ℝ) 1))
    rw [euclideanHausdorffMeasure_def, smul_apply, hreal, hausdorffMeasure_real] at h
    simpa using h
  rw [euclideanHausdorffMeasure_def, hc, one_smul, Nat.cast_one]

end MeasureTheory.Measure

/-- An isometry carries Euclidean Hausdorff measure restricted to a set to Euclidean
Hausdorff measure restricted to its image, in every dimension. -/
theorem Isometry.map_euclideanHausdorffMeasure_restrict {X Y : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} (hf : Isometry f) {d : ℕ} (s : Set X) :
    ((μHE[d] : Measure X).restrict s).map f = (μHE[d] : Measure Y).restrict (f '' s) := by
  ext t ht
  rw [Measure.map_apply hf.continuous.measurable ht,
    Measure.restrict_apply (hf.continuous.measurable ht), Measure.restrict_apply ht,
    ← image_preimage_inter, hf.euclideanHausdorffMeasure_image]

/-- An isometric equivalence `e` with `s = e⁻¹ t` carries Euclidean Hausdorff measure restricted
to `frontier s` to Euclidean Hausdorff measure restricted to `frontier t`, in every dimension. -/
theorem IsometryEquiv.measurePreserving_euclideanHausdorffMeasure_restrict_frontier
    {X Y : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] [EMetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (e : X ≃ᵢ Y) {s : Set X} {t : Set Y} (hst : s = e ⁻¹' t)
    (d : ℕ) :
    MeasurePreserving e ((μHE[d] : Measure X).restrict (frontier s))
      ((μHE[d] : Measure Y).restrict (frontier t)) := by
  rw [hst, ← e.coe_toHomeomorph, ← Homeomorph.preimage_frontier]
  exact (e.measurePreserving_euclideanHausdorffMeasure d).restrict_preimage
    isClosed_frontier.measurableSet

namespace AffineIsometryEquiv

/-- An affine isometry `g` of a finite-dimensional space `F` onto `ℝ × E`, with `s = g⁻¹ t`,
carries `(dim F - 1)`-dimensional Euclidean Hausdorff measure restricted to `frontier s` to
`(dim E)`-dimensional Euclidean Hausdorff measure restricted to `frontier t`. -/
theorem measurePreserving_euclideanHausdorffMeasure_finrank_sub_one_restrict_frontier
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (g : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) {s : Set F} {t : Set (WithLp 2 (ℝ × E))}
    (hst : s = g ⁻¹' t) :
    MeasurePreserving g ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier s))
      ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict (frontier t)) := by
  rw [g.linearIsometryEquiv.finrank_snd]
  exact g.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure_restrict_frontier hst _

end AffineIsometryEquiv

namespace TauCeti

/-- The zero-dimensional Euclidean Hausdorff measure `μHE[0]` counts the points of any set,
measurable or not, on every extended metric space. -/
theorem euclideanHausdorffMeasure_zero_apply {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (s : Set X) : μHE[0] s = s.encard := by
  rw [Measure.euclideanHausdorffMeasure_zero, hausdorffMeasure_zero_apply]

open Measure in
/-- Integrating `μHE[k] (g y)` pulls out the finite Euclidean normalization factor
`addHaarScalarFactor volume μH[k]` in front of `∫⁻ y, μH[k] (g y)`. -/
theorem lintegral_euclideanHausdorffMeasure {α X : Type*} [MeasurableSpace α] {μ : Measure α}
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] (k : ℕ) (g : α → Set X) :
    ∫⁻ y, μHE[k] (g y) ∂μ =
      (addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin k))) μH[(k : ℝ)] : ℝ≥0∞) *
        ∫⁻ y, μH[(k : ℝ)] (g y) ∂μ := by
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_congr fun y ↦ ?_
  rw [euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul]

/-- A Lebesgue-null subset of a finite-dimensional real inner product space `E` is `μH[d]`-null in
every dimension `d ≥ finrank ℝ E`. -/
theorem hausdorffMeasure_eq_zero_of_volume_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : Set E} (hs : volume s = 0) {d : ℝ} (hd : (finrank ℝ E : ℝ) ≤ d) :
    μH[d] s = 0 := by
  rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
    Measure.euclideanHausdorffMeasure_eq_zero_iff] at hs
  exact nonpos_iff_eq_zero.1 ((Measure.hausdorffMeasure_mono hd s).trans hs.le)

/-- A Lebesgue-null subset of a finite-dimensional real inner product space `E` is `μHE[d]`-null in
every dimension `d ≥ finrank ℝ E`. -/
theorem euclideanHausdorffMeasure_eq_zero_of_volume_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : Set E} (hs : volume s = 0) {d : ℕ} (hd : finrank ℝ E ≤ d) :
    μHE[d] s = 0 :=
  Measure.euclideanHausdorffMeasure_eq_zero_iff.2
    (hausdorffMeasure_eq_zero_of_volume_eq_zero hs (Nat.cast_le.2 hd))

/-- A subset of a finite-dimensional real inner product space `E` with finite `d`-dimensional
Euclidean Hausdorff measure has Lebesgue volume zero whenever `d < finrank ℝ E`. -/
theorem volume_eq_zero_of_euclideanHausdorffMeasure_ne_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {d : ℕ} (hd : d < finrank ℝ E) {s : Set E} (hs : μHE[d] s ≠ ∞) :
    volume s = 0 := by
  rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  exact (Measure.euclideanHausdorffMeasure_zero_or_top hd s).resolve_right hs

end TauCeti

section Normalization

open Filter Metric MeasureTheory Measure
open scoped Topology

namespace EuclideanSpace

/-- The normalizing constant `ω_k / 2 ^ k` is nonzero, where `ω_k` is the volume of the unit ball
of `EuclideanSpace ℝ (Fin k)`. -/
theorem volume_ball_div_two_pow_ne_zero (k : ℕ) :
    volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) / 2 ^ k ≠ 0 :=
  ENNReal.div_ne_zero.2 ⟨(measure_ball_pos _ _ one_pos).ne', by simp⟩

/-- The normalizing constant `ω_k / 2 ^ k` is finite, where `ω_k` is the volume of the unit ball
of `EuclideanSpace ℝ (Fin k)`. -/
theorem volume_ball_div_two_pow_ne_top (k : ℕ) :
    volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) / 2 ^ k ≠ ∞ :=
  ENNReal.div_ne_top measure_ball_lt_top.ne (by simp)

/-- The volume of a closed ball of radius `r ≥ 0` in `EuclideanSpace ℝ (Fin k)` is
`(ω_k / 2 ^ k) (2 r) ^ k`, where `ω_k` is the volume of the unit ball. -/
theorem volume_closedBall_eq_div_mul {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) {r : ℝ}
    (hr : 0 ≤ r) :
    volume (closedBall x r) = volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) / 2 ^ k *
      ENNReal.ofReal (2 * r) ^ (k : ℝ) := by
  rw [Measure.addHaar_closedBall _ _ hr, finrank_euclideanSpace_fin]
  -- `ofReal (2 r) ^ k = 2 ^ k * ofReal r ^ k`; the factor `2 ^ k` cancels the division.
  simp only [ENNReal.rpow_natCast, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_pow hr, mul_pow]
  rw [← mul_assoc, ENNReal.div_mul_cancel (by simp) (by simp), mul_comm]

/-- On `EuclideanSpace ℝ (Fin k)`, volume is `(ω_k / 2 ^ k) • μH[k]`, where `ω_k` is the volume
of the unit ball: the density comparison gives one inequality and the isodiametric inequality the
other. This is the Euclidean counterpart of Mathlib's `hausdorffMeasure_pi_real`. -/
theorem volume_eq_smul_hausdorffMeasure (k : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin k))) =
      (volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) / 2 ^ k) • μH[k] := by
  set ω' := volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) / 2 ^ k
  have hω0 : ω' ≠ 0 := volume_ball_div_two_pow_ne_zero k
  have hωtop : ω' ≠ ∞ := volume_ball_div_two_pow_ne_top k
  refine le_antisymm (Measure.le_iff'.2 fun s => ?_) (Measure.le_iff'.2 fun s => ?_)
  · -- Isodiametric inequality: `volume s ≤ ω' ediam s ^ k`.
    have hle : ω'⁻¹ • (volume : Measure (EuclideanSpace ℝ (Fin k))) ≤ μH[k] :=
      le_hausdorffMeasure _ _ 1 one_pos fun t _ => by
        rw [_root_.smul_apply, smul_eq_mul, ENNReal.inv_mul_le_iff hω0 hωtop, ENNReal.rpow_natCast]
        refine (Measure.addHaar_le_ediam_div_two_pow_mul_addHaar_ball volume t).trans_eq ?_
        simp only [finrank_euclideanSpace_fin, ω', div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
        ring
    rw [_root_.smul_apply, smul_eq_mul, ← ENNReal.inv_mul_le_iff hω0 hωtop]
    simpa using hle s
  · rw [_root_.smul_apply, smul_eq_mul]
    exact mul_hausdorffMeasure_le_measure volume fun x _ =>
      (eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) =>
        (volume_closedBall_eq_div_mul x hr.le).ge).frequently

/-- The normalizing constant `ω_k / 2 ^ k` of `μHE[k]` against `μH[k]`, where `ω_k` is the volume
of the unit ball of `EuclideanSpace ℝ (Fin k)`, is `1` exactly in dimensions `0` and `1`. -/
theorem volume_ball_div_two_pow_eq_one_iff {k : ℕ} :
    volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) / 2 ^ k = 1 ↔ k ≤ 1 := by
  rw [ENNReal.div_eq_one_iff (by simp) (by simp), ← TauCeti.unitBallVolume_def]
  refine ⟨fun h => not_lt.1 fun hk => (TauCeti.unitBallVolume_lt_two_pow hk).ne h, fun hk => ?_⟩
  interval_cases k <;> simp

end EuclideanSpace

namespace TauCeti

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Normalization of Euclidean Hausdorff measure.** Mathlib's `k`-dimensional Euclidean
Hausdorff measure is `ω_k / 2 ^ k` times the raw `k`-dimensional Hausdorff measure, where
`ω_k` is the volume of the unit ball of `EuclideanSpace ℝ (Fin k)`. For `k = 1` this is
`MeasureTheory.Measure.euclideanHausdorffMeasure_one`. -/
theorem euclideanHausdorffMeasure_eq_smul_hausdorffMeasure (k : ℕ) :
    (μHE[k] : Measure X) = (volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) / 2 ^ k) • μH[k] := by
  set ω' := volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) / 2 ^ k
  set a := addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin k))) μH[k]
  suffices ha : (a : ℝ≥0∞) = ω' by
    rw [euclideanHausdorffMeasure_def, ← ha, ENNReal.smul_def]
  -- Compare the two expressions for volume on `EuclideanSpace ℝ (Fin k)` at the unit ball.
  have hdef := congr($(EuclideanSpace.euclideanHausdorffMeasure_eq_volume k)
    (ball (0 : EuclideanSpace ℝ (Fin k)) 1))
  have hvol := congr($(EuclideanSpace.volume_eq_smul_hausdorffMeasure k)
    (ball (0 : EuclideanSpace ℝ (Fin k)) 1))
  rw [euclideanHausdorffMeasure_def, _root_.smul_apply, ENNReal.smul_def, smul_eq_mul] at hdef
  rw [_root_.smul_apply, smul_eq_mul] at hvol
  have hB0 : μH[k] (ball (0 : EuclideanSpace ℝ (Fin k)) 1) ≠ 0 := fun h0 =>
    (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin k)) one_pos).ne'
      (by rw [hvol, h0, mul_zero])
  have hBtop : μH[k] (ball (0 : EuclideanSpace ℝ (Fin k)) 1) ≠ ∞ := fun htop => by
    exact measure_ball_lt_top.ne (hvol.trans (by
      rw [htop]; exact ENNReal.mul_top (EuclideanSpace.volume_ball_div_two_pow_ne_zero k)))
  exact (ENNReal.mul_left_inj hB0 hBtop).1 (hdef.trans hvol)

/-- In dimension `k ≥ 2`, the Euclidean Hausdorff measure `μHE[k]` of a set of positive finite
measure is strictly smaller than its raw Hausdorff measure `μH[k]`, since the normalizing constant
`ω_k / 2 ^ k` is less than `1` (`TauCeti.unitBallVolume_lt_two_pow`). -/
theorem euclideanHausdorffMeasure_lt_hausdorffMeasure {k : ℕ} (hk : 2 ≤ k) {s : Set X}
    (h0 : μHE[k] s ≠ 0) (htop : μHE[k] s ≠ ∞) : μHE[k] s < μH[k] s := by
  rw [euclideanHausdorffMeasure_eq_smul_hausdorffMeasure, _root_.smul_apply,
    smul_eq_mul] at h0 htop ⊢
  have hω : volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) / 2 ^ k < 1 :=
    (ENNReal.div_lt_iff (by simp) (by simp)).2 (by
      simpa [unitBallVolume_def] using unitBallVolume_lt_two_pow hk)
  have hH0 : μH[k] s ≠ 0 := right_ne_zero_of_mul h0
  have hHtop : μH[k] s ≠ ∞ := fun h => htop (by
    rw [h, ENNReal.mul_top (EuclideanSpace.volume_ball_div_two_pow_ne_zero k)])
  simpa using ENNReal.mul_lt_mul_left hH0 hHtop hω

end TauCeti

namespace MeasureTheory.Measure

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Density comparison for Euclidean Hausdorff measure**, open-set form. If at every point `x`
of `A` there are arbitrarily small radii `r > 0` with `c ω_k r ^ k ≤ μ (closedBall x r)`, where
`ω_k r ^ k` is the volume of a ball of radius `r` in `EuclideanSpace ℝ (Fin k)`, then
`c * μHE[k] A ≤ μ U` for every open set `U` containing `A`. -/
theorem mul_euclideanHausdorffMeasure_le_measure_of_isOpen (μ : Measure X) (k : ℕ) {c : ℝ≥0∞}
    {A U : Set X} (hU : IsOpen U) (hAU : A ⊆ U)
    (h : ∀ x ∈ A, ∃ᶠ r in 𝓝[>] 0,
      c * volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r) ≤ μ (closedBall x r)) :
    c * μHE[k] A ≤ μ U := by
  rw [TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure, smul_apply, smul_eq_mul,
    ← mul_assoc]
  refine mul_hausdorffMeasure_le_measure_of_isOpen μ hU hAU fun x hx =>
    (h x hx).mp (eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) hle => ?_)
  rwa [EuclideanSpace.volume_closedBall_eq_div_mul 0 hr.le, ← mul_assoc] at hle

/-- **Density comparison for Euclidean Hausdorff measure**, outer regular form. If `μ` is outer
regular and at every point `x` of `A` there are arbitrarily small radii `r > 0` with
`c ω_k r ^ k ≤ μ (closedBall x r)`, then `c * μHE[k] A ≤ μ A`. -/
theorem mul_euclideanHausdorffMeasure_le_measure (μ : Measure X) [μ.OuterRegular] (k : ℕ)
    {c : ℝ≥0∞} {A : Set X}
    (h : ∀ x ∈ A, ∃ᶠ r in 𝓝[>] 0,
      c * volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r) ≤ μ (closedBall x r)) :
    c * μHE[k] A ≤ μ A := by
  refine le_of_forall_gt fun b hb => ?_
  obtain ⟨U, hAU, hU, hUb⟩ := A.exists_isOpen_lt_of_lt b hb
  exact (mul_euclideanHausdorffMeasure_le_measure_of_isOpen μ k hU hAU h).trans_lt hUb

/-- **Upper density comparison for Euclidean Hausdorff measure.** If at every point `x` of `A`
all small closed balls satisfy `μ (closedBall x r) ≤ c ω_k r ^ k`, where `c ≠ 0, ∞` and
`ω_k r ^ k` is the volume of a ball of radius `r` in `EuclideanSpace ℝ (Fin k)`, then
`μ A ≤ 2 ^ k * c * μHE[k] A`. -/
theorem measure_le_mul_euclideanHausdorffMeasure (μ : Measure X) (k : ℕ) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hc : c ≠ ∞) {A : Set X}
    (h : ∀ x ∈ A, ∀ᶠ r in 𝓝[>] 0,
      μ (closedBall x r) ≤ c * volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) :
    μ A ≤ 2 ^ k * c * μHE[k] A := by
  set ω' := volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) / 2 ^ k
  have hω0 : ω' ≠ 0 := EuclideanSpace.volume_ball_div_two_pow_ne_zero k
  have hωtop : ω' ≠ ∞ := EuclideanSpace.volume_ball_div_two_pow_ne_top k
  have key := measure_le_mul_hausdorffMeasure μ (d := k) (mul_ne_zero hc0 hω0)
    (ENNReal.mul_ne_top hc hωtop) fun x hx => (h x hx).mp
      (eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) hle => ?_)
  · rw [TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure, smul_apply, smul_eq_mul]
    rw [ENNReal.rpow_natCast] at key
    exact key.trans_eq (by ring)
  · rwa [EuclideanSpace.volume_closedBall_eq_div_mul 0 hr.le, ← mul_assoc] at hle

end MeasureTheory.Measure

namespace TauCeti

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Zero density outside a set**, Euclidean normalization. A null-measurable set `A` of finite
`k`-dimensional Euclidean Hausdorff measure satisfies
`μHE[k] (A ∩ closedBall x r) / (ω_k r ^ k) → 0` as `r → 0⁺` for `μHE[k]`-almost every `x ∉ A`,
where `ω_k r ^ k` is the volume of a ball of radius `r` in `EuclideanSpace ℝ (Fin k)`. -/
theorem ae_tendsto_euclideanHausdorffMeasure_inter_closedBall_div (k : ℕ) {A : Set X}
    (hA : NullMeasurableSet A μHE[k]) (hAfin : μHE[k] A ≠ ∞) :
    ∀ᵐ x ∂μHE[k], x ∉ A → Tendsto (fun r => μHE[k] (A ∩ closedBall x r) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) (𝓝 0) := by
  set ω' := volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) / 2 ^ k
  have hω0 : ω' ≠ 0 := EuclideanSpace.volume_ball_div_two_pow_ne_zero k
  have hωtop : ω' ≠ ∞ := EuclideanSpace.volume_ball_div_two_pow_ne_top k
  rw [euclideanHausdorffMeasure_eq_smul_hausdorffMeasure] at hA hAfin ⊢
  replace hAfin : μH[k] A ≠ ∞ := fun h => hAfin (by
    rw [_root_.smul_apply, smul_eq_mul, h]; exact ENNReal.mul_top hω0)
  refine ae_smul_measure ?_ _
  filter_upwards [ae_tendsto_hausdorffMeasure_inter_closedBall_div
    (hA.mono_ac (absolutelyContinuous_smul hω0)) hAfin] with x hx hxA
  refine (hx hxA).congr' (eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) => ?_)
  dsimp only
  rw [_root_.smul_apply, smul_eq_mul, EuclideanSpace.volume_closedBall_eq_div_mul 0 hr.le,
    ENNReal.mul_div_mul_left _ _ hω0 hωtop]

/-- **Zero density outside a locally finite set**, Euclidean normalization. In a proper
metric space, local finiteness of the restricted Hausdorff measure suffices; the set may
have infinite total measure. -/
theorem ae_tendsto_euclideanHausdorffMeasure_inter_closedBall_div_of_isLocallyFiniteMeasure
    [ProperSpace X] (k : ℕ) {A : Set X} (hA : NullMeasurableSet A μHE[k])
    [IsLocallyFiniteMeasure (μHE[k].restrict A)] :
    ∀ᵐ x ∂μHE[k], x ∉ A → Tendsto (fun r ↦ μHE[k] (A ∩ closedBall x r) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) (𝓝 0) := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · exact Eventually.of_forall fun x ↦ isEmptyElim x
  let x₀ := Classical.choice hX
  have hfin (j : ℕ) : μHE[k] (A ∩ ball x₀ j) ≠ ∞ := by
    rw [inter_comm, ← Measure.restrict_apply measurableSet_ball]
    exact measure_ball_lt_top.ne
  have hzero (j : ℕ) := ae_tendsto_euclideanHausdorffMeasure_inter_closedBall_div k
    (hA.inter measurableSet_ball.nullMeasurableSet) (hfin j)
  filter_upwards [ae_all_iff.mpr hzero] with x hx hxA
  obtain ⟨j, hj⟩ := exists_nat_gt (dist x x₀)
  have hxj : x ∈ ball x₀ j := mem_ball.mpr hj
  refine (hx j (fun h ↦ hxA h.1)).congr' ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (eventually_closedBall_subset (isOpen_ball.mem_nhds hxj))] with r hr
  rw [inter_assoc, inter_eq_right.mpr hr]

end TauCeti

end Normalization

namespace AffineSubspace

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Adding a base point `q` of `s` to the directions of `s` and including the result in `P` is
`IsometryEquiv.vaddConst q` followed by the inclusion of `s`. -/
theorem val_comp_vaddConst (s : AffineSubspace ℝ P) [Nonempty s] (q : s) :
    Subtype.val ∘ IsometryEquiv.vaddConst q = fun v : s.direction ↦ ((v +ᵥ q : s) : P) :=
  funext fun v ↦ by rw [Function.comp_apply, IsometryEquiv.vaddConst_apply]

/-- Adding a base point `q` of `s` to the directions of `s` is an isometry into `P`. -/
theorem isometry_coe_vadd (s : AffineSubspace ℝ P) [Nonempty s] (q : s) :
    Isometry fun v : s.direction ↦ ((v +ᵥ q : s) : P) := by
  rw [← s.val_comp_vaddConst q]
  exact isometry_subtypeVal.comp (IsometryEquiv.vaddConst q).isometry

/-- Adding a base point `q` of `s` to the directions of `s` reaches exactly the points of `s`. -/
theorem range_coe_vadd (s : AffineSubspace ℝ P) [Nonempty s] (q : s) :
    range (fun v : s.direction ↦ ((v +ᵥ q : s) : P)) = s := by
  rw [← s.val_comp_vaddConst q, range_comp, (IsometryEquiv.vaddConst q).range_eq_univ, image_univ,
    Subtype.range_coe]

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [MeasurableSpace P]
  [BorelSpace P]

/-- Volume on the direction of an affine subspace `s`, transported to `s` by adding a base point
`q`, is the Euclidean Hausdorff measure of the dimension of `s`: the volume of the set of
directions `v` with `v +ᵥ q ∈ t` is `μHE[finrank ℝ s.direction] (t ∩ s)`. -/
theorem volume_preimage_coe_vadd (s : AffineSubspace ℝ P) [Nonempty s] (q : s) (t : Set P) :
    volume ((fun v : s.direction ↦ ((v +ᵥ q : s) : P)) ⁻¹' t) =
      μHE[finrank ℝ s.direction] (t ∩ s) := by
  rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume, ← s.val_comp_vaddConst q,
    preimage_comp, (IsometryEquiv.vaddConst q).isometry.euclideanHausdorffMeasure_preimage,
    (IsometryEquiv.vaddConst q).range_eq_univ, inter_univ, euclideanHausdorffMeasure_preimage_coe]

/-- **Isodiametric inequality in an affine subspace.** The part of a set `t` lying in an affine
subspace `s` of dimension `k` has `μHE[k] (t ∩ s) ≤ (ediam t / 2) ^ k ω_k`, where `ω_k` is the
volume of the unit ball of `EuclideanSpace ℝ (Fin k)`. -/
theorem euclideanHausdorffMeasure_inter_le_ediam_div_two_pow_mul (s : AffineSubspace ℝ P)
    (t : Set P) :
    μHE[finrank ℝ s.direction] (t ∩ s) ≤ (Metric.ediam t / 2) ^ finrank ℝ s.direction *
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ s.direction))) 1) := by
  rcases isEmpty_or_nonempty s with hs | hs
  · have : t ∩ (s : Set P) = ∅ := eq_empty_of_forall_notMem fun x hx => hs.false ⟨x, hx.2⟩
    simp [this]
  obtain ⟨q⟩ := id hs
  rw [← s.volume_preimage_coe_vadd q t]
  refine (Measure.addHaar_le_ediam_div_two_pow_mul_addHaar_ball volume _).trans ?_
  gcongr
  · rw [← (s.isometry_coe_vadd q).ediam_image]
    exact Metric.ediam_mono (image_preimage_subset _ _)
  · exact (TauCeti.volume_ball_eq_of_finrank_eq (finrank_euclideanSpace_fin).symm _ _ _).le

end AffineSubspace

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section Translate

variable (U : Submodule ℝ E) [FiniteDimensional ℝ U] (a : E)

/-- The Euclidean Hausdorff measure of the dimension of a finite-dimensional subspace `U`,
restricted to the affine subspace through `a` with direction `U`, is the image of the Lebesgue
measure of `U` under `v ↦ a + v`. -/
theorem euclideanHausdorffMeasure_restrict_mk'_eq_map :
    μHE[finrank ℝ U].restrict (AffineSubspace.mk' a U : Set E) =
      (volume : Measure U).map fun v : U ↦ a + (v : E) := by
  rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
    (U.isometry_add_coe a).map_euclideanHausdorffMeasure, AffineSubspace.range_add_coe_eq_mk']

/-- The Euclidean Hausdorff measure of the dimension of a finite-dimensional subspace, restricted
to a translate of the subspace, is locally finite. -/
instance isLocallyFiniteMeasure_euclideanHausdorffMeasure_restrict_mk' :
    IsLocallyFiniteMeasure (μHE[finrank ℝ U].restrict (AffineSubspace.mk' a U : Set E)) := by
  have he := U.isometry_add_coe a
  refine ⟨fun x ↦ ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos, ?_⟩⟩
  rw [U.euclideanHausdorffMeasure_restrict_mk'_eq_map a,
    Measure.map_apply he.continuous.measurable measurableSet_closedBall]
  exact (Metric.isCompact_of_isClosed_isBounded (Metric.isClosed_closedBall.preimage he.continuous)
    (he.antilipschitzWith.isBounded_preimage Metric.isBounded_closedBall)).measure_lt_top

/-- The indicator of the affine subspace through `a` with direction a subspace `U` of dimension
`k` is locally integrable for `μHE[k]`. -/
theorem locallyIntegrable_indicator_mk' {k : ℕ} (hU : finrank ℝ U = k) :
    LocallyIntegrable ((AffineSubspace.mk' a U : Set E).indicator (1 : E → ℝ)) μHE[k] := by
  subst hU
  have : FiniteDimensional ℝ (AffineSubspace.mk' a U).direction := by
    rwa [AffineSubspace.direction_mk']
  have hm := (AffineSubspace.mk' a U).measurableSet_of_finiteDimensional
  intro x
  obtain ⟨s, hs, h⟩ := locallyIntegrable_const (1 : ℝ)
    (μ := μHE[finrank ℝ U].restrict (AffineSubspace.mk' a U : Set E)) x
  refine ⟨s, hs, ?_⟩
  rwa [IntegrableOn, integrable_indicator_iff hm, IntegrableOn, Measure.restrict_comm hm]

variable {U a} in
/-- The Euclidean Hausdorff measure of the dimension of a finite-dimensional subspace, restricted
to a translate of the subspace, gives a sphere of nonzero radius about a point of the translate
measure zero. -/
theorem euclideanHausdorffMeasure_restrict_mk'_apply_sphere {x : E}
    (hx : x ∈ AffineSubspace.mk' a U) {r : ℝ} (hr : r ≠ 0) :
    μHE[finrank ℝ U].restrict (AffineSubspace.mk' a U : Set E) (Metric.sphere x r) = 0 := by
  have h := (U.isometry_add_coe x).preimage_sphere 0 r
  rw [ZeroMemClass.coe_zero, add_zero] at h
  rw [← AffineSubspace.mk'_eq hx, AffineSubspace.direction_mk',
    U.euclideanHausdorffMeasure_restrict_mk'_eq_map x,
    (U.isometry_add_coe x).isClosedEmbedding.measurableEmbedding.map_apply, h,
    Measure.addHaar_sphere_of_ne_zero volume _ hr]

variable {U a} in
/-- The Euclidean Hausdorff measure of the dimension of a finite-dimensional subspace, restricted
to a translate of the subspace, gives an open ball about a point of the translate the volume of the
ball of the same radius in Euclidean space of that dimension. -/
theorem euclideanHausdorffMeasure_restrict_mk'_apply_ball {x : E}
    (hx : x ∈ AffineSubspace.mk' a U) (r : ℝ) :
    μHE[finrank ℝ U].restrict (AffineSubspace.mk' a U : Set E) (Metric.ball x r) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ U))) r) := by
  have h := (U.isometry_add_coe x).preimage_ball 0 r
  rw [ZeroMemClass.coe_zero, add_zero] at h
  rw [← AffineSubspace.mk'_eq hx, AffineSubspace.direction_mk',
    U.euclideanHausdorffMeasure_restrict_mk'_eq_map x,
    (U.isometry_add_coe x).isClosedEmbedding.measurableEmbedding.map_apply, h,
    TauCeti.volume_ball_eq_of_finrank_eq finrank_euclideanSpace_fin.symm _ 0 r]

/-- The Euclidean Hausdorff measure of the dimension of a finite-dimensional subspace `U`,
restricted to `U`, is the image of the Lebesgue measure of `U` under the inclusion. -/
theorem euclideanHausdorffMeasure_restrict_eq_map :
    μHE[finrank ℝ U].restrict (U : Set E) = (volume : Measure U).map Subtype.val := by
  simpa only [AffineSubspace.mk'_zero, coe_toAffineSubspace, zero_add] using
    U.euclideanHausdorffMeasure_restrict_mk'_eq_map 0

/-- The Euclidean Hausdorff measure of the dimension of a finite-dimensional subspace, restricted
to the subspace, is locally finite. -/
instance isLocallyFiniteMeasure_euclideanHausdorffMeasure_restrict :
    IsLocallyFiniteMeasure (μHE[finrank ℝ U].restrict (U : Set E)) := by
  simpa only [AffineSubspace.mk'_zero, coe_toAffineSubspace] using
    U.isLocallyFiniteMeasure_euclideanHausdorffMeasure_restrict_mk' 0

end Translate

/-- The measure `μHE[k]⌞T`, with `k` the dimension of the subspace `T`, of a set `s`, measurable or
not, is the volume of the part of `s` in `T`. -/
theorem euclideanHausdorffMeasure_restrict_apply (T : Submodule ℝ E) [FiniteDimensional ℝ T]
    (s : Set E) :
    μHE[finrank ℝ T].restrict (T : Set E) s = volume (Subtype.val ⁻¹' s : Set T) := by
  rw [T.euclideanHausdorffMeasure_restrict_eq_map]
  exact (MeasurableEmbedding.subtypeVal T.isClosed_of_finiteDimensional.measurableSet).map_apply _ s

/-- The measure `μHE[k]⌞T`, with `k` the dimension of the subspace `T`, gives a sphere of nonzero
radius about a point of `T` measure zero. -/
theorem euclideanHausdorffMeasure_restrict_apply_sphere {T : Submodule ℝ E} [FiniteDimensional ℝ T]
    {x : E} (hx : x ∈ T) {r : ℝ} (hr : r ≠ 0) :
    μHE[finrank ℝ T].restrict (T : Set E) (Metric.sphere x r) = 0 := by
  simpa only [AffineSubspace.mk'_zero, coe_toAffineSubspace] using
    euclideanHausdorffMeasure_restrict_mk'_apply_sphere (U := T) (a := 0) (by simpa using hx) hr

/-- The measure `μHE[k]⌞T`, with `k` the dimension of the subspace `T`, gives an open ball about a
point of `T` the volume of the ball of the same radius in `k`-dimensional Euclidean space. -/
theorem euclideanHausdorffMeasure_restrict_apply_ball {T : Submodule ℝ E} [FiniteDimensional ℝ T]
    {x : E} (hx : x ∈ T) (r : ℝ) :
    μHE[finrank ℝ T].restrict (T : Set E) (Metric.ball x r) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ T))) r) := by
  simpa only [AffineSubspace.mk'_zero, coe_toAffineSubspace] using
    euclideanHausdorffMeasure_restrict_mk'_apply_ball (U := T) (a := 0) (by simpa using hx) r

/-- The measure `μHE[k]⌞T` of a `k`-dimensional subspace `T` satisfies the bound
`μHE[k]⌞T (B_R(x)) ≤ ω_k Rᵏ` for every radius `R` and every point `x` of the space, with equality
about the points of `T` for `R > 0`: the ball about `x` meets `T` inside the ball of the same radius
about the orthogonal projection of `x` to `T`. -/
theorem euclideanHausdorffMeasure_restrict_apply_ball_le (T : Submodule ℝ E) [FiniteDimensional ℝ T]
    (x : E) (R : ℝ) :
    μHE[finrank ℝ T].restrict (T : Set E) (Metric.ball x R) ≤
      TauCeti.unitBallVolume (finrank ℝ T) * ENNReal.ofReal R ^ finrank ℝ T := by
  rcases le_or_gt R 0 with hR | hR
  · simp [Metric.ball_eq_empty.2 hR]
  have hsub : Metric.ball x R ∩ T ⊆ Metric.ball (T.starProjection x) R ∩ T := fun t ⟨htx, ht⟩ ↦ by
    refine ⟨?_, ht⟩
    rw [Metric.mem_ball, dist_eq_norm, ← T.starProjection_eq_self_iff.2 ht, ← map_sub]
    exact (T.norm_starProjection_apply_le _).trans_lt (dist_eq_norm t x ▸ htx)
  calc μHE[finrank ℝ T].restrict (T : Set E) (Metric.ball x R)
      ≤ μHE[finrank ℝ T].restrict (T : Set E) (Metric.ball (T.starProjection x) R) := by
        rw [Measure.restrict_apply measurableSet_ball, Measure.restrict_apply measurableSet_ball]
        exact measure_mono hsub
    _ = _ := by
        rw [euclideanHausdorffMeasure_restrict_apply_ball (T.starProjection_apply_mem x),
          TauCeti.volume_ball_eq_unitBallVolume_mul _ hR, finrank_euclideanSpace_fin]

/-- The measure `μHE[k]⌞T`, with `k` the dimension of the subspace `T`, gives a closed ball about a
point of `T` the volume of the closed ball of the same radius in `k`-dimensional Euclidean
space. -/
theorem euclideanHausdorffMeasure_restrict_apply_closedBall {T : Submodule ℝ E}
    [FiniteDimensional ℝ T] {x : E} (hx : x ∈ T) (r : ℝ) :
    μHE[finrank ℝ T].restrict (T : Set E) (Metric.closedBall x r) =
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ T))) r) := by
  rw [T.euclideanHausdorffMeasure_restrict_apply,
    ← Subtype.coe_mk x hx, isometry_subtypeVal.preimage_closedBall,
    TauCeti.volume_closedBall_eq_of_finrank_eq finrank_euclideanSpace_fin.symm _ 0 r]

/-- If `μHE[k]` restricts to the same measure on a subspace `T₁` with `finrank ℝ T₁ = k` and on a
subspace `T₂`, then `T₁ ≤ T₂`. If `T₁` is finite-dimensional, a proper subspace of it is null. If it
is not, then `k = 0` and `μHE[k]` is counting measure. -/
theorem le_of_euclideanHausdorffMeasure_restrict_eq {T₁ T₂ : Submodule ℝ E} {k : ℕ}
    (h : μHE[k].restrict (T₁ : Set E) = μHE[k].restrict (T₂ : Set E)) (h₁ : finrank ℝ T₁ = k) :
    T₁ ≤ T₂ := by
  by_cases hfin : FiniteDimensional ℝ T₁
  · subst h₁
    by_contra hle
    have hm₁ : MeasurableSet (T₁ : Set E) := T₁.isClosed_of_finiteDimensional.measurableSet
    have hm : MeasurableSet ((T₁ ⊓ T₂ : Submodule ℝ E) : Set E) :=
      (T₁ ⊓ T₂).isClosed_of_finiteDimensional.measurableSet
    have h₂ : μHE[finrank ℝ T₁].restrict (T₁ : Set E) T₁ =
        μHE[finrank ℝ T₁].restrict (T₁ : Set E) (T₁ ⊓ T₂ : Submodule ℝ E) := by
      nth_rw 1 [h]
      rw [Measure.restrict_apply hm₁, Measure.restrict_apply hm, coe_inf, inter_right_comm,
        inter_self]
    rw [T₁.euclideanHausdorffMeasure_restrict_apply, T₁.euclideanHausdorffMeasure_restrict_apply,
      Subtype.coe_preimage_self] at h₂
    exact isOpen_univ.measure_ne_zero volume univ_nonempty <| h₂.trans <|
      Measure.addHaar_submodule volume ((T₁ ⊓ T₂).comap T₁.subtype) fun htop ↦
        hle ((comap_subtype_eq_top.1 htop).trans inf_le_right)
  · obtain rfl : k = 0 := h₁.symm.trans (finrank_of_not_finite hfin)
    intro v hv
    have hv' := congrArg (· {v}) h
    by_contra hv₂
    simp [Measure.restrict_apply (measurableSet_singleton v), hv, hv₂] at hv'

/-- **The restricted Euclidean Hausdorff measure determines the subspace.** Two subspaces with
`finrank ℝ T = k` on which `μHE[k]` restricts to the same measure are equal. -/
theorem eq_of_euclideanHausdorffMeasure_restrict_eq {T₁ T₂ : Submodule ℝ E} {k : ℕ}
    (h : μHE[k].restrict (T₁ : Set E) = μHE[k].restrict (T₂ : Set E)) (h₁ : finrank ℝ T₁ = k)
    (h₂ : finrank ℝ T₂ = k) : T₁ = T₂ :=
  (le_of_euclideanHausdorffMeasure_restrict_eq h h₁).antisymm
    (le_of_euclideanHausdorffMeasure_restrict_eq h.symm h₂)

end Submodule

namespace AffineSubspace

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MetricSpace P] [NormedAddTorsor V P] [MeasurableSpace P] [BorelSpace P]

/-- The measure `μHE[k]⌞s` of an affine subspace `s` of dimension `k` satisfies the bound
`μHE[k]⌞s (B_R(x)) ≤ ω_k Rᵏ` for every radius `R` and every point `x`: translating by a base point
`q` of `s` carries it to the bound for the direction of `s` about `x -ᵥ q`. -/
theorem euclideanHausdorffMeasure_restrict_apply_ball_le (s : AffineSubspace ℝ P) (x : P) (R : ℝ) :
    μHE[finrank ℝ s.direction].restrict (s : Set P) (Metric.ball x R) ≤
      TauCeti.unitBallVolume (finrank ℝ s.direction) *
        ENNReal.ofReal R ^ finrank ℝ s.direction := by
  rcases isEmpty_or_nonempty s with hs | hs
  · simp [Set.eq_empty_of_isEmpty (s : Set P)]
  borelize V
  rw [Measure.restrict_apply measurableSet_ball]
  obtain ⟨q⟩ := id hs
  have hpre : (fun v : s.direction ↦ ((v +ᵥ q : s) : P)) ⁻¹' Metric.ball x R =
      Subtype.val ⁻¹' Metric.ball (x -ᵥ (q : P)) R := by
    ext v
    rw [mem_preimage, mem_preimage, Metric.mem_ball, Metric.mem_ball, coe_vadd,
      dist_eq_norm_vsub V, dist_eq_norm, vadd_vsub_assoc, ← neg_vsub_eq_vsub_rev, ← sub_eq_add_neg]
  rw [← s.volume_preimage_coe_vadd q, hpre,
    ← s.direction.euclideanHausdorffMeasure_restrict_apply (Metric.ball _ R)]
  exact s.direction.euclideanHausdorffMeasure_restrict_apply_ball_le _ R

end AffineSubspace

namespace TauCeti

open scoped RealInnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ν : F}

/-- The affine subspace through `x` with direction the orthogonal complement of the line spanned by
`ν` is the hyperplane `{y | ⟪y, ν⟫ = ⟪x, ν⟫}`. -/
theorem coe_mk'_orthogonal_span_singleton (x ν : F) :
    (AffineSubspace.mk' x (ℝ ∙ ν)ᗮ : Set F) = {y | ⟪y, ν⟫ = ⟪x, ν⟫} := by
  ext y
  simp [AffineSubspace.mem_mk', Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
    sub_eq_zero]

/-- Translating the orthogonal complement by `c • ν` parametrizes the hyperplane at signed
distance `c` for a unit normal `ν`. -/
theorem range_smul_add_coe_orthogonal (hν : ‖ν‖ = 1) (c : ℝ) :
    range (fun y : (ℝ ∙ ν)ᗮ ↦ c • ν + (y : F)) = {x | ⟪x, ν⟫ = c} := by
  ext x
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨y, rfl⟩
    have hy : ⟪(y : F), ν⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.1 y.property
    simp [inner_add_left, real_inner_smul_left, hν, hy]
  · have hy : x - c • ν ∈ (ℝ ∙ ν)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hν, hx.out]
      ring
    exact ⟨⟨x - c • ν, hy⟩, by simp⟩

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- **Hausdorff measure on a hyperplane.** For a unit vector `ν`, the `(n - 1)`-dimensional
Hausdorff measure of the hyperplane `{x | ⟪x, ν⟫ = c}` is the image of the Lebesgue measure of
the orthogonal complement `(ℝ ∙ ν)ᗮ` under `y ↦ c • ν + y`. -/
theorem euclideanHausdorffMeasure_restrict_setOf_inner_eq (hν : ‖ν‖ = 1) (c : ℝ) :
    μHE[finrank ℝ F - 1].restrict {x | ⟪x, ν⟫ = c} =
      (volume : Measure (ℝ ∙ ν)ᗮ).map fun y : (ℝ ∙ ν)ᗮ => c • ν + (y : F) := by
  have hν0 : ν ≠ 0 := norm_ne_zero_iff.1 (hν ▸ one_ne_zero)
  have : Nontrivial F := ⟨⟨ν, 0, hν0⟩⟩
  have : Fact (finrank ℝ F = finrank ℝ F - 1 + 1) := ⟨(Nat.sub_add_cancel finrank_pos).symm⟩
  rw [← range_smul_add_coe_orthogonal hν c, AffineSubspace.range_add_coe_eq_mk',
    ← Submodule.euclideanHausdorffMeasure_restrict_mk'_eq_map,
    Submodule.finrank_orthogonal_span_singleton (n := finrank ℝ F - 1) hν0]

/-- **A hyperplane has infinite Hausdorff measure.** For a unit vector `ν` of a space of dimension
`n ≥ 2`, the hyperplane `{x | ⟪x, ν⟫ = c}` has infinite `μHE[n - 1]` measure. -/
theorem euclideanHausdorffMeasure_setOf_inner_eq_eq_top (hF : 2 ≤ finrank ℝ F) (hν : ‖ν‖ = 1)
    (c : ℝ) : μHE[finrank ℝ F - 1] {x | ⟪x, ν⟫ = c} = ∞ := by
  have hν0 : ν ≠ 0 := norm_ne_zero_iff.1 (hν ▸ one_ne_zero)
  have : Nontrivial (ℝ ∙ ν)ᗮ := by
    have h := (ℝ ∙ ν).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hν0] at h
    exact (Module.finrank_pos_iff (R := ℝ)).1 (by omega)
  rw [← Measure.restrict_apply_univ, euclideanHausdorffMeasure_restrict_setOf_inner_eq hν,
    Measure.map_apply (Submodule.isometry_add_coe (ℝ ∙ ν)ᗮ (c • ν)).continuous.measurable
      MeasurableSet.univ,
    preimage_univ]
  exact measure_univ_of_isAddLeftInvariant _

/-- **Isodiametric inequality on a hyperplane.** For a unit vector `ν` of a space of dimension `n`,
the part of a set `t` on the hyperplane `{x | ⟪x, ν⟫ = c}` has
`μHE[n - 1] (t ∩ {x | ⟪x, ν⟫ = c}) ≤ (ediam t / 2) ^ (n - 1) ω_{n-1}`, where `ω_{n-1}` is the volume
of the unit ball of `EuclideanSpace ℝ (Fin (n - 1))`. -/
theorem euclideanHausdorffMeasure_inter_setOf_inner_eq_le (hν : ‖ν‖ = 1) (c : ℝ) (t : Set F) :
    μHE[finrank ℝ F - 1] (t ∩ {x | ⟪x, ν⟫ = c}) ≤ (Metric.ediam t / 2) ^ (finrank ℝ F - 1) *
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ F - 1))) 1) := by
  have hν0 : ν ≠ 0 := norm_ne_zero_iff.1 (hν ▸ one_ne_zero)
  have : Nontrivial F := ⟨⟨ν, 0, hν0⟩⟩
  have : Fact (finrank ℝ F = finrank ℝ F - 1 + 1) := ⟨(Nat.sub_add_cancel finrank_pos).symm⟩
  -- The hyperplane is the affine subspace through `c • ν` with direction `(ℝ ∙ ν)ᗮ`.
  set S := AffineSubspace.mk' (c • ν) (ℝ ∙ ν)ᗮ
  have hS : (S : Set F) = {x | ⟪x, ν⟫ = c} := by
    simp [S, coe_mk'_orthogonal_span_singleton, real_inner_smul_left, hν]
  have hdim : finrank ℝ S.direction = finrank ℝ F - 1 := by
    rw [AffineSubspace.direction_mk',
      Submodule.finrank_orthogonal_span_singleton (n := finrank ℝ F - 1) hν0]
  have h := S.euclideanHausdorffMeasure_inter_le_ediam_div_two_pow_mul t
  rwa [hS, hdim] at h

/-- **Hausdorff measure of a disc in a hyperplane.** For a unit vector `ν` of a space of dimension
`n` and `r > 0`, the part of the hyperplane `{y | ⟪y, ν⟫ = ⟪x, ν⟫}` through `x` lying in the ball
`B(x, r)` has `μHE[n - 1]` measure `ω_{n-1} r ^ (n - 1)`, where `ω_{n-1}` is the volume of the unit
ball of `EuclideanSpace ℝ (Fin (n - 1))`. -/
theorem euclideanHausdorffMeasure_ball_inter_setOf_inner_eq (hν : ‖ν‖ = 1) (x : F) {r : ℝ}
    (hr : 0 < r) :
    μHE[finrank ℝ F - 1] (Metric.ball x r ∩ {y | ⟪y, ν⟫ = ⟪x, ν⟫}) =
      ENNReal.ofReal r ^ (finrank ℝ F - 1) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ F - 1))) 1) := by
  have hν0 : ν ≠ 0 := norm_ne_zero_iff.1 (hν ▸ one_ne_zero)
  have : Nontrivial F := ⟨⟨ν, 0, hν0⟩⟩
  have : Fact (finrank ℝ F = finrank ℝ F - 1 + 1) := ⟨(Nat.sub_add_cancel finrank_pos).symm⟩
  have h := Submodule.euclideanHausdorffMeasure_restrict_mk'_apply_ball
    (AffineSubspace.self_mem_mk' x (ℝ ∙ ν)ᗮ) r
  rw [coe_mk'_orthogonal_span_singleton,
    Submodule.finrank_orthogonal_span_singleton (n := finrank ℝ F - 1) hν0,
    Measure.restrict_apply measurableSet_ball] at h
  rw [h, Measure.addHaar_ball_of_pos _ _ hr, finrank_euclideanSpace_fin, ENNReal.ofReal_pow hr.le]

/-- Integrals over the hyperplane `{x | ⟪x, ν⟫ = c}` against Hausdorff measure are integrals over
`(ℝ ∙ ν)ᗮ` against Lebesgue measure. -/
theorem setIntegral_setOf_inner_eq (hν : ‖ν‖ = 1) (c : ℝ) {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (g : F → G) :
    ∫ x in {x | ⟪x, ν⟫ = c}, g x ∂μHE[finrank ℝ F - 1] = ∫ y : (ℝ ∙ ν)ᗮ, g (c • ν + y) := by
  have hι := (Submodule.isometry_add_coe (ℝ ∙ ν)ᗮ (c • ν)).isClosedEmbedding.measurableEmbedding
  rw [euclideanHausdorffMeasure_restrict_setOf_inner_eq hν, hι.integral_map]

/-- A continuous compactly supported function is integrable on the hyperplane
`{x | ⟪x, ν⟫ = c}` against Hausdorff measure. -/
theorem integrableOn_setOf_inner_eq (hν : ‖ν‖ = 1) (c : ℝ) {G : Type*}
    [NormedAddCommGroup G] {g : F → G}
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    IntegrableOn g {x | ⟪x, ν⟫ = c} μHE[finrank ℝ F - 1] := by
  have he := (Submodule.isometry_add_coe (ℝ ∙ ν)ᗮ (c • ν)).isClosedEmbedding
  rw [IntegrableOn, euclideanHausdorffMeasure_restrict_setOf_inner_eq hν,
    he.measurableEmbedding.integrable_map_iff]
  exact (hg.comp he.continuous).integrable_of_hasCompactSupport (hgc.comp_isClosedEmbedding he)

end TauCeti
