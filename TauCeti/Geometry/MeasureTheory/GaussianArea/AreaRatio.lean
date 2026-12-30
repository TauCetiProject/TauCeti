/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.GaussianArea.Basic
public import TauCeti.Geometry.MeasureTheory.VolumeGrowth
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Geometry.MeasureTheory.GaussianArea.AffineSubspace
import TauCeti.Geometry.MeasureTheory.GaussianArea.Radial

/-!
# Bounded area ratios and finite entropy

The area ratios of a measure `μ`, read in dimension `k`, are the numbers `R⁻ᵏ μ (B_R(y))` for all
centres `y` and all radii `R > 0`. They control the Colding–Minicozzi entropy `λ(μ)`, and are
controlled by it: with `ω_k` the volume of the unit ball of `ℝᵏ`,

* if all area ratios are at most `Λ`, then `λ(μ) ≤ Λ / ω_k`;
* conversely, when open sets are measurable, `R⁻ᵏ μ (B_R(y)) ≤ (4π)^(k/2) exp (1/4) λ(μ)`.

So, when open sets are measurable, the entropy is finite exactly when the area ratios are bounded,
and the same holds uniformly for families of measures, such as the time slices of a mean curvature
flow. The first bound is an equality for a nonempty `k`-dimensional affine subspace, whose area
ratios are at most `ω_k` and whose entropy is `1`.

Bounded area ratios are `MeasureTheory.Measure.HasBoundedAreaRatios`, defined in
`TauCeti.Geometry.MeasureTheory.VolumeGrowth` for families of measures.

## Main results

* `MeasureTheory.Measure.coldingMinicozziEntropy_le_div_of_measure_ball_le`: a bound on the area
  ratios bounds the entropy.
* `MeasureTheory.Measure.measure_ball_le_mul_coldingMinicozziEntropy`: the entropy bounds the area
  ratios.
* `MeasureTheory.Measure.iSup_coldingMinicozziEntropy_le_div_of_measure_ball_le` and
  `MeasureTheory.Measure.measure_ball_le_mul_iSup_coldingMinicozziEntropy`: the same two bounds for
  a family of measures.
* `MeasureTheory.Measure.coldingMinicozziEntropy_lt_top_iff` and
  `MeasureTheory.Measure.hasBoundedAreaRatios_iff_iSup_coldingMinicozziEntropy_lt_top`: finite
  entropy is bounded area ratios, for a measure and for a family.
* `AffineSubspace.hasBoundedAreaRatios_euclideanHausdorffMeasure_restrict`: the affine subspaces of
  dimension `k` have uniformly bounded area ratios in dimension `k`.
* `MeasureTheory.Measure.not_hasBoundedAreaRatios_volume`: Lebesgue measure has unbounded area
  ratios in every dimension other than that of the space.

## References

* T. H. Colding and W. P. Minicozzi II, *Generic mean curvature flow I; generic singularities*,
  Annals of Mathematics, equations (0.5)–(0.6).
* J. D. Lotay, F. Schulze and G. Székelyhidi, *Ancient solutions and translators of Lagrangian mean
  curvature flow*, Publ. Math. IHÉS 140 (2024), §2.2 (bounded area ratios).
-/

public section

open MeasureTheory Metric Module Real TauCeti
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {k : ℕ}

section Bounds

variable {μ : Measure X}

/-- **Area ratios about a point bound the Gaussian areas about it.** If `μ (B_R(y)) ≤ Λ Rᵏ` for
every radius `R > 0`, then `F_{y,t}(μ) ≤ Λ / ω_k` for every `t > 0`. -/
theorem gaussianArea_le_div_of_measure_ball_le {y : X} {Λ : ℝ≥0∞}
    (h : ∀ R, 0 < R → μ (ball y R) ≤ Λ * ENNReal.ofReal R ^ k) {t : ℝ} (ht : 0 < t) :
    μ.gaussianArea k y t ≤ Λ / unitBallVolume k := by
  -- Compare with Lebesgue measure on `ℝᵏ`, whose balls have mass `ω_k Rᵏ` and whose Gaussian
  -- areas are `1`.
  refine (gaussianArea_le_mul_of_measure_ball_le k (ν := volume)
    (y := (0 : EuclideanSpace ℝ (Fin k))) (c := Λ / unitBallVolume k)
    (fun R hR ↦ ?_) ht).trans_eq ?_
  · rw [volume_ball_eq_unitBallVolume_mul _ hR, finrank_euclideanSpace_fin, ← mul_assoc,
      ENNReal.div_mul_cancel (unitBallVolume_ne_zero k) (unitBallVolume_ne_top k)]
    exact h R hR
  · simp [gaussianArea_volume k _ ht]

/-- **Bounded area ratios bound the entropy.** If `μ (B_R(y)) ≤ Λ Rᵏ` for every centre `y` and
every radius `R > 0`, then the entropy of `μ` in dimension `k` is at most `Λ / ω_k`. -/
theorem coldingMinicozziEntropy_le_div_of_measure_ball_le {Λ : ℝ≥0∞}
    (h : ∀ y R, 0 < R → μ (ball y R) ≤ Λ * ENNReal.ofReal R ^ k) :
    μ.coldingMinicozziEntropy k ≤ Λ / unitBallVolume k :=
  (coldingMinicozziEntropy_le_iff _ _).2 fun y _ ↦ gaussianArea_le_div_of_measure_ball_le (h y)

/-- **The entropy bounds the masses of closed balls**: `μ (closedBall y R)` is at most
`(4π)^(k/2) exp (1/4) Rᵏ λ(μ)` for every `R > 0`, by the Gaussian area about `y` at the time
`R²`. -/
theorem measure_closedBall_le_mul_coldingMinicozziEntropy [OpensMeasurableSpace X] (μ : Measure X)
    (k : ℕ) (y : X) {R : ℝ} (hR : 0 < R) :
    μ (closedBall y R) ≤ ENNReal.ofReal ((4 * π) ^ ((k : ℝ) / 2) * exp (1 / 4)) *
      ENNReal.ofReal R ^ k * μ.coldingMinicozziEntropy k := by
  have hR₂ : 0 < R ^ 2 := by positivity
  have h := (ofReal_mul_measure_closedBall_le_gaussianArea μ k y R hR₂.le).trans
    (gaussianArea_le_coldingMinicozziEntropy μ k y hR₂)
  have hsq : (R ^ 2) ^ ((k : ℝ) / 2) = R ^ k := by
    rw [← pow_sqrt_eq_rpow hR₂.le, sqrt_sq hR.le]
  have hpow : (4 * π * R ^ 2) ^ (-(k : ℝ) / 2) = ((4 * π) ^ ((k : ℝ) / 2) * R ^ k)⁻¹ := by
    rw [neg_div, rpow_neg (by positivity), mul_rpow (by positivity) (by positivity), hsq]
  have hexp : exp (-(R ^ 2) / (4 * R ^ 2)) = (exp (1 / 4))⁻¹ := by
    rw [← exp_neg]
    congr 1
    field_simp
  have hone : (4 * π) ^ ((k : ℝ) / 2) * exp (1 / 4) * R ^ k *
      ((4 * π * R ^ 2) ^ (-(k : ℝ) / 2) * exp (-(R ^ 2) / (4 * R ^ 2))) = 1 := by
    rw [hpow, hexp]
    field_simp
  rw [← ENNReal.ofReal_pow hR.le, ← ENNReal.ofReal_mul (by positivity)]
  calc μ (closedBall y R)
      = ENNReal.ofReal ((4 * π) ^ ((k : ℝ) / 2) * exp (1 / 4) * R ^ k) *
          (ENNReal.ofReal ((4 * π * R ^ 2) ^ (-(k : ℝ) / 2) * exp (-(R ^ 2) / (4 * R ^ 2))) *
            μ (closedBall y R)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hone, ENNReal.ofReal_one, one_mul]
    _ ≤ _ := by gcongr

/-- **The entropy bounds the area ratios**: `μ (B_R(y)) ≤ (4π)^(k/2) exp (1/4) Rᵏ λ(μ)` for every
centre `y` and every radius `R`. -/
theorem measure_ball_le_mul_coldingMinicozziEntropy [OpensMeasurableSpace X] (μ : Measure X)
    (k : ℕ) (y : X) (R : ℝ) :
    μ (ball y R) ≤ ENNReal.ofReal ((4 * π) ^ ((k : ℝ) / 2) * exp (1 / 4)) *
      ENNReal.ofReal R ^ k * μ.coldingMinicozziEntropy k := by
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  · exact (measure_mono ball_subset_closedBall).trans
      (measure_closedBall_le_mul_coldingMinicozziEntropy μ k y hR)

end Bounds

/-! ### Families of measures -/

variable {ι : Sort*} {μ : ι → Measure X}

/-- **Uniformly bounded area ratios bound the entropy of a family.** If `μ_i (B_R(y)) ≤ Λ Rᵏ` for
every index `i`, every centre `y` and every radius `R > 0`, then the entropy of the family, the
supremum of the entropies of its members, is at most `Λ / ω_k`. -/
theorem iSup_coldingMinicozziEntropy_le_div_of_measure_ball_le {Λ : ℝ≥0∞}
    (h : ∀ i y R, 0 < R → μ i (ball y R) ≤ Λ * ENNReal.ofReal R ^ k) :
    ⨆ i, (μ i).coldingMinicozziEntropy k ≤ Λ / unitBallVolume k :=
  iSup_le fun i ↦ coldingMinicozziEntropy_le_div_of_measure_ball_le (h i)

/-- **The entropy of a family bounds the area ratios of its members**: `μ_i (B_R(y))` is at most
`(4π)^(k/2) exp (1/4) Rᵏ` times the supremum of the entropies, for every index `i`, every centre `y`
and every radius `R`. -/
theorem measure_ball_le_mul_iSup_coldingMinicozziEntropy [OpensMeasurableSpace X]
    (μ : ι → Measure X) (k : ℕ) (i : ι) (y : X) (R : ℝ) :
    μ i (ball y R) ≤ ENNReal.ofReal ((4 * π) ^ ((k : ℝ) / 2) * exp (1 / 4)) *
      ENNReal.ofReal R ^ k * ⨆ j, (μ j).coldingMinicozziEntropy k := by
  refine (measure_ball_le_mul_coldingMinicozziEntropy (μ i) k y R).trans ?_
  gcongr
  exact le_iSup (fun j ↦ (μ j).coldingMinicozziEntropy k) i

/-- **Bounded area ratios and finite entropy.** A family of measures has bounded area ratios in
dimension `k` exactly when its entropy, the supremum of the entropies of its members, is finite. -/
theorem hasBoundedAreaRatios_iff_iSup_coldingMinicozziEntropy_lt_top [OpensMeasurableSpace X] :
    HasBoundedAreaRatios μ k ↔ ⨆ i, (μ i).coldingMinicozziEntropy k < ∞ := by
  rw [hasBoundedAreaRatios_iff]
  constructor
  · rintro ⟨Λ, hΛ⟩
    exact (iSup_coldingMinicozziEntropy_le_div_of_measure_ball_le fun i y R _ ↦
      hΛ i y R).trans_lt (ENNReal.div_lt_top ENNReal.coe_ne_top (unitBallVolume_ne_zero k))
  · intro h
    obtain ⟨Λ, hΛ, -⟩ := ENNReal.lt_iff_exists_coe.1 <|
      ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := (4 * π) ^ ((k : ℝ) / 2) * exp (1 / 4))) h
    refine ⟨Λ, fun i y R ↦ ?_⟩
    rw [← hΛ, mul_right_comm]
    exact measure_ball_le_mul_iSup_coldingMinicozziEntropy μ k i y R

/-- **Finite entropy is bounded area ratios.** A measure has finite entropy in dimension `k` exactly
when there is `Λ < ∞` with `μ (B_R(y)) ≤ Λ Rᵏ` for every centre `y` and every radius `R`. -/
theorem coldingMinicozziEntropy_lt_top_iff [OpensMeasurableSpace X] {μ : Measure X} :
    μ.coldingMinicozziEntropy k < ∞ ↔
      ∃ Λ : ℝ≥0, ∀ y R, μ (ball y R) ≤ Λ * ENNReal.ofReal R ^ k := by
  simpa [hasBoundedAreaRatios_iff] using
    (hasBoundedAreaRatios_iff_iSup_coldingMinicozziEntropy_lt_top (μ := fun _ : Unit ↦ μ)
      (k := k)).symm

/-- Lebesgue measure on a Euclidean space, read in a dimension other than that of the space, has
unbounded area ratios. -/
theorem not_hasBoundedAreaRatios_volume {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nonempty ι]
    (hk : k ≠ finrank ℝ E) : ¬ HasBoundedAreaRatios (fun _ : ι ↦ (volume : Measure E)) k := by
  rw [hasBoundedAreaRatios_iff_iSup_coldingMinicozziEntropy_lt_top, ciSup_const,
    coldingMinicozziEntropy_volume_eq_top hk]
  exact lt_irrefl _

end MeasureTheory.Measure

/-- The Hausdorff measures `μHE[k]⌞P_i` of a family of affine subspaces, each of dimension `k` or
empty, have uniformly bounded area ratios in dimension `k`. -/
theorem AffineSubspace.hasBoundedAreaRatios_euclideanHausdorffMeasure_restrict {ι : Sort*}
    {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Q]
    [NormedAddTorsor V Q] [MeasurableSpace Q] [BorelSpace Q] {k : ℕ} {P : ι → AffineSubspace ℝ Q}
    [∀ i, FiniteDimensional ℝ (P i).direction]
    (hP : ∀ i, Nonempty (P i) → finrank ℝ (P i).direction = k) :
    Measure.HasBoundedAreaRatios (fun i ↦ (μHE[k] : Measure Q).restrict (P i)) k := by
  refine Measure.hasBoundedAreaRatios_iff_iSup_coldingMinicozziEntropy_lt_top.2
    ((iSup_le fun i ↦ ?_).trans_lt ENNReal.one_lt_top)
  rcases isEmpty_or_nonempty (P i) with h | h
  · simp [Set.eq_empty_of_isEmpty (P i : Set Q)]
  · simpa only [hP i h] using (P i).coldingMinicozziEntropy_euclideanHausdorffMeasure_restrict.le
