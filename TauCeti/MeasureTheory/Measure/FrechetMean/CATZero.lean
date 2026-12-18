/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.FrechetMean.Basic
public import TauCeti.Topology.MetricSpace.CATZero
public import TauCeti.Topology.MetricSpace.Length.Minimizer

/-!
# Quadratic Fréchet barycenters in CAT(0) spaces

In a CAT(0) space the squared distance from a fixed point is strongly convex along geodesic
segments (`TauCeti.IsGeodesicSegment.dist_sq_le`). Integrating this against a measure `μ` shows
that the quadratic Fréchet functional `x ↦ ∫ d(x, y)² dμ(y)` is strongly convex along geodesic
segments as well, with modulus proportional to the total mass of `μ`. Two quadratic barycenters
would therefore have a midpoint with strictly smaller Fréchet functional, unless they are at
distance zero: a nonzero measure on a CAT(0) metric space has at most one quadratic Fréchet
barycenter.

The same holds at every metric midpoint, by integrating the CN inequality. So for a finite measure
whose functional is finite at one point, the real-valued functional is lower semicontinuous and
midpoint strongly convex, and the general minimizer theorem
`TauCeti.exists_isMinOn_of_midpoint` produces a quadratic barycenter in every complete CAT(0)
space, with no local compactness: the space need not be proper, unlike in
`TauCeti.exists_isFrechetBarycenter`. Every quadratic barycenter `b` satisfies the variance
inequality `F(b) + μ(X) d(z, b)² ≤ F(z)`.

Uniqueness needs nonpositive curvature. In a general geodesic space, even a proper one, a
probability measure can have several quadratic barycenters: the uniform law on two antipodal
points of a circle has two.

## Main results

* `TauCeti.IsGeodesicSegment.frechetPower_two_add_le` — strong convexity of the quadratic Fréchet
  functional along a geodesic segment of a CAT(0) space.
* `TauCeti.frechetPower_two_add_le_of_dist_eq_half` — midpoint strong convexity of the quadratic
  Fréchet functional, at every metric midpoint.
* `TauCeti.IsFrechetBarycenter.frechetPower_two_add_mul_edist_sq_le` — the variance inequality at
  a quadratic barycenter of a finite measure.
* `TauCeti.exists_isFrechetBarycenter_two` — a finite measure with finite second moment on a
  complete CAT(0) space has a quadratic Fréchet barycenter.
* `TauCeti.IsFrechetBarycenter.dist_eq_zero` — two quadratic Fréchet barycenters of a nonzero
  measure on a CAT(0) space are at distance zero.
* `TauCeti.subsingleton_frechetBarycenters_two` — on a CAT(0) metric space, a nonzero measure has
  at most one quadratic Fréchet barycenter.

## References

* K.-T. Sturm, *Probability measures on metric spaces of nonpositive curvature*, in *Heat
  Kernels and Analysis on Manifolds, Graphs, and Metric Spaces*, Contemp. Math. 338 (2003),
  357--390, Section 4 (Prop 4.3 and Prop 4.4) and Prop 1.7.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] [IsCATZeroSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

/-- **Strong convexity of the quadratic Fréchet functional in a CAT(0) space.** Along a geodesic
segment `γ` from `x` to `y`, the functional `F(z) = ∫ d(z, w)² dμ(w)` satisfies
`F(γ t) + t (1 - t) d(x, y)² μ(X) ≤ (1 - t) F(x) + t F(y)` for every `t ∈ [0, 1]`. -/
theorem IsGeodesicSegment.frechetPower_two_add_le {γ : ℝ → X} {x y : X}
    (hγ : IsGeodesicSegment γ x y) (μ : Measure X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    frechetPower 2 μ (γ t) + ENNReal.ofReal (t * (1 - t)) * edist x y ^ 2 * μ univ ≤
      ENNReal.ofReal (1 - t) * frechetPower 2 μ x + ENNReal.ofReal t * frechetPower 2 μ y := by
  have hmeas (z : X) : Measurable fun w => edist z w ^ 2 :=
    (continuous_const.edist continuous_id).measurable.pow_const 2
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  -- The pointwise inequality `TauCeti.IsGeodesicSegment.dist_sq_le`, moved to `ℝ≥0∞`.
  have hpt (w : X) : edist (γ t) w ^ 2 + ENNReal.ofReal (t * (1 - t)) * edist x y ^ 2 ≤
      ENNReal.ofReal (1 - t) * edist x w ^ 2 + ENNReal.ofReal t * edist y w ^ 2 := by
    simp only [edist_dist, ← ENNReal.ofReal_pow dist_nonneg,
      ← ENNReal.ofReal_mul (mul_nonneg ht.1 h1t), ← ENNReal.ofReal_mul h1t,
      ← ENNReal.ofReal_mul ht.1]
    rw [← ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg (mul_nonneg ht.1 h1t) (sq_nonneg _)),
      ← ENNReal.ofReal_add (mul_nonneg h1t (sq_nonneg _)) (mul_nonneg ht.1 (sq_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hγ.dist_sq_le w ht
    rw [dist_comm w, dist_comm w, dist_comm w] at this
    linarith
  simp only [frechetPower_def, ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  calc ∫⁻ w, edist (γ t) w ^ 2 ∂μ + ENNReal.ofReal (t * (1 - t)) * edist x y ^ 2 * μ univ
      = ∫⁻ w, edist (γ t) w ^ 2 + ENNReal.ofReal (t * (1 - t)) * edist x y ^ 2 ∂μ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const]
    _ ≤ ∫⁻ w, ENNReal.ofReal (1 - t) * edist x w ^ 2 + ENNReal.ofReal t * edist y w ^ 2 ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (1 - t) * ∫⁻ w, edist x w ^ 2 ∂μ +
          ENNReal.ofReal t * ∫⁻ w, edist y w ^ 2 ∂μ := by
        rw [lintegral_add_left ((hmeas x).const_mul _), lintegral_const_mul _ (hmeas x),
          lintegral_const_mul _ (hmeas y)]

/-- **Midpoint strong convexity of the quadratic Fréchet functional in a CAT(0) space.** At every
metric midpoint `m` of `x` and `y`, the functional `F(z) = ∫ d(z, w)² dμ(w)` satisfies
`4 F(m) + d(x, y)² μ(X) ≤ 2 F(x) + 2 F(y)`. This is the CN inequality, integrated against `μ`. -/
theorem frechetPower_two_add_le_of_dist_eq_half {x y m : X} (hx : dist x m = dist x y / 2)
    (hy : dist m y = dist x y / 2) (μ : Measure X) :
    4 * frechetPower 2 μ m + edist x y ^ 2 * μ univ ≤
      2 * frechetPower 2 μ x + 2 * frechetPower 2 μ y := by
  have hmeas (z : X) : Measurable fun w => edist z w ^ 2 :=
    (continuous_const.edist continuous_id).measurable.pow_const 2
  -- The CN inequality `IsCATZeroSpace.dist_sq_le_of_dist_eq_half`, moved to `ℝ≥0∞`.
  have hpt (w : X) :
      4 * edist m w ^ 2 + edist x y ^ 2 ≤ 2 * edist x w ^ 2 + 2 * edist y w ^ 2 := by
    simp only [edist_dist, ← ENNReal.ofReal_pow dist_nonneg]
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := IsCATZeroSpace.dist_sq_le_of_dist_eq_half hx hy w
    rw [dist_comm w, dist_comm w, dist_comm w] at this
    linarith
  simp only [frechetPower_def, ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  calc 4 * ∫⁻ w, edist m w ^ 2 ∂μ + edist x y ^ 2 * μ univ
      = ∫⁻ w, 4 * edist m w ^ 2 + edist x y ^ 2 ∂μ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const,
          lintegral_const_mul _ (hmeas m)]
    _ ≤ ∫⁻ w, 2 * edist x w ^ 2 + 2 * edist y w ^ 2 ∂μ := lintegral_mono hpt
    _ = 2 * ∫⁻ w, edist x w ^ 2 ∂μ + 2 * ∫⁻ w, edist y w ^ 2 ∂μ := by
        rw [lintegral_add_left ((hmeas x).const_mul _), lintegral_const_mul _ (hmeas x),
          lintegral_const_mul _ (hmeas y)]

/-- For a finite measure whose quadratic Fréchet functional `F` is finite everywhere, the real
function `F.toReal` is midpoint `μ(X)`-strongly convex, in the form used by
`TauCeti.exists_isMinOn_of_midpoint`. -/
private theorem toReal_frechetPower_two_le_of_dist_eq_half {μ : Measure X} [IsFiniteMeasure μ]
    (hfin : ∀ z, frechetPower 2 μ z ≠ ⊤) {q q' m : X} (h₁ : dist q m = dist q q' / 2)
    (h₂ : dist m q' = dist q q' / 2) :
    (frechetPower 2 μ m).toReal ≤ (frechetPower 2 μ q).toReal / 2 +
      (frechetPower 2 μ q').toReal / 2 - (μ univ).toReal / 4 * dist q q' ^ 2 := by
  have h := ENNReal.toReal_mono (by finiteness [hfin q, hfin q'])
    (frechetPower_two_add_le_of_dist_eq_half h₁ h₂ μ)
  rw [ENNReal.toReal_add (by finiteness [hfin m]) (by finiteness),
    ENNReal.toReal_add (by finiteness [hfin q]) (by finiteness [hfin q'])] at h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat, edist_dist,
    ENNReal.toReal_ofReal dist_nonneg] at h
  linarith

/-- **The variance inequality for quadratic barycenters in a CAT(0) space.** If `b` is a quadratic
Fréchet barycenter of a finite measure `μ`, then `F(b) + μ(X) d(z, b)² ≤ F(z)` for every `z`, where
`F(z) = ∫ d(z, w)² dμ(w)`. No completeness is assumed. -/
theorem IsFrechetBarycenter.frechetPower_two_add_mul_edist_sq_le {μ : Measure X}
    [IsFiniteMeasure μ] {b : X} (hb : IsFrechetBarycenter 2 μ b) (z : X) :
    frechetPower 2 μ b + μ univ * edist z b ^ 2 ≤ frechetPower 2 μ z := by
  have hm (z : X) : AEMeasurable (fun w => edist z w) μ :=
    (continuous_const.edist continuous_id).measurable.aemeasurable
  rw [isFrechetBarycenter_iff_forall_frechetPower_le two_ne_zero ENNReal.ofNat_ne_top hm] at hb
  have hfin := frechetPower_ne_top_of_ne_top one_le_two ENNReal.ofNat_ne_top μ
    (mt (frechetPower_eq_top_iff two_ne_zero ENNReal.ofNat_ne_top (hm b)).1 hb.1)
  have hmin : IsMinOn (fun x ↦ (frechetPower 2 μ x).toReal) univ b :=
    isMinOn_univ_iff.2 fun x ↦ ENNReal.toReal_mono (hfin x) (hb.2 x)
  have h := hmin.add_mul_dist_sq_le (c := (μ univ).toReal) isGeodesicallyConvexSet_univ
    (fun _ _ _ _ _ _ h₁ h₂ ↦ toReal_frechetPower_two_le_of_dist_eq_half hfin h₁ h₂) (mem_univ b)
    (mem_univ z)
  rw [← ENNReal.toReal_le_toReal (by finiteness [hfin b]) (hfin z),
    ENNReal.toReal_add (hfin b) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_pow,
    edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  exact h

/-- **Existence of quadratic barycenters in complete CAT(0) spaces.** On a complete CAT(0)
pseudometric space whose open sets are measurable, a finite measure `μ` with finite second moment
`∫ d(x₀, w)² dμ(w)` about one point `x₀` has a quadratic Fréchet barycenter. The space need not be
proper or separable. -/
theorem exists_isFrechetBarycenter_two [CompleteSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {x₀ : X} (h₀ : frechetPower 2 μ x₀ ≠ ⊤) : ∃ b, IsFrechetBarycenter 2 μ b := by
  have hm (z : X) : AEMeasurable (fun w => edist z w) μ :=
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have hfin := frechetPower_ne_top_of_ne_top one_le_two ENNReal.ofNat_ne_top μ h₀
  rcases eq_zero_or_neZero μ with rfl | hμ
  · refine ⟨x₀, (isFrechetBarycenter_iff_forall_frechetPower_le two_ne_zero
      ENNReal.ofNat_ne_top hm).2 ⟨mt (frechetPower_eq_top_iff two_ne_zero ENNReal.ofNat_ne_top
        (hm x₀)).2 h₀, fun z ↦ by simp [frechetPower_def]⟩⟩
  have hc : 0 < (μ univ).toReal :=
    ENNReal.toReal_pos (NeZero.ne (μ univ)) (measure_ne_top μ univ)
  obtain ⟨b, -, hb⟩ := exists_isMinOn_of_midpoint isComplete_univ ⟨x₀, mem_univ _⟩
    isGeodesicallyConvexSet_univ
    ((continuous_toReal_frechetPower one_le_two ENNReal.ofNat_ne_top μ h₀).lowerSemicontinuous
      |>.lowerSemicontinuousOn univ) hc
    (fun _ _ _ _ _ _ h₁ h₂ ↦ toReal_frechetPower_two_le_of_dist_eq_half hfin h₁ h₂)
  refine ⟨b, (isFrechetBarycenter_iff_forall_frechetPower_le two_ne_zero ENNReal.ofNat_ne_top
    hm).2 ⟨mt (frechetPower_eq_top_iff two_ne_zero ENNReal.ofNat_ne_top (hm b)).2 (hfin b),
      fun z ↦ ?_⟩⟩
  exact (ENNReal.toReal_le_toReal (hfin b) (hfin z)).1 (isMinOn_univ_iff.1 hb z)

/-- **Two quadratic barycenters are at distance zero.** On a CAT(0) space, two quadratic
Fréchet barycenters of a nonzero measure are at distance zero. -/
theorem IsFrechetBarycenter.dist_eq_zero {μ : Measure X} [NeZero μ] {x y : X}
    (hx : IsFrechetBarycenter 2 μ x) (hy : IsFrechetBarycenter 2 μ y) : dist x y = 0 := by
  have hm (z : X) : AEMeasurable (fun w => edist z w) μ :=
    (continuous_const.edist continuous_id).measurable.aemeasurable
  rw [isFrechetBarycenter_iff_forall_frechetPower_le two_ne_zero ENNReal.ofNat_ne_top hm]
    at hx
  rw [isFrechetBarycenter_iff_forall_frechetPower_le two_ne_zero ENNReal.ofNat_ne_top hm]
    at hy
  have hxtop : frechetPower 2 μ x ≠ ⊤ := by
    rw [← frechetRadius_rpow_eq_frechetPower two_ne_zero ENNReal.ofNat_ne_top (hm x)]
    exact ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hx.1
  have hxy : frechetPower 2 μ y = frechetPower 2 μ x := le_antisymm (hy.2 x) (hx.2 y)
  -- Compare both barycenters with the midpoint of a geodesic segment joining them.
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
  have key := hγ.frechetPower_two_add_le μ (t := 2⁻¹) ⟨by norm_num, by norm_num⟩
  have hhalf : ENNReal.ofReal (1 - 2⁻¹) * frechetPower 2 μ x +
      ENNReal.ofReal 2⁻¹ * frechetPower 2 μ x = frechetPower 2 μ x + 0 := by
    rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  rw [hxy, hhalf] at key
  have hmid : frechetPower 2 μ x + ENNReal.ofReal (2⁻¹ * (1 - 2⁻¹)) * edist x y ^ 2 * μ univ ≤
      frechetPower 2 μ (γ 2⁻¹) + ENNReal.ofReal (2⁻¹ * (1 - 2⁻¹)) * edist x y ^ 2 * μ univ := by
    gcongr
    exact hx.2 _
  have hzero := ENNReal.le_of_add_le_add_left hxtop (hmid.trans key)
  norm_num [Measure.measure_univ_eq_zero, NeZero.ne μ, ENNReal.ofReal_eq_zero, edist_dist] at hzero
  exact le_antisymm hzero dist_nonneg

/-- **Uniqueness of quadratic barycenters in CAT(0) spaces.** On a CAT(0) metric space, a nonzero
measure has at most one quadratic Fréchet barycenter. -/
theorem subsingleton_frechetBarycenters_two {X : Type*} [MetricSpace X] [IsCATZeroSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [NeZero μ] :
    (frechetBarycenters 2 μ).Subsingleton := fun _ hx _ hy =>
  dist_eq_zero.1 ((mem_frechetBarycenters.1 hx).dist_eq_zero (mem_frechetBarycenters.1 hy))

end TauCeti
