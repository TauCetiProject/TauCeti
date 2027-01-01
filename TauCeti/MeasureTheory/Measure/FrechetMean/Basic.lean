/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Fréchet radii and barycenters

The `p`-Fréchet radius of a point `x` with respect to a measure `μ` is the `Lᵖ(μ)` seminorm
of its distance from a random point:

`R_p(x) = ‖d(x, ·)‖_{Lᵖ(μ)}`.

This file defines the radius and its power functional at the measurable pseudometric level. A
Fréchet barycenter is required to have finite radius and to minimize it globally; the finiteness
clause prevents an identically infinite functional from making every point a barycenter. For a
finite positive exponent, minimizing the radius is equivalent to minimizing its `p`-th power.
For a finite weighted family of points, given as a finite weighted sum of Dirac masses, the power
functional is the weighted sum of the powers of the distances to those points. A pointwise
inequality between powers of distances integrates to the same inequality between power functionals
(`TauCeti.mul_frechetPower_add_le_of_forall`).

The radius is lower semicontinuous in the center for every exponent and every measure
(`TauCeti.lowerSemicontinuous_frechetRadius`). On a proper metric space, for a nonzero exponent and
a nonzero measure, every sublevel below a finite value is therefore compact
(`TauCeti.isCompact_setOfPred_frechetRadius_le`), and so is the set of Fréchet barycenters. On a
proper metric space every measure and exponent has a barycenter as soon as the radius is finite
somewhere (`TauCeti.exists_isFrechetBarycenter`).

For a finite measure and every exponent, a radius that is finite at one point is finite everywhere.
For a probability law and `1 ≤ p`, the real value of the radius is `1`-Lipschitz.

For a finite measure, the real value of the power functional is continuous, and a power functional
that is finite at one point is finite everywhere, for every exponent. This is what minimization
arguments on spaces that are not proper use in place of compactness.

At exponent `∞`, `TauCeti.chebyshevRadius` exposes the same functional as an essential supremum
and `TauCeti.IsChebyshevCenter` gives its finite minimizers.

## References

* M. Agueh and G. Carlier, *Barycenters in the Wasserstein space*, SIAM J. Math. Anal. 43
  (2011), 904--924.
* T. Le Gouic and J.-M. Loubes, *Existence and consistency of Wasserstein barycenters*,
  Probab. Theory Relat. Fields 168 (2017), 901--917.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

universe u

variable {X : Type u} [PseudoEMetricSpace X] [MeasurableSpace X]

/-- The `p`-Fréchet radius of `x` with respect to `μ`: the `Lᵖ(μ)` seminorm of
`y ↦ edist x y`. It is extended-valued, so it is defined without a moment assumption. -/
def frechetRadius (p : ℝ≥0∞) (μ : Measure X) (x : X) : ℝ≥0∞ :=
  eLpNorm (fun y ↦ edist x y) p μ

/-- The Fréchet radius is the `Lᵖ(μ)` seminorm of the distance from the center. -/
theorem frechetRadius_def (p : ℝ≥0∞) (μ : Measure X) (x : X) :
    frechetRadius p μ x = eLpNorm (fun y ↦ edist x y) p μ :=
  by rw [frechetRadius]

/-- The power functional associated to the `p`-Fréchet radius. For finite positive `p`, it is
the `p`-th power of `TauCeti.frechetRadius`; see `TauCeti.frechetRadius_rpow_eq_frechetPower`. -/
def frechetPower (p : ℝ≥0∞) (μ : Measure X) (x : X) : ℝ≥0∞ :=
  ∫⁻ y, edist x y ^ p.toReal ∂μ

/-- The Fréchet power functional is the integral of the `p.toReal`-th power of the distance. -/
theorem frechetPower_def (p : ℝ≥0∞) (μ : Measure X) (x : X) :
    frechetPower p μ x = ∫⁻ y, edist x y ^ p.toReal ∂μ :=
  by rw [frechetPower]

/-- For a finite positive exponent, the `p`-th power of the Fréchet radius is the Fréchet
power functional. -/
theorem frechetRadius_rpow_eq_frechetPower {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp_top : p ≠ ⊤)
    {x : X} {μ : Measure X} (hx : AEMeasurable (fun y ↦ edist x y) μ) :
    frechetRadius p μ x ^ p.toReal = frechetPower p μ x := by
  rw [frechetRadius_def, frechetPower_def]
  exact eLpNorm_rpow_eq_lintegral hp₀ hp_top hx

/-- The Fréchet power functional of a finite weighted family of points is the weighted sum of the
powers of the distances to those points. -/
theorem frechetPower_sum_smul_dirac [OpensMeasurableSpace X] {ι R : Type*} [SMul R ℝ≥0∞]
    [IsScalarTower R ℝ≥0∞ ℝ≥0∞] (s : Finset ι) (w : ι → R) (y : ι → X) (p : ℝ≥0∞) (x : X) :
    frechetPower p (∑ i ∈ s, w i • Measure.dirac (y i)) x =
      ∑ i ∈ s, w i • edist x (y i) ^ p.toReal := by
  have hm : Measurable fun z ↦ edist x z ^ p.toReal :=
    (continuous_const.edist continuous_id).measurable.pow_const _
  simp only [frechetPower_def, lintegral_finsetSum_measure, lintegral_smul_measure,
    lintegral_dirac' _ hm]

/-- Scaling the measure scales the Fréchet power functional. -/
@[simp]
theorem frechetPower_smul_measure {R : Type*} [SMul R ℝ≥0∞] [IsScalarTower R ℝ≥0∞ ℝ≥0∞]
    (p : ℝ≥0∞) (c : R) (μ : Measure X) (x : X) :
    frechetPower p (c • μ) x = c • frechetPower p μ x := by
  simp only [frechetPower_def, lintegral_smul_measure]

/-- The Fréchet power functional of an image measure is an integral over the source. -/
theorem frechetPower_map [OpensMeasurableSpace X] {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {φ : Ω → X} (hφ : AEMeasurable φ ν) (p : ℝ≥0∞) (x : X) :
    frechetPower p (ν.map φ) x = ∫⁻ ω, edist x (φ ω) ^ p.toReal ∂ν := by
  have hm : Measurable fun y ↦ edist x y ^ p.toReal :=
    (continuous_const.edist continuous_id).measurable.pow_const _
  rw [frechetPower_def, lintegral_map' hm.aemeasurable hφ]

/-- The Fréchet power functional of the zero measure vanishes. -/
@[simp]
theorem frechetPower_zero_measure (p : ℝ≥0∞) (x : X) :
    frechetPower p (0 : Measure X) x = 0 := by
  simp [frechetPower_def]

/-- A pointwise inequality between powers of distances, integrated against `μ`: it becomes the same
inequality between Fréchet power functionals, the constant term picking up the total mass. -/
theorem mul_frechetPower_add_le_of_forall [OpensMeasurableSpace X] {p : ℝ≥0∞} {μ : Measure X}
    {a c α β : ℝ≥0∞} {m x y : X}
    (h : ∀ w, a * edist m w ^ p.toReal + c ≤ α * edist x w ^ p.toReal + β * edist y w ^ p.toReal) :
    a * frechetPower p μ m + c * μ univ ≤ α * frechetPower p μ x + β * frechetPower p μ y := by
  have hmeas (z : X) : Measurable fun w ↦ edist z w ^ p.toReal :=
    (continuous_const.edist continuous_id).measurable.pow_const _
  simp only [frechetPower_def]
  calc a * ∫⁻ w, edist m w ^ p.toReal ∂μ + c * μ univ
      = ∫⁻ w, a * edist m w ^ p.toReal + c ∂μ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const,
          lintegral_const_mul _ (hmeas m)]
    _ ≤ ∫⁻ w, α * edist x w ^ p.toReal + β * edist y w ^ p.toReal ∂μ := lintegral_mono h
    _ = α * ∫⁻ w, edist x w ^ p.toReal ∂μ + β * ∫⁻ w, edist y w ^ p.toReal ∂μ := by
        rw [lintegral_add_left ((hmeas x).const_mul _), lintegral_const_mul _ (hmeas x),
          lintegral_const_mul _ (hmeas y)]

/-- For a finite positive exponent, the Fréchet power functional is infinite exactly where the
Fréchet radius is. -/
theorem frechetPower_eq_top_iff {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp_top : p ≠ ⊤) {x : X}
    {μ : Measure X} (hx : AEMeasurable (fun y ↦ edist x y) μ) :
    frechetPower p μ x = ⊤ ↔ frechetRadius p μ x = ⊤ := by
  rw [← frechetRadius_rpow_eq_frechetPower hp₀ hp_top hx,
    ENNReal.rpow_eq_top_iff_of_pos (ENNReal.toReal_pos hp₀ hp_top)]

/-- A raw minimizer of the extended-valued Fréchet radius. If the radius is identically infinite,
every point satisfies this predicate; use `TauCeti.IsFrechetBarycenter` when finiteness matters. -/
def IsFrechetMinimizer (p : ℝ≥0∞) (μ : Measure X) (x : X) : Prop :=
  ∀ y, frechetRadius p μ x ≤ frechetRadius p μ y

/-- The defining characterization of a raw minimizer of the Fréchet radius. -/
theorem isFrechetMinimizer_iff {p : ℝ≥0∞} {μ : Measure X} {x : X} :
    IsFrechetMinimizer p μ x ↔ ∀ y, frechetRadius p μ x ≤ frechetRadius p μ y :=
  Iff.rfl

/-- A Fréchet barycenter is a finite raw minimizer of the Fréchet radius. The finiteness clause
prevents an identically infinite radius from making every point a barycenter. -/
def IsFrechetBarycenter (p : ℝ≥0∞) (μ : Measure X) (x : X) : Prop :=
  frechetRadius p μ x ≠ ⊤ ∧ IsFrechetMinimizer p μ x

/-- The defining characterization of a Fréchet barycenter. -/
theorem isFrechetBarycenter_iff {p : ℝ≥0∞} {μ : Measure X} {x : X} :
    IsFrechetBarycenter p μ x ↔
      frechetRadius p μ x ≠ ⊤ ∧ IsFrechetMinimizer p μ x :=
  Iff.rfl

/-- The set of finite Fréchet barycenters of a measure. -/
def frechetBarycenters (p : ℝ≥0∞) (μ : Measure X) : Set X :=
  {x | IsFrechetBarycenter p μ x}

/-- Membership in the set of Fréchet barycenters. -/
@[simp]
theorem mem_frechetBarycenters {p : ℝ≥0∞} {μ : Measure X} {x : X} :
    x ∈ frechetBarycenters p μ ↔ IsFrechetBarycenter p μ x :=
  Iff.rfl

/-- At a finite positive exponent, a finite-radius point is a Fréchet barycenter exactly when it
minimizes the power functional. -/
theorem isFrechetBarycenter_iff_forall_frechetPower_le {p : ℝ≥0∞} (hp₀ : p ≠ 0)
    (hp_top : p ≠ ⊤) {μ : Measure X} {x : X}
    (hm : ∀ z, AEMeasurable (fun y ↦ edist z y) μ) :
    IsFrechetBarycenter p μ x ↔
      frechetRadius p μ x ≠ ⊤ ∧ ∀ z, frechetPower p μ x ≤ frechetPower p μ z := by
  rw [isFrechetBarycenter_iff]
  rw [isFrechetMinimizer_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun z ↦ ?_
  rw [← ENNReal.rpow_le_rpow_iff (ENNReal.toReal_pos hp₀ hp_top),
    frechetRadius_rpow_eq_frechetPower hp₀ hp_top (hm x),
    frechetRadius_rpow_eq_frechetPower hp₀ hp_top (hm z)]

/-- At a finite positive exponent, a Fréchet barycenter is a point where the power functional is
finite and minimal. -/
theorem isFrechetBarycenter_iff_frechetPower_ne_top_and_forall_le [OpensMeasurableSpace X]
    {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp_top : p ≠ ⊤) {μ : Measure X} {x : X} :
    IsFrechetBarycenter p μ x ↔
      frechetPower p μ x ≠ ⊤ ∧ ∀ z, frechetPower p μ x ≤ frechetPower p μ z := by
  have hm (z : X) : AEMeasurable (fun y ↦ edist z y) μ :=
    (continuous_const.edist continuous_id).measurable.aemeasurable
  simp only [isFrechetBarycenter_iff_forall_frechetPower_le hp₀ hp_top hm,
    ne_eq, frechetPower_eq_top_iff hp₀ hp_top (hm x)]

/-! ### The essential-supremum endpoint -/

/-- The Chebyshev radius of `x` relative to `μ`, before minimizing in `x`: the extended-valued
essential supremum of the distance from `x`. Finiteness is imposed only in
`TauCeti.IsChebyshevCenter`. -/
def chebyshevRadius (μ : Measure X) (x : X) : ℝ≥0∞ :=
  eLpNormEssSup (fun y ↦ edist x y) μ

/-- The Chebyshev radius is the essential supremum of the distance from the center. -/
theorem chebyshevRadius_def (μ : Measure X) (x : X) :
    chebyshevRadius μ x = eLpNormEssSup (fun y ↦ edist x y) μ :=
  by rw [chebyshevRadius]

/-- At exponent `∞`, the Fréchet radius is the essential-supremum Chebyshev radius. -/
theorem frechetRadius_top {x : X} {μ : Measure X}
    (hx : AEStronglyMeasurable (fun y ↦ edist x y) μ) :
    frechetRadius ⊤ μ x = chebyshevRadius μ x := by
  rw [frechetRadius_def, chebyshevRadius_def, eLpNorm_exponent_top hx]

/-- A finite Chebyshev center minimizes the essential-supremum radius. -/
def IsChebyshevCenter (μ : Measure X) (x : X) : Prop :=
  chebyshevRadius μ x ≠ ⊤ ∧ ∀ y, chebyshevRadius μ x ≤ chebyshevRadius μ y

/-- The defining characterization of a finite Chebyshev center. -/
theorem isChebyshevCenter_iff {μ : Measure X} {x : X} :
    IsChebyshevCenter μ x ↔
      chebyshevRadius μ x ≠ ⊤ ∧ ∀ y, chebyshevRadius μ x ≤ chebyshevRadius μ y :=
  Iff.rfl

/-- The Fréchet and Chebyshev center predicates agree at exponent `∞`. -/
theorem isFrechetBarycenter_top_iff_isChebyshevCenter {μ : Measure X} {x : X}
    (hm : ∀ z, AEStronglyMeasurable (fun y ↦ edist z y) μ) :
    IsFrechetBarycenter ⊤ μ x ↔ IsChebyshevCenter μ x := by
  simp only [isFrechetBarycenter_iff, isFrechetMinimizer_iff, isChebyshevCenter_iff,
    frechetRadius_top (hm _)]

/-! ### Metric estimates and existence on proper spaces -/

/-- The Fréchet radius is lower semicontinuous in the center, for every exponent and every
measure. -/
theorem lowerSemicontinuous_frechetRadius (p : ℝ≥0∞) (μ : Measure X) :
    LowerSemicontinuous (frechetRadius p μ) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c ↦ ?_
  rcases eq_or_ne c ⊤ with rfl | hc
  · simp
  refine IsSeqClosed.isClosed fun u x hu hx ↦ ?_
  simp only [mem_preimage, mem_Iic, frechetRadius_def] at hu ⊢
  -- A radius below `c < ∞` makes the distance to `u n` measurable.
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun y ↦ edist (u n) y) μ := by
    by_contra h
    exact hc (top_le_iff.1 (by simpa [eLpNorm_of_not_aestronglyMeasurable h] using hu n))
  exact eLpNorm_ennreal_le_of_ae_tendsto (u := Filter.atTop) (fun n ↦ (hmeas n).aemeasurable)
    (.of_forall fun y ↦ hx.edist tendsto_const_nhds) (.of_forall hu)

/-- For a nonzero exponent and a nonzero measure, the distance between two centers, times the
`1 / p`-th power of the total mass, is bounded by the sum of their Fréchet radii, up to the constant
of the triangle inequality in `Lᵖ`. -/
theorem edist_mul_measure_univ_rpow_le {p : ℝ≥0∞} (hp₀ : p ≠ 0) (μ : Measure X) [NeZero μ]
    (x₀ x₁ : X) :
    edist x₀ x₁ * μ univ ^ (1 / p.toReal) ≤
      ENNReal.LpAddConst p * (frechetRadius p μ x₀ + frechetRadius p μ x₁) := by
  rw [← eNorm_eq_self (edist x₀ x₁), ← eLpNorm_const _ hp₀ (NeZero.ne μ), frechetRadius_def,
    frechetRadius_def]
  calc eLpNorm (fun _ : X ↦ edist x₀ x₁) p μ
      ≤ eLpNorm ((fun y ↦ edist x₀ y) + fun y ↦ edist x₁ y) p μ :=
        eLpNorm_mono_eNorm aestronglyMeasurable_const fun y ↦ by
          simpa [edist_comm y x₁] using edist_triangle x₀ y x₁
    _ ≤ ENNReal.LpAddConst p *
          (eLpNorm (fun y ↦ edist x₀ y) p μ + eLpNorm (fun y ↦ edist x₁ y) p μ) :=
        eLpNorm_add_le' p

section Estimates

variable {p : ℝ≥0∞} (hp : 1 ≤ p) (μ : Measure X) [IsProbabilityMeasure μ]

include hp

/-- Moving the center changes the Fréchet radius by at most the distance moved, in one
direction. -/
theorem frechetRadius_le_add [OpensMeasurableSpace X] (x₀ x₁ : X) :
    frechetRadius p μ x₁ ≤ edist x₁ x₀ + frechetRadius p μ x₀ := by
  have hmeas : AEStronglyMeasurable (fun y ↦ edist x₁ y) μ :=
    (continuous_const.edist continuous_id).measurable.aestronglyMeasurable
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hconst : eLpNorm (fun _ : X ↦ edist x₁ x₀) p μ = edist x₁ x₀ := by
    rw [eLpNorm_const _ hp₀ (IsProbabilityMeasure.ne_zero μ)]
    simp
  rw [frechetRadius_def, frechetRadius_def, ← hconst]
  calc
    eLpNorm (fun y ↦ edist x₁ y) p μ ≤
        eLpNorm ((fun _ : X ↦ edist x₁ x₀) + fun y ↦ edist x₀ y) p μ :=
      eLpNorm_mono_eNorm hmeas fun y ↦ by simpa using edist_triangle x₁ x₀ y
    _ ≤ eLpNorm (fun _ : X ↦ edist x₁ x₀) p μ +
        eLpNorm (fun y ↦ edist x₀ y) p μ :=
      eLpNorm_add_le hp

/-- The distance between two centers is bounded by the sum of their Fréchet radii. -/
theorem edist_le_frechetRadius_add (x₀ x₁ : X) :
    edist x₀ x₁ ≤ frechetRadius p μ x₀ + frechetRadius p μ x₁ := by
  simpa [ENNReal.LpAddConst_of_one_le hp] using
    edist_mul_measure_univ_rpow_le (zero_lt_one.trans_le hp).ne' μ x₀ x₁

variable {μ} in
/-- A Fréchet barycenter lies within twice the Fréchet radius of any center. -/
theorem IsFrechetBarycenter.edist_le_two_mul_frechetRadius {y : X}
    (hy : IsFrechetBarycenter p μ y) (z : X) : edist z y ≤ 2 * frechetRadius p μ z :=
  calc edist z y ≤ frechetRadius p μ z + frechetRadius p μ y := edist_le_frechetRadius_add hp μ z y
    _ ≤ frechetRadius p μ z + frechetRadius p μ z := by
      gcongr; exact isFrechetMinimizer_iff.1 (isFrechetBarycenter_iff.1 hy).2 z
    _ = 2 * frechetRadius p μ z := (two_mul _).symm

end Estimates

section Proper

variable {Y : Type u} [PseudoMetricSpace Y] [MeasurableSpace Y]

/-- On a proper metric space, for a nonzero exponent and a nonzero measure, every sublevel of the
Fréchet radius below a finite value is compact. -/
theorem isCompact_setOfPred_frechetRadius_le [ProperSpace Y] {p : ℝ≥0∞} (hp₀ : p ≠ 0)
    (μ : Measure Y) [NeZero μ] {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    IsCompact {x | frechetRadius p μ x ≤ c} := by
  refine Metric.isCompact_of_isClosed_isBounded
    ((lowerSemicontinuous_frechetRadius p μ).isClosed_preimage c) ?_
  rcases {x | frechetRadius p μ x ≤ c}.eq_empty_or_nonempty with h | ⟨b, hb⟩
  · exact h ▸ Bornology.isBounded_empty
  have hm : μ univ ^ (1 / p.toReal) ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, NeZero.ne μ]
  have hfin : ENNReal.LpAddConst p * (c + c) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.LpAddConst_lt_top p).ne (ENNReal.add_ne_top.2 ⟨hc, hc⟩)
  refine Metric.isBounded_iff_subset_closedBall b |>.2
    ⟨(ENNReal.LpAddConst p * (c + c) / μ univ ^ (1 / p.toReal)).toReal, fun x hx ↦ ?_⟩
  have hle : edist x b * μ univ ^ (1 / p.toReal) ≤ ENNReal.LpAddConst p * (c + c) :=
    (edist_mul_measure_univ_rpow_le hp₀ μ x b).trans (by gcongr; exacts [hx, hb])
  have hdist := (ENNReal.le_div_iff_mul_le (.inl hm) (.inr hfin)).2 hle
  rw [Metric.mem_closedBall, dist_edist]
  exact ENNReal.toReal_mono (ENNReal.div_ne_top hfin hm) hdist

/-- On a proper metric space, a measure whose `p`-Fréchet radius is finite somewhere has a Fréchet
barycenter, for every exponent `p`. -/
theorem exists_isFrechetBarycenter [ProperSpace Y] {p : ℝ≥0∞} (μ : Measure Y) {x₀ : Y}
    (h₀ : frechetRadius p μ x₀ ≠ ⊤) : ∃ x, IsFrechetBarycenter p μ x := by
  by_cases hdeg : p = 0 ∨ μ = 0
  · -- The radius takes no finite value other than `0`.
    have hzero : frechetRadius p μ x₀ = 0 := by
      rcases hdeg with rfl | rfl
      · rw [frechetRadius_def] at h₀ ⊢
        by_cases hm : AEStronglyMeasurable (fun y ↦ edist x₀ y) μ
        · exact eLpNorm_exponent_zero hm
        · exact absurd (eLpNorm_of_not_aestronglyMeasurable hm) h₀
      · simp [frechetRadius_def]
    exact ⟨x₀, h₀, fun y ↦ hzero ▸ zero_le⟩
  obtain ⟨hp₀, hμ⟩ := not_or.1 hdeg
  have : NeZero μ := ⟨hμ⟩
  obtain ⟨x, hx, hmin⟩ :=
    ((lowerSemicontinuous_frechetRadius p μ).lowerSemicontinuousOn _).exists_isMinOn
      (s := {x | frechetRadius p μ x ≤ frechetRadius p μ x₀}) ⟨x₀, mem_ofPred.2 le_rfl⟩
      (isCompact_setOfPred_frechetRadius_le hp₀ μ h₀)
  refine ⟨x, ne_top_of_le_ne_top h₀ hx, fun y ↦ ?_⟩
  by_cases hy : frechetRadius p μ y ≤ frechetRadius p μ x₀
  · exact hmin hy
  · exact hx.trans (le_of_not_ge hy)

/-- On a proper metric space, for a nonzero exponent, the set of `p`-Fréchet barycenters of a
nonzero measure is compact. It is empty if the Fréchet radius is infinite at every point. -/
theorem isCompact_frechetBarycenters [ProperSpace Y] {p : ℝ≥0∞} (hp₀ : p ≠ 0) (μ : Measure Y)
    [NeZero μ] : IsCompact (frechetBarycenters p μ) := by
  rcases (frechetBarycenters p μ).eq_empty_or_nonempty with h | ⟨b, hb⟩
  · exact h ▸ isCompact_empty
  rw [mem_frechetBarycenters, isFrechetBarycenter_iff, isFrechetMinimizer_iff] at hb
  have h : frechetBarycenters p μ = {x | frechetRadius p μ x ≤ frechetRadius p μ b} := by
    ext x
    rw [mem_frechetBarycenters, isFrechetBarycenter_iff, isFrechetMinimizer_iff, mem_ofPred_eq]
    exact ⟨fun hx ↦ hx.2 b,
      fun hx ↦ ⟨ne_top_of_le_ne_top hb.1 hx, fun y ↦ hx.trans (hb.2 y)⟩⟩
  exact h ▸ isCompact_setOfPred_frechetRadius_le hp₀ μ hb.1

/-- For a finite measure and every exponent, if the Fréchet radius is finite at one point, it is
finite everywhere. -/
theorem frechetRadius_ne_top_of_ne_top [OpensMeasurableSpace Y] {p : ℝ≥0∞} (μ : Measure Y)
    [IsFiniteMeasure μ] {x₀ : Y} (h₀ : frechetRadius p μ x₀ ≠ ⊤) (x : Y) :
    frechetRadius p μ x ≠ ⊤ := by
  rw [frechetRadius_def] at h₀ ⊢
  refine ne_top_of_le_ne_top ?_ ((eLpNorm_mono_eNorm
    (g := (fun _ : Y ↦ edist x x₀) + fun y ↦ edist x₀ y)
    (continuous_const.edist continuous_id).measurable.aestronglyMeasurable
    fun y ↦ by simpa using edist_triangle x x₀ y).trans (eLpNorm_add_le' p))
  exact ENNReal.mul_ne_top (ENNReal.LpAddConst_lt_top p).ne (ENNReal.add_ne_top.2
    ⟨(memLp_const_eNorm (edist_ne_top x x₀)).eLpNorm_lt_top.ne, h₀⟩)

variable [OpensMeasurableSpace Y] {p : ℝ≥0∞} (hp : 1 ≤ p)
  (μ : Measure Y) [IsProbabilityMeasure μ]

include hp

/-- The real-valued Fréchet radius is `1`-Lipschitz. If the Fréchet radius is infinite at one point,
it is infinite everywhere, and its real value is constantly `0`. -/
theorem lipschitzWith_one_toReal_frechetRadius :
    LipschitzWith 1 (fun x ↦ (frechetRadius p μ x).toReal) := by
  by_cases h : ∃ x₀, frechetRadius p μ x₀ ≠ ⊤
  swap
  · push Not at h
    simpa only [h, ENNReal.toReal_top] using LipschitzWith.const' (0 : ℝ)
  obtain ⟨x₀, h₀⟩ := h
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  have hx := frechetRadius_ne_top_of_ne_top μ h₀ x
  have hy := frechetRadius_ne_top_of_ne_top μ h₀ y
  have hxy := (ENNReal.toReal_le_toReal hx
    ((ENNReal.add_ne_top).2 ⟨edist_ne_top _ _, hy⟩)).2 (frechetRadius_le_add hp μ y x)
  have hyx := (ENNReal.toReal_le_toReal hy
    ((ENNReal.add_ne_top).2 ⟨edist_ne_top _ _, hx⟩)).2 (frechetRadius_le_add hp μ x y)
  rw [ENNReal.toReal_add (edist_ne_top _ _) hy, ← dist_edist] at hxy
  rw [ENNReal.toReal_add (edist_ne_top _ _) hx, ← dist_edist] at hyx
  rw [dist_comm y x] at hyx
  rw [Real.dist_eq]
  simp only [NNReal.coe_one, one_mul]
  exact abs_le.2 ⟨by linarith, by linarith⟩

omit hp [IsProbabilityMeasure μ] in
/-- On a proper metric space, for a nonzero exponent and a nonzero finite measure, every sublevel of
the real value of a Fréchet radius that is finite somewhere is compact. -/
theorem isCompact_frechetRadius_sublevel [ProperSpace Y] (hp₀ : p ≠ 0) [IsFiniteMeasure μ]
    [NeZero μ] {x₀ : Y} (h₀ : frechetRadius p μ x₀ ≠ ⊤) (r : ℝ) :
    IsCompact {x | (frechetRadius p μ x).toReal ≤ r} := by
  rcases lt_or_ge r 0 with hr | hr
  · have h : {x | (frechetRadius p μ x).toReal ≤ r} = ∅ :=
      eq_empty_of_forall_notMem fun x (hx : (frechetRadius p μ x).toReal ≤ r) ↦
        (hr.trans_le ENNReal.toReal_nonneg).not_ge hx
    exact h ▸ isCompact_empty
  have h : {x | (frechetRadius p μ x).toReal ≤ r} =
      {x | frechetRadius p μ x ≤ ENNReal.ofReal r} := by
    ext x
    exact (ENNReal.le_ofReal_iff_toReal_le (frechetRadius_ne_top_of_ne_top μ h₀ x) hr).symm
  exact h ▸ isCompact_setOfPred_frechetRadius_le hp₀ μ ENNReal.ofReal_ne_top

end Proper

section FiniteMeasure

variable {Y : Type u} [PseudoMetricSpace Y] [MeasurableSpace Y]
  {p : ℝ≥0∞} (μ : Measure Y) [IsFiniteMeasure μ]

/-- For a finite measure and every exponent, if the Fréchet power functional is finite at one point,
it is finite everywhere. -/
theorem frechetPower_ne_top_of_ne_top {x₀ : Y} (h₀ : frechetPower p μ x₀ ≠ ⊤) (x : Y) :
    frechetPower p μ x ≠ ⊤ := by
  rw [frechetPower_def] at h₀ ⊢
  rcases (ENNReal.toReal_nonneg (a := p)).eq_or_lt with hr | hr
  · simp [← hr, measure_ne_top]
  have hs : 0 < min 1 p.toReal⁻¹ := lt_min one_pos (inv_pos.2 hr)
  have hle := lintegral_rpow_rpow_min_le_add (μ := μ) aemeasurable_const hr
    fun z ↦ edist_triangle x x₀ z
  rw [lintegral_const] at hle
  have hfin := ne_top_of_le_ne_top (ENNReal.add_ne_top.2
    ⟨ENNReal.rpow_ne_top_of_nonneg hs.le (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hr.le (edist_ne_top x x₀)) (measure_ne_top μ univ)),
    ENNReal.rpow_ne_top_of_nonneg hs.le h₀⟩) hle
  exact mt (fun h ↦ (ENNReal.rpow_eq_top_iff_of_pos hs).2 h) hfin

/-- For a finite measure, the real value of the Fréchet power functional is continuous. If the
functional is infinite at one point, it is infinite everywhere, and its real value is constantly
`0`. -/
theorem continuous_toReal_frechetPower : Continuous fun x ↦ (frechetPower p μ x).toReal := by
  simp only [frechetPower_def]
  rcases (ENNReal.toReal_nonneg (a := p)).eq_or_lt with hr | hr
  · simpa only [← hr, ENNReal.rpow_zero] using continuous_const
  set r := p.toReal
  set s := min 1 r⁻¹
  have hs : 0 < s := lt_min one_pos (inv_pos.2 hr)
  set F : Y → ℝ≥0∞ := fun x ↦ (∫⁻ z, edist x z ^ r ∂μ) ^ s
  have hc (x y : Y) : (edist x y ^ r * μ univ) ^ s ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hs.le (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hr.le (edist_ne_top _ _)) (measure_ne_top μ univ))
  have hF : Continuous fun x ↦ (F x).toReal := by
    by_cases h : ∃ x₀, F x₀ ≠ ⊤
    swap
    · push Not at h
      simpa only [h, ENNReal.toReal_top] using continuous_const
    obtain ⟨x₀, h₀⟩ := h
    have h₀' : frechetPower p μ x₀ ≠ ⊤ := by
      rw [frechetPower_def]
      exact mt (fun h ↦ (ENNReal.rpow_eq_top_iff_of_pos hs).2 h) h₀
    have hfin (x : Y) : F x ≠ ⊤ := by
      have := frechetPower_ne_top_of_ne_top μ h₀' x
      rw [frechetPower_def] at this
      exact ENNReal.rpow_ne_top_of_nonneg hs.le this
    have hreal (x y : Y) :
        (F x).toReal ≤ (dist x y ^ r * μ.real univ) ^ s + (F y).toReal := by
      have hle := lintegral_rpow_rpow_min_le_add (μ := μ) aemeasurable_const hr
        fun z ↦ edist_triangle x y z
      rw [lintegral_const] at hle
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hc x y, hfin y⟩) hle
      rwa [ENNReal.toReal_add (hc x y) (hfin y), ← ENNReal.toReal_rpow (_ * _),
        ENNReal.toReal_mul, ← ENNReal.toReal_rpow (edist x y), ← dist_edist] at this
    refine continuous_iff_continuousAt.2 fun x ↦ tendsto_iff_dist_tendsto_zero.2 ?_
    have h : Continuous fun y ↦ (dist y x ^ r * μ.real univ) ^ s :=
      (((continuous_id.dist continuous_const).rpow_const fun _ ↦ Or.inr hr.le).mul
        continuous_const).rpow_const fun _ ↦ Or.inr hs.le
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun y ↦ ?_)
      (by simpa [Real.zero_rpow hr.ne', Real.zero_rpow hs.ne'] using h.tendsto x)
    rw [Real.dist_eq]
    exact abs_le.2 ⟨by linarith [dist_comm x y ▸ hreal x y], by linarith [hreal y x]⟩
  convert hF.rpow_const (p := s⁻¹) fun _ ↦ Or.inr (inv_pos.2 hs).le using 2 with x
  rw [ENNReal.toReal_rpow, ← ENNReal.rpow_mul, mul_inv_cancel₀ hs.ne', ENNReal.rpow_one]

end FiniteMeasure

end TauCeti

end
