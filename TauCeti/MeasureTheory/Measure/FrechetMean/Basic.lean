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

For `1 ≤ p`, on a proper metric space, a probability law whose radius is finite somewhere has a
nonempty compact set of Fréchet barycenters. The proof uses the reverse triangle inequality for
radii: the sublevel through one finite-radius point is closed and bounded, hence compact, and
contains every global minimizer.

For a finite measure and a finite exponent `1 ≤ p`, a power functional that is finite at one point
is finite everywhere, and its real value is continuous; this is what minimization arguments on
spaces that are not proper use in place of compactness.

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

section Estimates

variable {p : ℝ≥0∞} (hp : 1 ≤ p) (μ : Measure X) [IsProbabilityMeasure μ]

include hp

/-- The bound of `TauCeti.frechetRadius_le_add`, for a new center whose distance function is almost
everywhere measurable. -/
private theorem frechetRadius_le_add_of_aestronglyMeasurable (x₀ : X) {x₁ : X}
    (hmeas : AEStronglyMeasurable (fun y ↦ edist x₁ y) μ) :
    frechetRadius p μ x₁ ≤ edist x₁ x₀ + frechetRadius p μ x₀ := by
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

/-- Moving the center changes the Fréchet radius by at most the distance moved, in one
direction. -/
theorem frechetRadius_le_add [OpensMeasurableSpace X] (x₀ x₁ : X) :
    frechetRadius p μ x₁ ≤ edist x₁ x₀ + frechetRadius p μ x₀ :=
  frechetRadius_le_add_of_aestronglyMeasurable hp μ x₀
    (continuous_const.edist continuous_id).measurable.aestronglyMeasurable

/-- The distance between two centers is bounded by the sum of their Fréchet radii. -/
theorem edist_le_frechetRadius_add (x₀ x₁ : X) :
    edist x₀ x₁ ≤ frechetRadius p μ x₀ + frechetRadius p μ x₁ := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hconst : eLpNorm (fun _ : X ↦ edist x₀ x₁) p μ = edist x₀ x₁ := by
    rw [eLpNorm_const _ hp₀ (IsProbabilityMeasure.ne_zero μ)]
    simp
  have hmeas : AEStronglyMeasurable (fun _ : X ↦ edist x₀ x₁) μ :=
    aestronglyMeasurable_const
  rw [← hconst, frechetRadius_def, frechetRadius_def]
  calc
    eLpNorm (fun _ : X ↦ edist x₀ x₁) p μ ≤
        eLpNorm ((fun y ↦ edist x₀ y) + fun y ↦ edist x₁ y) p μ :=
      eLpNorm_mono_eNorm hmeas fun y ↦ by
        simpa [edist_comm y x₁] using edist_triangle x₀ y x₁
    _ ≤ eLpNorm (fun y ↦ edist x₀ y) p μ +
        eLpNorm (fun y ↦ edist x₁ y) p μ :=
      eLpNorm_add_le hp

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

variable {Y : Type u} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {p : ℝ≥0∞} (hp : 1 ≤ p)
  (μ : Measure Y) [IsProbabilityMeasure μ]

include hp

/-- If the Fréchet radius is finite at one point, it is finite everywhere. -/
theorem frechetRadius_ne_top_of_ne_top
    {x₀ : Y} (h₀ : frechetRadius p μ x₀ ≠ ⊤)
    (x : Y) : frechetRadius p μ x ≠ ⊤ :=
  ne_top_of_le_ne_top ((ENNReal.add_ne_top).2 ⟨edist_ne_top _ _, h₀⟩)
    (frechetRadius_le_add hp μ x₀ x)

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
  have hx := frechetRadius_ne_top_of_ne_top hp μ h₀ x
  have hy := frechetRadius_ne_top_of_ne_top hp μ h₀ y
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

/-- On a proper metric space, every sublevel of a Fréchet radius that is finite somewhere is
compact. -/
theorem isCompact_frechetRadius_sublevel [ProperSpace Y] {x₀ : Y}
    (h₀ : frechetRadius p μ x₀ ≠ ⊤) (r : ℝ) :
    IsCompact {x | (frechetRadius p μ x).toReal ≤ r} := by
  have hR := lipschitzWith_one_toReal_frechetRadius hp μ
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_le hR.continuous continuous_const
  · refine Metric.isBounded_iff_subset_closedBall x₀ |>.2
      ⟨r + (frechetRadius p μ x₀).toReal, fun x hx ↦ ?_⟩
    rw [mem_ofPred_eq] at hx
    rw [Metric.mem_closedBall]
    have hx_ne := frechetRadius_ne_top_of_ne_top hp μ h₀ x
    have hdist := (ENNReal.toReal_le_toReal (edist_ne_top _ _)
      ((ENNReal.add_ne_top).2 ⟨hx_ne, h₀⟩)).2 (edist_le_frechetRadius_add hp μ x x₀)
    rw [ENNReal.toReal_add hx_ne h₀, ← dist_edist] at hdist
    linarith

/-- On a proper metric space, a probability law with finite `p`-Fréchet radius somewhere has a
Fréchet barycenter. -/
theorem exists_isFrechetBarycenter [ProperSpace Y] {x₀ : Y}
    (h₀ : frechetRadius p μ x₀ ≠ ⊤) : ∃ x, IsFrechetBarycenter p μ x := by
  have hR := lipschitzWith_one_toReal_frechetRadius hp μ
  have hfinite := frechetRadius_ne_top_of_ne_top hp μ h₀
  have hx₀K : x₀ ∈ {x | (frechetRadius p μ x).toReal ≤ (frechetRadius p μ x₀).toReal} :=
    mem_ofPred.2 le_rfl
  obtain ⟨x, -, hxmin⟩ := (isCompact_frechetRadius_sublevel hp μ h₀ _).exists_isMinOn
    ⟨x₀, hx₀K⟩ hR.continuous.continuousOn
  refine ⟨x, hfinite x, fun y ↦ ?_⟩
  rw [← ENNReal.toReal_le_toReal (hfinite x) (hfinite y)]
  by_cases hy : (frechetRadius p μ y).toReal ≤ (frechetRadius p μ x₀).toReal
  · exact hxmin (mem_ofPred.2 hy)
  · exact (hxmin hx₀K).trans (not_le.1 hy).le

omit [OpensMeasurableSpace Y] in
/-- On a proper metric space, the set of `p`-Fréchet barycenters of a probability law is compact. It
is empty if the Fréchet radius is infinite at every point. -/
theorem isCompact_frechetBarycenters [ProperSpace Y] : IsCompact (frechetBarycenters p μ) := by
  rcases (frechetBarycenters p μ).eq_empty_or_nonempty with h | ⟨b, hb⟩
  · exact h ▸ isCompact_empty
  rw [mem_frechetBarycenters, isFrechetBarycenter_iff, isFrechetMinimizer_iff] at hb
  apply Metric.isCompact_of_isClosed_isBounded
  · refine IsSeqClosed.isClosed fun u x hu hx ↦ ?_
    simp only [mem_frechetBarycenters, isFrechetBarycenter_iff, isFrechetMinimizer_iff] at hu
    -- A finite radius makes the distance to `u n` measurable, hence also the distance to `x`.
    have hmeas (n : ℕ) : AEStronglyMeasurable (fun y ↦ edist (u n) y) μ := by
      by_contra h
      exact (hu n).1 (by rw [frechetRadius_def, eLpNorm_of_not_aestronglyMeasurable h])
    have hmeas' : AEStronglyMeasurable (fun y ↦ edist x y) μ :=
      aestronglyMeasurable_of_tendsto_ae Filter.atTop hmeas
        (.of_forall fun y ↦ hx.edist tendsto_const_nhds)
    have hle : frechetRadius p μ x ≤ frechetRadius p μ b := by
      have hlim : Filter.Tendsto (fun n ↦ edist x (u n) + frechetRadius p μ b) Filter.atTop
          (𝓝 (0 + frechetRadius p μ b)) :=
        ((tendsto_iff_edist_tendsto_0.1 hx).congr fun n ↦ edist_comm _ _).add_const _
      rw [zero_add] at hlim
      exact ge_of_tendsto' hlim fun n ↦
        (frechetRadius_le_add_of_aestronglyMeasurable hp μ (u n) hmeas').trans
          (by gcongr; exact (hu n).2 b)
    rw [mem_frechetBarycenters, isFrechetBarycenter_iff, isFrechetMinimizer_iff]
    exact ⟨ne_top_of_le_ne_top hb.1 hle, fun y ↦ hle.trans (hb.2 y)⟩
  · refine Metric.isBounded_iff_subset_closedBall b |>.2
      ⟨(2 * frechetRadius p μ b).toReal, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_comm, dist_edist]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hb.1)
      (IsFrechetBarycenter.edist_le_two_mul_frechetRadius hp hx b)

end Proper

section FiniteMeasure

variable {Y : Type u} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) (μ : Measure Y) [IsFiniteMeasure μ]

include hp hp_top

/-- The power functional of a nonzero finite measure is its total mass times the power of the
Fréchet radius of its normalization. -/
private theorem frechetPower_eq_mul_frechetRadius_rpow [NeZero μ] (x : Y) :
    frechetPower p μ x = μ univ * frechetRadius p ((μ univ)⁻¹ • μ) x ^ p.toReal := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rw [frechetRadius_rpow_eq_frechetPower hp₀ hp_top
      (continuous_const.edist continuous_id).measurable.aemeasurable,
    frechetPower_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (NeZero.ne (μ univ)) (measure_ne_top μ univ), one_mul]

/-- The power functional of a nonzero finite measure is finite exactly where the Fréchet radius of
its normalization is. -/
private theorem frechetPower_ne_top_iff_frechetRadius_ne_top [NeZero μ] (x : Y) :
    frechetPower p μ x ≠ ⊤ ↔ frechetRadius p ((μ univ)⁻¹ • μ) x ≠ ⊤ := by
  have hpos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  rw [frechetPower_eq_mul_frechetRadius_rpow hp hp_top μ, ne_eq, ENNReal.mul_eq_top,
    ENNReal.rpow_eq_top_iff_of_pos hpos]
  simp [NeZero.ne (μ univ), measure_ne_top μ univ]

/-- For a finite measure and a finite exponent `1 ≤ p`, if the Fréchet power functional is finite
at one point, it is finite everywhere. -/
theorem frechetPower_ne_top_of_ne_top {x₀ : Y} (h₀ : frechetPower p μ x₀ ≠ ⊤) (x : Y) :
    frechetPower p μ x ≠ ⊤ := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp
  rw [frechetPower_ne_top_iff_frechetRadius_ne_top hp hp_top μ] at h₀ ⊢
  exact frechetRadius_ne_top_of_ne_top hp _ h₀ x

omit hp hp_top [OpensMeasurableSpace Y] [IsFiniteMeasure μ] in
/-- For an exponent `r > 0`, the `s`-th power of `x ↦ ∫ edist x y ^ r ∂μ(y)`, where
`s = min 1 r⁻¹`, changes by at most a constant multiple of a positive power of the distance moved.
This is the triangle inequality for `edist x y ^ r` if `r ≤ 1` and Minkowski's inequality if
`1 ≤ r`. The distance functions need not be measurable. -/
private theorem lintegral_edist_rpow_rpow_le_add {r : ℝ} (hr : 0 < r) (x y : Y) :
    (∫⁻ z, edist x z ^ r ∂μ) ^ min 1 r⁻¹ ≤
      (edist x y ^ r * μ univ) ^ min 1 r⁻¹ + (∫⁻ z, edist y z ^ r ∂μ) ^ min 1 r⁻¹ := by
  rcases le_total r 1 with hr₁ | hr₁
  · simp only [min_eq_left ((one_le_inv₀ hr).2 hr₁), ENNReal.rpow_one]
    rw [← lintegral_const, ← lintegral_add_left measurable_const]
    exact lintegral_mono fun z ↦ (ENNReal.rpow_le_rpow (edist_triangle x y z) hr.le).trans
      (ENNReal.rpow_add_le_add_rpow _ _ hr.le hr₁)
  rw [min_eq_right (inv_le_one_of_one_le₀ hr₁), ← one_div]
  -- Replace `edist x z ^ r` by a measurable minorant `g z` with the same integral.
  obtain ⟨g, hg, hgle, hgeq⟩ := exists_measurable_le_lintegral_eq μ fun z ↦ edist x z ^ r
  have hle (z : Y) : g z ^ (1 / r) - edist x y ≤ edist y z := by
    refine tsub_le_iff_left.2 (le_trans ?_ (edist_triangle x y z))
    simpa [← ENNReal.rpow_mul, hr.ne'] using ENNReal.rpow_le_rpow (hgle z) (one_div_pos.2 hr).le
  have hg' : Measurable fun z ↦ g z ^ (1 / r) - edist x y :=
    (hg.pow_const _).sub measurable_const
  calc (∫⁻ z, edist x z ^ r ∂μ) ^ (1 / r)
      ≤ (∫⁻ z, (edist x y + (g z ^ (1 / r) - edist x y)) ^ r ∂μ) ^ (1 / r) := by
        rw [hgeq]
        gcongr with z
        calc g z = (g z ^ (1 / r)) ^ r := by simp [← ENNReal.rpow_mul, hr.ne']
          _ ≤ _ := ENNReal.rpow_le_rpow le_add_tsub hr.le
    _ ≤ (∫⁻ _, edist x y ^ r ∂μ) ^ (1 / r) +
          (∫⁻ z, (g z ^ (1 / r) - edist x y) ^ r ∂μ) ^ (1 / r) :=
        ENNReal.lintegral_Lp_add_le aemeasurable_const hg'.aemeasurable hr₁
    _ ≤ (edist x y ^ r * μ univ) ^ (1 / r) + (∫⁻ z, edist y z ^ r ∂μ) ^ (1 / r) := by
        rw [lintegral_const]
        gcongr with z
        exact hle z

omit hp hp_top [OpensMeasurableSpace Y] in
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
    have hfin (x : Y) : F x ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hc x x₀, h₀⟩)
      (lintegral_edist_rpow_rpow_le_add μ hr x x₀)
    have hreal (x y : Y) :
        (F x).toReal ≤ (dist x y ^ r * μ.real univ) ^ s + (F y).toReal := by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hc x y, hfin y⟩)
        (lintegral_edist_rpow_rpow_le_add μ hr x y)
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
