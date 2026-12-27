/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import TauCeti.MeasureTheory.Measure.FrechetMean.CATZero
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Integral.Average.InnerProduct

/-!
# The centre of mass of a map to a CAT(0) space

Let `φ` be a map from a finite measure space `(Ω, μ)` to a metric space `X`. Its *centre of mass*
is a point minimizing the mean squared distance `x ↦ ∫ ω, d(x, φ ω)² dμ`. This is a quadratic
Fréchet barycenter of the image measure `μ.map φ`, so in a complete CAT(0) space there is exactly
one, as soon as the mean squared distance is finite.

If a group `L` with a left-invariant measure acts by isometries on `X`, the mean squared distance
to an orbit map `l ↦ l • q` is an invariant function, so `L` fixes its unique minimizer. This is
Cartan's construction of a fixed point. The construction of Bruhat and Tits, the circumcentre of
an orbit, needs no measure (`TauCeti.exists_forall_smul_eq_of_isBounded_orbit`).

## Main results

* `TauCeti.integral_dist_sq_eq_toReal_frechetPower_map`: the mean squared distance to `φ` is the
  quadratic Fréchet functional of `μ.map φ`.
* `TauCeti.isFrechetBarycenter_two_map_iff_isMinOn`: the centres of mass of `φ` are the quadratic
  Fréchet barycenters of `μ.map φ`.
* `TauCeti.existsUnique_isMinOn_integral_dist_sq`: in a complete CAT(0) metric space the centre of
  mass exists and is unique.
* `MeasureTheory.MemLp.isMinOn_integral_dist_sq_iff_eq_average`: in a Hilbert space the
  centre of mass is the average.
* `IsMinOn.smul_eq_of_integral_dist_smul_sq`: the centre of mass of an orbit is a fixed point.

## References

* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Academic Press (1978),
  Chapter I, §13.
-/

public section

open MeasureTheory Set

namespace TauCeti

section Pseudo

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [PseudoMetricSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {φ : Ω → X}

/-- The quadratic Fréchet functional of an image measure, as an integral over the source. -/
theorem frechetPower_two_map (hφ : AEMeasurable φ μ) (x : X) :
    frechetPower 2 (μ.map φ) x = ∫⁻ ω, ENNReal.ofReal (dist x (φ ω) ^ 2) ∂μ := by
  have hm : Measurable fun y ↦ edist x y ^ (2 : ENNReal).toReal :=
    (continuous_const.edist continuous_id).measurable.pow_const _
  rw [frechetPower_def, lintegral_map' hm.aemeasurable hφ]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, edist_dist, ENNReal.ofReal_pow dist_nonneg]

/-- The mean squared distance to `φ` is the real value of the quadratic Fréchet functional of the
image measure `μ.map φ`. If the mean squared distance is infinite, both sides are `0`. -/
theorem integral_dist_sq_eq_toReal_frechetPower_map (hφ : AEMeasurable φ μ) (x : X) :
    ∫ ω, dist x (φ ω) ^ 2 ∂μ = (frechetPower 2 (μ.map φ) x).toReal := by
  rw [frechetPower_two_map hφ, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact (((continuous_const.dist continuous_id).pow 2).measurable.comp_aemeasurable
    hφ).aestronglyMeasurable

/-- If the mean squared distance to `φ` is finite at one point, the points minimizing it are the
quadratic Fréchet barycenters of the image measure `μ.map φ`. -/
theorem isFrechetBarycenter_two_map_iff_isMinOn [IsFiniteMeasure μ] (hφ : AEMeasurable φ μ)
    {x₀ : X} (h₀ : Integrable (fun ω ↦ dist x₀ (φ ω) ^ 2) μ) {c : X} :
    IsFrechetBarycenter 2 (μ.map φ) c ↔
      IsMinOn (fun x ↦ ∫ ω, dist x (φ ω) ^ 2 ∂μ) univ c := by
  have hfin := frechetPower_ne_top_of_ne_top (p := 2) (μ.map φ) (x₀ := x₀) <| by
    rw [frechetPower_two_map hφ]
    exact h₀.lintegral_lt_top.ne
  simp only [isFrechetBarycenter_iff_frechetPower_ne_top_and_forall_le two_ne_zero
    ENNReal.ofNat_ne_top, isMinOn_univ_iff, integral_dist_sq_eq_toReal_frechetPower_map hφ,
    ENNReal.toReal_le_toReal (hfin _) (hfin _), ne_eq, hfin c, not_false_eq_true, true_and]

end Pseudo

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [NeZero μ]
  [MetricSpace X] [IsCATZeroSpace X] {φ : Ω → X}

/-- In a CAT(0) metric space there is at most one point minimizing the mean squared distance to
`φ`. No completeness is assumed. -/
theorem subsingleton_setOf_isMinOn_integral_dist_sq (hφ : AEStronglyMeasurable φ μ) {x₀ : X}
    (h₀ : Integrable (fun ω ↦ dist x₀ (φ ω) ^ 2) μ) :
    {c | IsMinOn (fun x ↦ ∫ ω, dist x (φ ω) ^ 2 ∂μ) univ c}.Subsingleton := by
  borelize X
  have : NeZero (μ.map φ) :=
    ⟨(Measure.map_ne_zero_iff hφ.aemeasurable).2 (NeZero.ne μ)⟩
  refine (subsingleton_frechetBarycenters_two (μ.map φ)).anti fun c hc ↦ ?_
  exact mem_frechetBarycenters.2
    ((isFrechetBarycenter_two_map_iff_isMinOn hφ.aemeasurable h₀).2 hc)

/-- **Existence and uniqueness of the centre of mass.** In a complete CAT(0) metric space, the mean
squared distance `x ↦ ∫ ω, d(x, φ ω)² dμ` to a map `φ` from a space with a nonzero finite measure
has exactly one minimizer, if it is finite at one point. -/
theorem existsUnique_isMinOn_integral_dist_sq [CompleteSpace X] (hφ : AEStronglyMeasurable φ μ)
    {x₀ : X} (h₀ : Integrable (fun ω ↦ dist x₀ (φ ω) ^ 2) μ) :
    ∃! c, IsMinOn (fun x ↦ ∫ ω, dist x (φ ω) ^ 2 ∂μ) univ c := by
  borelize X
  obtain ⟨c, hc⟩ := exists_isFrechetBarycenter_two (μ.map φ) (x₀ := x₀) <| by
    rw [frechetPower_two_map hφ.aemeasurable]
    exact h₀.lintegral_lt_top.ne
  have hc' := (isFrechetBarycenter_two_map_iff_isMinOn hφ.aemeasurable h₀).1 hc
  exact ⟨c, hc', fun _ h ↦ subsingleton_setOf_isMinOn_integral_dist_sq hφ h₀ h hc'⟩

end TauCeti

open TauCeti

/-- **In a Hilbert space the centre of mass is the average.** For a square-integrable `φ`, the point
minimizing the mean squared distance to `φ` is `⨍ ω, φ ω ∂μ`. -/
theorem MeasureTheory.MemLp.isMinOn_integral_dist_sq_iff_eq_average {Ω F : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [NeZero μ] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {φ : Ω → F} (hφ : MemLp φ 2 μ) {c : F} :
    IsMinOn (fun x ↦ ∫ ω, dist x (φ ω) ^ 2 ∂μ) univ c ↔ c = ⨍ ω, φ ω ∂μ := by
  have h := hφ.integral_norm_sub_sq_le_iff_dist_average_eq_infDist (mem_univ c)
  rw [Metric.infDist_zero_of_mem (mem_univ _), dist_eq_zero, eq_comm] at h
  simpa only [isMinOn_univ_iff, mem_univ, true_imp_iff, dist_comm _ (φ _), dist_eq_norm] using h

/-- **The centre of mass of an orbit is a fixed point.** Let a group `L` with a nonzero finite
left-invariant measure act by isometries on a CAT(0) metric space, and let the mean squared
distance `x ↦ ∫ l, d(x, l • q)² dμ` to the orbit of `q` be finite. Then `L` fixes every point `c`
which minimizes it. No completeness is assumed, and `L` needs no topology. -/
theorem IsMinOn.smul_eq_of_integral_dist_smul_sq {X : Type*} [MetricSpace X] [IsCATZeroSpace X]
    {L : Type*} [Group L] [MeasurableSpace L] [MeasurableMul L] [MulAction L X]
    [IsIsometricSMul L X]
    {μ : Measure L} [IsFiniteMeasure μ] [NeZero μ] [μ.IsMulLeftInvariant] {q x₀ c : X}
    (hq : AEStronglyMeasurable (fun l : L ↦ l • q) μ)
    (h₀ : Integrable (fun l : L ↦ dist x₀ (l • q) ^ 2) μ)
    (hc : IsMinOn (fun x ↦ ∫ l : L, dist x (l • q) ^ 2 ∂μ) univ c) (l : L) : l • c = c := by
  refine subsingleton_setOf_isMinOn_integral_dist_sq hq h₀ ?_ hc
  -- The mean squared distance takes the same value at `l • c` and at `c`.
  have h : ∫ a : L, dist (l • c) (a • q) ^ 2 ∂μ = ∫ a : L, dist c (a • q) ^ 2 ∂μ := by
    rw [← integral_mul_left_eq_self _ l]
    simp only [mul_smul, dist_smul]
  exact mem_ofPred.2 (isMinOn_univ_iff.2 fun x ↦ h.trans_le (isMinOn_univ_iff.1 hc x))
