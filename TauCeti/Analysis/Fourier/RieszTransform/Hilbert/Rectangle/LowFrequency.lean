/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Rectangle.Basic
public import TauCeti.Analysis.Fourier.Multiplier.LowFrequency

/-!
# Shrinking sharp cube projections

Sharp projections onto the central frequency cubes `(-r,r)^d` converge strongly to
zero as `r → 0` on Bochner `Lᵖ`, for `1 < p < ∞` and positive dimension, whenever the
projections have a uniform operator bound. A bounded line Hilbert transform supplies
such projections, with the dimension-th power of its bound.

This is the small-frequency limit in homogeneous sharp frequency reconstruction.
It concerns norm convergence of each input, with no assertion of operator-norm
convergence or of randomized estimates.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.3 and 5.5.
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal FourierTransform Topology

namespace ContinuousLinearMap

variable {d X : Type*} [Fintype d] [Nonempty d]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Uniformly bounded sharp projections onto central cubes tend strongly to zero as
the radius tends to zero, in every positive dimension and for `1 < p < ∞`. -/
theorem tendsto_rectangleProjection_zero
    {P : ℝ → Lp X p (volume : Measure (EuclideanSpace ℝ d)) →L[ℂ]
      Lp X p (volume : Measure (EuclideanSpace ℝ d))}
    (hp : 1 < p) (hp_top : p ≠ ∞) {B : ℝ}
    (hbound : ∀ᶠ r in 𝓝 (0 : ℝ), ‖P r‖ ≤ B)
    (hP : ∀ r (a : EuclideanSpace ℝ d → X) (_ha : Integrable a)
      (hap : MemLp (𝓕⁻ a) p volume),
      (P r (hap.toLp (𝓕⁻ a)) : EuclideanSpace ℝ d → X) =ᵐ[volume]
        𝓕⁻ (fun ξ ↦ TauCeti.rectangleProjectionSymbol X (fun _ ↦ -r) (fun _ ↦ r) ξ (a ξ)))
    (f : Lp X p (volume : Measure (EuclideanSpace ℝ d))) :
    Tendsto (fun r ↦ P r f) (𝓝 0) (𝓝 0) := by
  apply tendsto_apply_zero_of_fourier_support_shrinks hp hp_top hbound hP
  intro s hs
  have hs' : WithLp.toLp 2 ⁻¹' s ∈ 𝓝 (0 : d → ℝ) :=
    (PiLp.continuous_toLp 2 (fun _ : d ↦ ℝ)).continuousAt.preimage_mem_nhds hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs'
  filter_upwards [eventually_lt_nhds (half_pos hε)] with r hr
  intro ξ hξ
  rw [TauCeti.rectangleProjectionSymbol_apply, ite_eq_right]
  intro hrect
  apply hξ
  apply hball
  rw [Metric.mem_ball, dist_zero_right]
  apply lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (half_pos hε).le).2 ?_) (half_lt_self hε)
  intro j
  rw [Real.norm_eq_abs]
  exact (abs_lt.mpr (hrect j)).le.trans hr.le

end ContinuousLinearMap

namespace TauCeti

variable {d X : Type*} [Fintype d] [Nonempty d]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ≥0}

/-- A line Hilbert bound yields sharp central cube projections with uniform bound `C^d`
that vanish strongly as their radius tends to zero. The full inverse Fourier core formula
specifies their action without requiring spatial integrability of the input. -/
theorem FourierMultiplierBound.exists_rectangleProjection_tendsto_zero
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ P : ℝ → Lp X p (volume : Measure (EuclideanSpace ℝ d)) →L[ℂ]
        Lp X p (volume : Measure (EuclideanSpace ℝ d)),
      (∀ r, ‖P r‖ ≤ C ^ Fintype.card d) ∧
      (∀ r (a : EuclideanSpace ℝ d → X) (_ha : Integrable a)
        (hap : MemLp (𝓕⁻ a) p volume),
        (P r (hap.toLp (𝓕⁻ a)) : EuclideanSpace ℝ d → X) =ᵐ[volume]
          𝓕⁻ (fun ξ ↦ rectangleProjectionSymbol X (fun _ ↦ -r) (fun _ ↦ r) ξ (a ξ))) ∧
      ∀ f : Lp X p (volume : Measure (EuclideanSpace ℝ d)),
        Tendsto (fun r ↦ P r f) (𝓝 0) (𝓝 0) := by
  have hb (r : ℝ) := h.rectangleProjection_of_hilbert (d := d) hp.le
    (fun _ ↦ -r) (fun _ ↦ r)
  have he (r : ℝ) := exists_fourierMultiplier_extension hp_top
    (fun _ ha _ ↦ (hb r).isFourierSymbol.integrable_apply ha)
    (fun _ ha hap ↦ ((hb r).memLp_and_eLpNorm_le ha hap).2)
  choose P hnorm hP _ using he
  refine ⟨P, hnorm, hP, fun f ↦ ?_⟩
  exact ContinuousLinearMap.tendsto_rectangleProjection_zero hp hp_top
    (.of_forall hnorm) hP f

end TauCeti
