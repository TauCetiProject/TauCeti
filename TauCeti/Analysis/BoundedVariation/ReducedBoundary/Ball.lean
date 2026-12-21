/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.ReducedBoundary.ContinuousNormal
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Covering.EssentialBoundary.LevelSet
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The reduced boundary of a ball

Let `μ` be an additive Haar measure on a finite-dimensional real inner product space `E`. For
`r > 0`, the ball `ball c r` has reduced boundary the sphere `sphere c r` in the whole space, with
outer normal `ν(x) = (x - c) / r` (`TauCeti.reducedBoundary_ball`, `TauCeti.outerNormal_ball`). Its
exterior `(closedBall c r)ᶜ`, a set of infinite volume, has the same reduced boundary and the
opposite normal (`TauCeti.reducedBoundary_compl_closedBall`,
`TauCeti.outerNormal_compl_closedBall`).

The reduced boundary lies in the frontier, the sphere, and the perimeter measure `|Dχ|` is
concentrated on it. The proof identifies the normal, then shows every point of the sphere is in
the reduced boundary.

* *The normal.* For the field `φ(x) = θ(x) (x - c) / r`, with a bump `θ` equal to one on the
  closed ball, the Gauss–Green formula gives `∫ ⟪φ, ν⟫ d|Dχ| = ∫_B div φ = (n / r) μ(B)`, which is
  the perimeter `|Dχ|(E)` (`TauCeti.perimeter_ball_eq_ofReal_div_mul`). On the sphere `φ` is the
  unit vector `(x - c) / r`, so `1 - ⟪φ, ν⟫ ≥ 0` there and integrates to zero: `ν = (x - c) / r`
  at `|Dχ|`-almost every point.
* *Every point of the sphere.* The ball is the superlevel set `{y | -r ^ 2 < -‖y - c‖ ^ 2}`,
  and `y ↦ -‖y - c‖ ^ 2` has nonzero derivative at every point `x` of the sphere, so `x` is an
  essential boundary point of the ball. The normal agrees `|Dχ|`-almost everywhere with the
  continuous field `(y - c) / r`, so `x` is in the reduced boundary with normal `(x - c) / r`
  (`TauCeti.mem_reducedBoundary_and_outerNormal_eq_of_continuousAt`).

## Main results

* `TauCeti.reducedBoundary_ball`: `∂*(ball c r) = sphere c r` for `r > 0`.
* `TauCeti.outerNormal_ball`: the outer normal at `x ∈ sphere c r` is `r⁻¹ • (x - c)`.
* `TauCeti.reducedBoundary_compl_closedBall`, `TauCeti.outerNormal_compl_closedBall`: the
  exterior of the closed ball has the same reduced boundary and the opposite normal.

## References

* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Chapter 15.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Module Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {c x : E} {r : ℝ}

/-- The perimeter measure of a ball is concentrated on the sphere. -/
private theorem ae_mem_sphere (hr : 0 < r) :
    ∀ᵐ y : (⊤ : Opens E) ∂variationMeasure μ ⊤ ((ball c r).indicator 1),
      (y : E) ∈ reducedBoundary μ ⊤ (ball c r) ∧ (y : E) ∈ sphere c r := by
  filter_upwards [ae_mem_reducedBoundary] with y hy
  exact ⟨hy, frontier_ball c hr.ne' ▸ reducedBoundary_subset_frontier hy⟩

/-- The perimeter measure of a ball has total mass `(n / r) μ (ball c r)`. -/
private theorem variationMeasure_ball_univ :
    variationMeasure μ ⊤ ((ball c r).indicator 1) univ =
      ENNReal.ofReal (finrank ℝ E / r) * μ (ball c r) := by
  rw [variationMeasure_univ (u := (ball c r).indicator 1)
    (locallyIntegrableOn_indicator_const measurableSet_ball.nullMeasurableSet 1)
    forall_isCompact_exists_totalVariationOn_indicator_ball_ne_top, ← perimeter_def,
    perimeter_ball_eq_ofReal_div_mul]

/-- The perimeter measure of a ball is finite. -/
private theorem isFiniteMeasure_variationMeasure_ball :
    IsFiniteMeasure (variationMeasure μ ⊤ ((ball c r).indicator 1)) :=
  ⟨by
    rw [variationMeasure_ball_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On the sphere, `(y - c) / r` is a unit vector. -/
private theorem norm_inv_smul_sub_eq_one (hr : 0 < r) {y : E} (hy : y ∈ sphere c r) :
    ‖r⁻¹ • (y - c)‖ = 1 := by
  rw [norm_smul, ← dist_eq_norm, mem_sphere.1 hy, Real.norm_of_nonneg (inv_nonneg.2 hr.le),
    inv_mul_cancel₀ hr.ne']

/-- **Gauss–Green for the ball against the radial field.** For a continuous field `φ` equal to
`(y - c) / r` on the sphere, `∫ ⟪φ, ν⟫ d|Dχ| = |Dχ| (E)`: the divergence of the radial field
is `n / r` on the ball, and `(n / r) μ (ball c r)` is the perimeter. -/
private theorem exists_integral_inner_outerNormal_ball_eq (hr : 0 < r) :
    ∃ φ : E → E, Continuous φ ∧ (∀ y ∈ sphere c r, φ y = r⁻¹ • (y - c)) ∧
      ∫ y, ⟪φ y, outerNormal μ ⊤ (ball c r) y⟫ ∂variationMeasure μ ⊤ ((ball c r).indicator 1) =
        (variationMeasure μ ⊤ ((ball c r).indicator 1)).real univ := by
  -- The field `θ (y - c) / r`, with a bump `θ` equal to one on the closed ball.
  let θ : ContDiffBump c := ⟨r, 2 * r, hr, by linarith⟩
  set φ : E → E := fun y => (r⁻¹ * θ y) • (y - c)
  have hφd : ContDiff ℝ 1 φ := (contDiff_const.mul θ.contDiff).smul (contDiff_id.sub contDiff_const)
  have hdiv (y : E) (hy : y ∈ ball c r) :
      LinearMap.trace ℝ E (fderiv ℝ φ y : E →ₗ[ℝ] E) = finrank ℝ E / r := by
    have hloc : φ =ᶠ[𝓝 y] fun z => r⁻¹ • (z - c) := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      simp only [φ]
      rw [θ.one_of_mem_closedBall (ball_subset_closedBall hz), mul_one]
    have hd : HasFDerivAt (fun z => r⁻¹ • (z - c)) (r⁻¹ • ContinuousLinearMap.id ℝ E) y :=
      ((hasFDerivAt_id y).sub_const c).const_smul _
    rw [hloc.fderiv_eq, hd.fderiv]
    simp [div_eq_inv_mul]
  refine ⟨φ, hφd.continuous, fun y hy => ?_, ?_⟩
  · simp only [φ]
    rw [θ.one_of_mem_closedBall (sphere_subset_closedBall hy), mul_one]
  rw [← integral_trace_fderiv_mul_indicator_eq_integral_inner_outerNormal
    (locallyIntegrableOn_indicator_const measurableSet_ball.nullMeasurableSet 1)
    forall_isCompact_exists_totalVariationOn_indicator_ball_ne_top
    hφd θ.hasCompactSupport.mul_left.smul_right (by simp), measureReal_def,
    variationMeasure_ball_univ, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ← measureReal_def]
  have hind (y : E) : LinearMap.trace ℝ E (fderiv ℝ φ y : E →ₗ[ℝ] E) *
      (ball c r).indicator 1 y =
        (ball c r).indicator (fun y => LinearMap.trace ℝ E (fderiv ℝ φ y : E →ₗ[ℝ] E)) y := by
    by_cases hy : y ∈ ball c r <;> simp [hy]
  simp_rw [hind]
  rw [integral_indicator measurableSet_ball, setIntegral_congr_fun measurableSet_ball hdiv,
    setIntegral_const, smul_eq_mul, mul_comm]

/-- **The outer normal of a ball**, almost everywhere: at `|Dχ|`-almost every point, the outer
normal of `ball c r` is `r⁻¹ • (y - c)`. -/
private theorem ae_outerNormal_ball_eq (hr : 0 < r) :
    ∀ᵐ y : (⊤ : Opens E) ∂variationMeasure μ ⊤ ((ball c r).indicator 1),
      outerNormal μ ⊤ (ball c r) y = r⁻¹ • ((y : E) - c) := by
  set V := variationMeasure μ ⊤ ((ball c r).indicator 1)
  have := isFiniteMeasure_variationMeasure_ball (μ := μ) (c := c) (r := r)
  obtain ⟨φ, hφc, hφs, hGG⟩ := exists_integral_inner_outerNormal_ball_eq (μ := μ) hr
  -- On the sphere, `φ` and `ν` are unit vectors, so `⟪φ, ν⟫ ≤ 1`.
  have hle (y : (⊤ : Opens E)) (hy : (y : E) ∈ reducedBoundary μ ⊤ (ball c r) ∧
      (y : E) ∈ sphere c r) : ‖⟪φ y, outerNormal μ ⊤ (ball c r) y⟫‖ ≤ 1 := by
    rw [hφs _ hy.2]
    exact (norm_inner_le_norm _ _).trans_eq (by
      rw [norm_inv_smul_sub_eq_one hr hy.2, norm_outerNormal hy.1, one_mul])
  have hint : Integrable (fun y : (⊤ : Opens E) => ⟪φ y, outerNormal μ ⊤ (ball c r) y⟫) V :=
    (integrable_const (1 : ℝ)).mono'
      (Measurable.inner (hφc.comp continuous_subtypeVal).measurable
        (measurable_outerNormal.comp measurable_subtypeVal)).aestronglyMeasurable
      ((ae_mem_sphere hr).mono hle)
  -- Hence `1 - ⟪φ, ν⟫`, nonnegative almost everywhere, integrates to zero.
  have hzero := (integral_eq_zero_iff_of_nonneg_ae (μ := V)
    (f := fun y : (⊤ : Opens E) => 1 - ⟪φ y, outerNormal μ ⊤ (ball c r) y⟫)
    ((ae_mem_sphere hr).mono fun y hy => sub_nonneg.2 ((le_abs_self _).trans (hle y hy)))
    ((integrable_const 1).sub hint)).1 (by
      rw [integral_sub (integrable_const 1) hint, hGG, integral_const, smul_eq_mul, mul_one,
        sub_self])
  filter_upwards [hzero, ae_mem_sphere hr] with y hy hys
  have h1 : ⟪r⁻¹ • ((y : E) - c), outerNormal μ ⊤ (ball c r) y⟫ = 1 := by
    rw [← hφs _ hys.2]
    have h := hy
    simp only [Pi.zero_apply] at h
    linarith
  have h2 := inner_eq_norm_mul_iff_real.1 (by
    rw [h1, norm_inv_smul_sub_eq_one hr hys.2, norm_outerNormal hys.1, one_mul])
  rwa [norm_inv_smul_sub_eq_one hr hys.2, norm_outerNormal hys.1, one_smul, one_smul,
    eq_comm] at h2

/-- Every point `x` of the sphere is an essential boundary point of the ball: the ball is the
superlevel set `{y | -‖x - c‖ ^ 2 < -‖y - c‖ ^ 2}` of a function with nonzero derivative at `x`. -/
private theorem mem_essentialBoundary_ball (hr : 0 < r) (hx : x ∈ sphere c r) :
    x ∈ essentialBoundary μ (ball c r) := by
  have hd : HasFDerivAt (fun y => -‖y - c‖ ^ 2) (-(2 • (innerSL ℝ (x - c)).comp
      (ContinuousLinearMap.id ℝ E))) x := ((hasFDerivAt_sub_const c).norm_sq).neg
  have hxc : x - c ≠ 0 := sub_ne_zero.2 (ne_of_mem_sphere hx hr.ne')
  have hball : {y | -‖x - c‖ ^ 2 < -‖y - c‖ ^ 2} = ball c r := by
    ext y
    rw [mem_ofPred_eq, neg_lt_neg_iff, ← dist_eq_norm, ← dist_eq_norm, mem_sphere.1 hx,
      mem_ball, sq_lt_sq₀ dist_nonneg hr.le]
  rw [← hball]
  refine hd.mem_essentialBoundary_setOf_lt fun h => hxc ?_
  refine inner_self_eq_zero (𝕜 := ℝ).1 ?_
  rw [inner_sub_left]
  simpa using congrArg (fun L : E →L[ℝ] ℝ => L (x - c)) h

/-- Every point `x` of the sphere is in the reduced boundary of the ball, with outer normal
`(x - c) / r`: the normal is `(y - c) / r` at `|Dχ|`-almost every point, a field continuous at
`x`. -/
private theorem mem_reducedBoundary_ball_and_outerNormal_eq (hr : 0 < r) (hx : x ∈ sphere c r) :
    x ∈ reducedBoundary μ ⊤ (ball c r) ∧ outerNormal μ ⊤ (ball c r) x = r⁻¹ • (x - c) :=
  mem_reducedBoundary_and_outerNormal_eq_of_continuousAt (N := fun y => r⁻¹ • (y - c))
    (locallyIntegrableOn_indicator_const measurableSet_ball.nullMeasurableSet 1)
    forall_isCompact_exists_totalVariationOn_indicator_ball_ne_top (by simp)
    (mem_essentialBoundary_ball hr hx)
    (by fun_prop : Continuous fun y : E => r⁻¹ • (y - c)).continuousAt
    ⟨univ, univ_mem, (ae_outerNormal_ball_eq hr).mono fun _ h _ => h⟩

/-- Every point of the sphere is in the reduced boundary of the ball. -/
theorem mem_reducedBoundary_ball (hr : 0 < r) (hx : x ∈ sphere c r) :
    x ∈ reducedBoundary μ ⊤ (ball c r) :=
  (mem_reducedBoundary_ball_and_outerNormal_eq hr hx).1

/-- **The reduced boundary of a ball** of radius `r > 0` is its sphere. -/
theorem reducedBoundary_ball (hr : 0 < r) : reducedBoundary μ ⊤ (ball c r) = sphere c r :=
  Subset.antisymm (fun _ hx => frontier_ball c hr.ne' ▸ reducedBoundary_subset_frontier hx)
    fun _ hx => mem_reducedBoundary_ball hr hx

/-- **The outer normal of a ball** of radius `r > 0` at a point `x` of its sphere is
`(x - c) / r`. -/
theorem outerNormal_ball (hr : 0 < r) (hx : x ∈ sphere c r) :
    outerNormal μ ⊤ (ball c r) x = r⁻¹ • (x - c) :=
  (mem_reducedBoundary_ball_and_outerNormal_eq hr hx).2

/-- The exterior of a closed ball agrees with the complement of the open ball up to the sphere,
a null set. -/
private theorem compl_closedBall_ae_eq (hr : 0 < r) :
    (closedBall c r)ᶜ =ᵐ[μ.restrict (⊤ : Opens E)] (ball c r)ᶜ :=
  ae_restrict_of_ae (μ.addHaar_closedBall_ae_eq_ball_of_ne_zero c r hr.ne').compl

/-- **The reduced boundary of the exterior of a ball**: the complement of the closed ball of
radius `r > 0`, a set of infinite volume, has the same reduced boundary, the sphere. -/
theorem reducedBoundary_compl_closedBall (hr : 0 < r) :
    reducedBoundary μ ⊤ (closedBall c r)ᶜ = sphere c r := by
  rw [reducedBoundary_congr_ae (compl_closedBall_ae_eq hr), reducedBoundary_compl,
    reducedBoundary_ball hr]

/-- **The outer normal of the exterior of a ball** at a point `x` of the sphere is
`-(x - c) / r`, opposite to that of the ball. -/
theorem outerNormal_compl_closedBall (hr : 0 < r) (hx : x ∈ sphere c r) :
    outerNormal μ ⊤ (closedBall c r)ᶜ x = -(r⁻¹ • (x - c)) := by
  rw [outerNormal_congr_ae (compl_closedBall_ae_eq hr),
    outerNormal_compl (mem_reducedBoundary_ball hr hx), outerNormal_ball hr hx]

end TauCeti
