/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.BrownianMotion.QuadraticVariation.Basic

/-!
# Left-point sums of a bounded predictable integrand need not converge to its Itô integral

Let `W` be a pre-Brownian motion relative to a filtration. For an integrand `H` whose paths are
bounded and left-continuous, the left-point sums `∑ⱼ H(tⱼ) (W(tⱼ₊₁) - W(tⱼ))` over grids of
`[0, t]` with vanishing mesh converge in probability to the Itô integral of `H`
(`TauCeti.Probability.IsItoIntegral.tendstoInMeasure_sum_mul_sub`). This file shows that for a
bounded predictable integrand they need not.

Fix a countable family of grids of `[0, t]`, `t > 0`. Let `H s = 1` if `s` is a left endpoint of one
of them, and `H s = 0` otherwise. There are only countably many left endpoints, so the Itô integral
of `H` is zero. But `H` is `1` at every point at which the sums evaluate it, so each of the sums is
`W t - W 0`.

For adapted integrands with continuous paths and bounded second moments, the weighted quadratic sums
`∑ⱼ H(tⱼ) (W(tⱼ₊₁) - W(tⱼ))²` converge in probability to `∫₀ᵗ H ds`, the integral of `H` against
the quadratic variation of `W`
(`TauCeti.Probability.IsFilteredPreBrownianReal.tendstoInMeasure_sum_mul_sq_sub`). For the integrand
above they do not: if the mesh of the grids tends to zero, they converge in probability to `t`, and
the integral is zero.

## Main results

* `TauCeti.Examples.LeftPointSums.isItoIntegral_integrand`: for countably many grids, the Itô
  integral of `H` is zero.
* `ProbabilityTheory.IsPreBrownianReal.not_tendstoInMeasure_sum_leftEndpoints_integrand_mul_sub`:
  for grids of `[0, t]` with `t > 0`, the left-point sums of `H` do not converge to zero in
  probability.
* `TauCeti.Examples.LeftPointSums.integral_integrand`: for countably many grids, the time integral
  of `H` is zero.
* `ProbabilityTheory.IsPreBrownianReal.tendstoInMeasure_sum_leftEndpoints_integrand_mul_sub_sq`:
  for grids of `[0, t]` with vanishing mesh, the quadratic sums weighted by `H` converge in
  probability to `t`.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.2, for the approximation of measurable adapted integrands by
  simple ones.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open TauCeti.Probability
open scoped NNReal Topology

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W : ℝ≥0 → Ω → ℝ} {N : ι → ℕ} {grid : ι → ℕ → ℝ≥0} {t : ℝ≥0}

namespace TauCeti.Examples.LeftPointSums

/-- The left endpoints of the intervals of all the grids `grid k 0, …, grid k (N k)`. -/
def leftEndpoints (N : ι → ℕ) (grid : ι → ℕ → ℝ≥0) : Set ℝ≥0 :=
  ⋃ k, grid k '' Set.Iio (N k)

/-- A time is a left endpoint if it is a point of one of the grids other than the last one. -/
@[simp]
theorem mem_leftEndpoints {s : ℝ≥0} :
    s ∈ leftEndpoints N grid ↔ ∃ k, ∃ j < N k, grid k j = s := by
  simp [leftEndpoints]

/-- The integrand which is `1` at the left endpoints of the grids and `0` at all other times. -/
noncomputable def integrand (N : ι → ℕ) (grid : ι → ℕ → ℝ≥0) (s : ℝ≥0) (_ : Ω) : ℝ :=
  (leftEndpoints N grid).indicator 1 s

/-- The integrand is the indicator function of the set of left endpoints. -/
theorem integrand_def (s : ℝ≥0) (ω : Ω) :
    integrand N grid s ω = (leftEndpoints N grid).indicator 1 s :=
  (rfl)

/-- The integrand is `1` at each left endpoint. -/
@[simp]
theorem integrand_grid (k : ι) {j : ℕ} (hj : j < N k) (ω : Ω) :
    integrand N grid (grid k j) ω = 1 :=
  Set.indicator_of_mem (mem_leftEndpoints.2 ⟨k, j, hj, rfl⟩) 1

/-- The integrand takes values in `[0, 1]`. -/
theorem integrand_mem_Icc (s : ℝ≥0) (ω : Ω) : integrand N grid s ω ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s,
    Set.indicator_le_self' (fun _ _ ↦ zero_le_one) s⟩

section Countable

variable [Countable ι]

/-- Countably many grids have only countably many left endpoints. -/
theorem countable_leftEndpoints (N : ι → ℕ) (grid : ι → ℕ → ℝ≥0) :
    (leftEndpoints N grid).Countable :=
  Set.countable_iUnion fun k ↦ (Set.to_countable (Set.Iio (N k))).image (grid k)

/-- For countably many grids, the integrand is predictable for every filtration. -/
theorem isStronglyPredictable_integrand : IsStronglyPredictable ℱ (integrand N grid) :=
  ((measurable_one.indicator (countable_leftEndpoints N grid).measurableSet).comp
    ℱ.measurable_fst_predictable).stronglyMeasurable

/-- For countably many grids, the integrand is zero at almost every time. -/
theorem ae_integrand_eq_zero (T : ℝ≥0) (ω : Ω) :
    ∀ᵐ s ∂timeMeasure T, integrand N grid s ω = 0 := by
  rw [timeMeasure_eq_nnvolume_restrict]
  filter_upwards [(countable_leftEndpoints N grid).ae_notMem _] with s hs
  exact Set.indicator_of_notMem hs 1

/-- **The integral is zero.** For countably many grids, the zero process is an Itô integral of the
integrand, against every driving process. -/
theorem isItoIntegral_integrand : IsItoIntegral ℱ P W (integrand N grid) 0 where
  isStronglyPredictable := isStronglyPredictable_integrand
  ae_continuous := .of_forall fun _ ↦ continuous_const
  exists_approx T := by
    obtain ⟨n, τ, a, hτ, ha, hE, hG⟩ :=
      (IsItoIntegral.zero (ℱ := ℱ) (P := P) (W := W)).exists_approx T
    -- Replacing the zero integrand by this one does not change the square errors.
    have h (K : ℝ≥0 → Ω → ℝ) (ω : Ω) : ∫⁻ s, ‖K s ω - integrand N grid s ω‖ₑ ^ 2 ∂timeMeasure T =
        ∫⁻ s, ‖K s ω - (0 : ℝ≥0 → Ω → ℝ) s ω‖ₑ ^ 2 ∂timeMeasure T := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_integrand_eq_zero (N := N) (grid := grid) T ω] with s hs
      simp [hs]
    exact ⟨n, τ, a, hτ, ha, by simpa only [h] using hE, hG⟩

/-- For countably many grids, the integral of the integrand over `(0, T]` with respect to time,
which is the quadratic variation of Brownian motion, is zero along every path. -/
@[simp]
theorem integral_integrand (T : ℝ≥0) (ω : Ω) : ∫ s, integrand N grid s ω ∂timeMeasure T = 0 :=
  integral_eq_zero_of_ae (ae_integrand_eq_zero T ω)

end Countable

/-- At the left endpoints of a grid the integrand is `1`, so it drops out of every sum weighted by
its values there. -/
theorem sum_integrand_mul (k : ι) (ω : Ω) (f : ℕ → ℝ) :
    ∑ j ∈ range (N k), integrand N grid (grid k j) ω * f j = ∑ j ∈ range (N k), f j :=
  sum_congr rfl fun j hj ↦ by rw [integrand_grid k (mem_range.1 hj), one_mul]

/-- Each left-point sum of the integrand is the increment of `W` over the whole grid. -/
theorem sum_mul_sub (k : ι) (ω : Ω) :
    ∑ j ∈ range (N k), integrand N grid (grid k j) ω * (W (grid k (j + 1)) ω - W (grid k j) ω) =
      W (grid k (N k)) ω - W (grid k 0) ω := by
  rw [sum_integrand_mul, sum_range_sub fun j ↦ W (grid k j) ω]

end TauCeti.Examples.LeftPointSums

namespace ProbabilityTheory.IsPreBrownianReal

open TauCeti.Examples.LeftPointSums

/-- **The left-point sums do not converge to zero.** Over grids of `[0, t]`, `t > 0`, the left-point
sums of the integrand which is `1` at the left endpoints of the grids and `0` elsewhere, against a
pre-Brownian motion, do not converge to zero in probability. If there are countably many grids, zero
is the Itô integral (`TauCeti.Examples.LeftPointSums.isItoIntegral_integrand`). The mesh of the
grids plays no role. -/
theorem not_tendstoInMeasure_sum_leftEndpoints_integrand_mul_sub
    (hW : IsPreBrownianReal W P) (ht : 0 < t)
    (hzero : ∀ k, grid k 0 = 0) (hlast : ∀ k, grid k (N k) = t) {l : Filter ι} [NeBot l] :
    ¬ TendstoInMeasure P (fun k ω ↦ ∑ j ∈ range (N k),
      integrand N grid (grid k j) ω * (W (grid k (j + 1)) ω - W (grid k j) ω)) l 0 := by
  intro h
  simp only [sum_mul_sub, hzero, hlast] at h
  -- The sums do not depend on the grid, so the increment would be almost surely zero.
  have h1 : TendstoInMeasure P (fun (_ : ℕ) ω ↦ W t ω - W 0 ω) atTop 0 := fun ε hε ↦ by
    simpa only [tendsto_nhds_unique tendsto_const_nhds (h ε hε)] using tendsto_const_nhds
  have h0 : W t - W 0 =ᵐ[P] 0 := tendstoInMeasure_ae_unique (tendstoInMeasure_const _) h1
  have : NullSingletonClass (gaussianReal 0 t) := nullSingletonClass_gaussianReal ht.ne'
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hne : ∀ᵐ ω ∂P, (W t - W 0) ω ≠ 0 :=
    (hW.hasLaw_sub_of_le ht.le).ae_iff (p := (· ≠ 0)) (by fun_prop) |>.2 (by simp [ae_iff])
  obtain ⟨ω, h2, h3⟩ := (h0.and hne).exists
  exact h3 h2

/-- **The weighted quadratic sums converge to the elapsed time.** Over grids of `[0, t]` with
vanishing mesh, the quadratic sums of a pre-Brownian motion weighted by the integrand which is `1`
at the left endpoints of the grids and `0` elsewhere converge in probability to `t`. If there are
countably many grids, the time integral of the integrand is zero
(`TauCeti.Examples.LeftPointSums.integral_integrand`). -/
theorem tendstoInMeasure_sum_leftEndpoints_integrand_mul_sub_sq
    (hW : IsPreBrownianReal W P)
    (hgrid : ∀ k, MonotoneOn (grid k) (Set.Iic (N k)))
    (hzero : ∀ k, grid k 0 = 0) (hlast : ∀ k, grid k (N k) = t) {l : Filter ι}
    {δ : ι → ℝ} (hmesh : ∀ k j, j < N k → (grid k (j + 1) : ℝ) - grid k j ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P (fun k ω ↦ ∑ j ∈ range (N k),
      integrand N grid (grid k j) ω * (W (grid k (j + 1)) ω - W (grid k j) ω) ^ 2) l
      fun _ ↦ (t : ℝ) := by
  simpa only [sum_integrand_mul, NNReal.coe_zero, sub_zero] using
    hW.tendstoInMeasure_sum_range_sub_sq hgrid hzero hlast hmesh hδ

end ProbabilityTheory.IsPreBrownianReal
