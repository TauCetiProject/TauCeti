/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.CameronMartin
public import TauCeti.Probability.BrownianMotion.GridExponential.Basic
public import TauCeti.Probability.Process.DyadicGrid
public import TauCeti.Probability.Process.TimeMeasure.GridAverage
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Integral.L2NormSq
import TauCeti.Order.Interval.Set.Fin
import TauCeti.Probability.BrownianMotion.Integral.Isonormal
import TauCeti.Probability.Distributions.Gaussian.MeanVariance
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Malliavin.Wick.Exponential
import TauCeti.Probability.Process.FiniteGrid

/-!
# The Cameron–Martin density along finite grids

Let `B` be a real pre-Brownian motion, `τ 0 ≤ ⋯ ≤ τ n` a finite grid of times and `h` a function
with `h (τ 0) = 0`. With the slopes `θ k = (h (τ (k + 1)) - h (τ k)) / (τ (k + 1) - τ k)` as
heights, `TauCeti.Probability.gridExponential τ θ B n` is the density of the law of the values of
`B + h` at the grid points; see
`TauCeti/Probability/BrownianMotion/GridExponential/Translation.lean`. This file compares these
densities for different grids, and with the density on a whole interval.

The densities of two nested grids are consistent: the conditional expectation of the density of the
finer grid given the values of `B` at the points of the coarser one is the density of the coarser
grid. This holds for every `h` with the same value at the first points of the two grids. So the
densities along the dyadic grids of `[0, T]` form a martingale, for every `h`.

Now let `h t = ∫₀ᵗ u` on `[0, T]` with `u` in `L²(0, T)`. Then `exp (∫₀ᵀ u dB - ½ ∫₀ᵀ u²)` is the
density of the Cameron–Martin theorem. Its conditional expectation given the values of `B` at the
points of a grid in `[0, T]` that starts at `0` is the density of the grid. The martingale along the
dyadic grids converges to it almost surely and in every `Lᵖ`, `p < ∞`, and the mean square error of
a grid is `exp (∫₀ᵀ u²) - exp (∑ₖ aₖ² / Δₖ)`, where `Δₖ = τ (k + 1) - τ k` and
`aₖ = h (τ (k + 1)) - h (τ k)`.

## Main results

All grids `τ` and `σ` are nondecreasing.

* `TauCeti.Probability.IsCameronMartinShift.gridAverageLp_toLp` and
  `TauCeti.Probability.IsCameronMartinShift.norm_gridAverageLp_toLp_sq`: for a grid in `[0, T]` the
  grid average of the velocity of a Cameron–Martin shift `h` is the step function with the slopes
  `aₖ / Δₖ` of `h`, and its energy is `∑ₖ aₖ² / Δₖ`.
* `ProbabilityTheory.IsGaussianProcess.integrable_gridExponential_rpow`: every real power of
  `gridExponential τ θ B n` is integrable for deterministic heights `θ` and a Gaussian process `B`.
* `ProbabilityTheory.IsPreBrownianReal.integral_gridExponential_rpow`: all real moments of
  `gridExponential τ θ B n` for deterministic heights `θ`.
* `ProbabilityTheory.IsPreBrownianReal.condExp_gridExponential_ae_eq`: the consistency of the
  densities of two nested grids `τ` and `σ`, for any function `h` with `h (τ 0) = h (σ 0)`, if `B`
  is measurable at each point of the coarser grid `τ`.
* `ProbabilityTheory.IsPreBrownianReal.indepFun_wienerIntegral_sub_grid`: `∫₀ᵀ u dB` minus its
  approximation on a grid `τ` in `[0, T]` with `h (τ 0) = 0` is independent of the values of `B` at
  the grid points.
* `ProbabilityTheory.IsPreBrownianReal.hasLaw_wienerIntegral_sub_grid`: for a grid in `[0, T]` this
  difference is centred Gaussian with variance `∫₀ᵀ u² - ∑ₖ aₖ² / Δₖ`.
* `ProbabilityTheory.IsPreBrownianReal.condExp_exp_wienerIntegral_ae_eq_gridExponential`: the
  conditional expectation of the Cameron–Martin density given the values at the points of a grid `τ`
  in `[0, T]`, if `h (τ 0) = 0` and `B` is measurable at each grid point.
* `ProbabilityTheory.IsPreBrownianReal.integral_exp_wienerIntegral_sub_gridExponential_sq`: the
  mean square error of a grid in `[0, T]`.
* `ProbabilityTheory.IsPreBrownianReal.martingale_gridExponential_dyadic`: the martingale along the
  dyadic grids of `[0, T]` for any function `h`, if `B` is measurable at each time.
* `ProbabilityTheory.IsPreBrownianReal.ae_tendsto_gridExponential_dyadic` and
  `ProbabilityTheory.IsPreBrownianReal.tendsto_eLpNorm_gridExponential_dyadic_sub`: its convergence
  almost surely and in `Lᵖ`, `p < ∞`, for a Cameron–Martin shift `h` on `[0, T]`.

## References

* P. Mörters, Y. Peres, *Brownian Motion*, Cambridge University Press, 2010, Theorem 1.38.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace TauCeti.Probability

variable {T : ℝ≥0} {τ : ℕ → ℝ≥0} {θ : ℕ → ℝ} {n : ℕ}

variable (T τ θ n) in
/-- The step function in `L²(0, T)` that is equal to `θ k` on the cell `(τ k, τ (k + 1)]` for
`k < n`. -/
private def gridStep : Lp ℝ 2 (timeMeasure T) :=
  ∑ k : Fin n, indicatorConstLp 2 (measurableSet_Ioc (a := τ k) (b := τ (k + 1)))
    (measure_ne_top _ _) (θ k)

/-- The energy of the step function of a grid. -/
private theorem norm_gridStep_sq (hτ : MonotoneOn τ (Iic n)) (hT : τ n ≤ T) :
    ‖gridStep T τ θ n‖ ^ 2 = ∑ k ∈ Finset.range n, θ k ^ 2 * ((τ (k + 1) : ℝ) - τ k) := by
  have hm := hτ.comp_fin_val
  rw [L2.norm_sq_eq_integral_sq_of_ae_eq (EventuallyEq.refl _ _), gridStep,
    integral_comp_sum_indicatorConstLp (fun _ ↦ measurableSet_Ioc) (fun _ ↦ measure_ne_top _ _)
      hm.pairwise_disjoint_on_Ioc_castSucc_succ _ (φ := fun x ↦ x ^ 2) (by simp),
    ← Fin.sum_univ_eq_sum_range fun k ↦ θ k ^ 2 * ((τ (k + 1) : ℝ) - τ k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [measureReal_timeMeasure_Ioc_of_le (hm k.castSucc_le_succ) ((hm (Fin.le_last _)).trans hT),
    smul_eq_mul, mul_comm]
  simp only [Fin.val_castSucc, Fin.val_succ]

/-- The integral of the step function up to the grid point `τ j`. -/
private theorem inner_gridStep (hτ : MonotoneOn τ (Iic n)) (hT : τ n ≤ T) {j : ℕ} (hj : j ≤ n) :
    ⟪indicatorConstLp 2 (measurableSet_Iic (a := τ j)) (measure_ne_top (timeMeasure T) _) (1 : ℝ),
      gridStep T τ θ n⟫ = ∑ k ∈ Finset.range j, θ k * ((τ (k + 1) : ℝ) - τ k) := by
  -- the cells before `τ j` lie in `[0, τ j]`, and the others do not meet it
  have hcell (k : Fin n) : ⟪indicatorConstLp 2 (measurableSet_Iic (a := τ j))
      (measure_ne_top (timeMeasure T) _) (1 : ℝ), indicatorConstLp 2
        (measurableSet_Ioc (a := τ k) (b := τ (k + 1))) (measure_ne_top _ _) (θ k)⟫ =
      if (k : ℕ) < j then θ k * ((τ (k + 1) : ℝ) - τ k) else 0 := by
    rw [L2.inner_indicatorConstLp_indicatorConstLp]
    split_ifs with hk
    · have hkj : τ (k + 1) ≤ τ j := hτ (mem_Iic.2 k.is_lt) hj hk
      rw [inter_eq_right.2 (Ioc_subset_Iic_self.trans (Iic_subset_Iic.2 hkj)),
        measureReal_timeMeasure_Ioc_of_le
          (hτ (mem_Iic.2 k.is_lt.le) (mem_Iic.2 k.is_lt) (Nat.le_succ k))
          (hkj.trans ((hτ hj (mem_Iic.2 le_rfl) hj).trans hT))]
      simp [mul_comm]
    · rw [(Iic_disjoint_Ioc (hτ hj (mem_Iic.2 k.is_lt.le) (not_lt.1 hk))).inter_eq]
      simp
  rw [gridStep, inner_sum, Finset.sum_congr rfl fun k _ ↦ hcell k, ← Finset.sum_filter,
    sum_filter_val_lt_eq_sum_range j fun k ↦ θ k * ((τ (k + 1) : ℝ) - τ k), min_eq_left hj]

variable (τ θ n) in
/-- The step function of a grid is the velocity of a Cameron–Martin shift. -/
private theorem isCameronMartinShift_gridStep :
    IsCameronMartinShift T (fun t ↦ ∫ s, gridStep T τ θ n s ∂timeMeasure t) (gridStep T τ θ n) :=
  ⟨Lp.stronglyMeasurable _, Lp.memLp _, fun _ _ ↦ rfl⟩

/-- **The grid average of a Cameron–Martin velocity.** For a monotone grid in `[0, T]` the grid
average of the velocity of a Cameron–Martin shift `h` is the step function whose value on each cell
`(τ k, τ (k + 1)]` is the slope of `h` over the cell. -/
theorem IsCameronMartinShift.gridAverageLp_toLp {h u : ℝ≥0 → ℝ} (hh : IsCameronMartinShift T h u)
    {N : ℕ} {τ : Fin (N + 1) → ℝ≥0} (hτ : Monotone τ) (hT : τ (Fin.last N) ≤ T) :
    gridAverageLp T τ (hh.memLp.toLp u) = ∑ k : Fin N, indicatorConstLp 2
      (measurableSet_Ioc (a := τ k.castSucc) (b := τ k.succ)) (measure_ne_top _ _)
      ((h (τ k.succ) - h (τ k.castSucc)) / ((τ k.succ : ℝ) - τ k.castSucc)) := by
  rw [gridAverageLp_apply_eq_div hτ hT]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_congr_ae (ae_restrict_of_ae hh.memLp.coeFn_toLp),
    hh.setIntegral_Ioc (hτ k.castSucc_le_succ) ((hτ (Fin.le_last _)).trans hT)]

/-- **The energy of the grid average of a Cameron–Martin velocity.** For a monotone grid in `[0, T]`
and a Cameron–Martin shift `h` it is `∑ₖ (h (τ (k + 1)) - h (τ k))² / (τ (k + 1) - τ k)`. Cells of
length zero contribute zero. -/
theorem IsCameronMartinShift.norm_gridAverageLp_toLp_sq {h u : ℝ≥0 → ℝ}
    (hh : IsCameronMartinShift T h u) {N : ℕ} {τ : Fin (N + 1) → ℝ≥0} (hτ : Monotone τ)
    (hT : τ (Fin.last N) ≤ T) :
    ‖gridAverageLp T τ (hh.memLp.toLp u)‖ ^ 2 =
      ∑ k : Fin N, (h (τ k.succ) - h (τ k.castSucc)) ^ 2 / ((τ k.succ : ℝ) - τ k.castSucc) := by
  rw [norm_gridAverageLp_sq hτ hT]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_congr_ae (ae_restrict_of_ae hh.memLp.coeFn_toLp),
    hh.setIntegral_Ioc (hτ k.castSucc_le_succ) ((hτ (Fin.le_last _)).trans hT)]

/-- The step function with the slopes of a Cameron–Martin shift `h` is the grid average of the
velocity. -/
private theorem gridStep_slope_eq {h u : ℝ≥0 → ℝ} (hh : IsCameronMartinShift T h u)
    (hτ : MonotoneOn τ (Iic n)) (hT : τ n ≤ T) :
    gridStep T τ (fun k ↦ (h (τ (k + 1)) - h (τ k)) / ((τ (k + 1) : ℝ) - τ k)) n =
      gridAverageLp T (fun k : Fin (n + 1) ↦ τ k) (hh.memLp.toLp u) := by
  rw [hh.gridAverageLp_toLp hτ.comp_fin_val hT, gridStep]
  simp only [Fin.val_castSucc, Fin.val_succ]

/-- The energy of the grid average of the velocity, as a sum over `range n`. -/
private theorem norm_gridAverageLp_toLp_sq_eq_sum_range {h u : ℝ≥0 → ℝ}
    (hh : IsCameronMartinShift T h u) (hτ : MonotoneOn τ (Iic n)) (hT : τ n ≤ T) :
    ‖gridAverageLp T (fun k : Fin (n + 1) ↦ τ k) (hh.memLp.toLp u)‖ ^ 2 =
      ∑ k ∈ Finset.range n, (h (τ (k + 1)) - h (τ k)) ^ 2 / ((τ (k + 1) : ℝ) - τ k) := by
  rw [hh.norm_gridAverageLp_toLp_sq hτ.comp_fin_val hT,
    ← Fin.sum_univ_eq_sum_range fun k ↦ (h (τ (k + 1)) - h (τ k)) ^ 2 / ((τ (k + 1) : ℝ) - τ k)]
  simp only [Fin.val_castSucc, Fin.val_succ]

/-- The step function with the slopes of `h` is the orthogonal projection of the velocity, so its
inner product with the velocity is its energy. -/
private theorem inner_toLp_gridStep {h u : ℝ≥0 → ℝ} (hh : IsCameronMartinShift T h u)
    (hτ : MonotoneOn τ (Iic n)) (hT : τ n ≤ T) :
    ⟪hh.memLp.toLp u, gridStep T τ
        (fun k ↦ (h (τ (k + 1)) - h (τ k)) / ((τ (k + 1) : ℝ) - τ k)) n⟫ =
      ∑ k ∈ Finset.range n, (h (τ (k + 1)) - h (τ k)) ^ 2 / ((τ (k + 1) : ℝ) - τ k) := by
  obtain ⟨hK, hP⟩ := isStarProjection_iff_eq_starProjection_range.1
    (isStarProjection_gridAverageLp (T := T) hτ.comp_fin_val)
  rw [← norm_gridAverageLp_toLp_sq_eq_sum_range hh hτ hT, gridStep_slope_eq hh hτ hT, hP,
    real_inner_comm, ← Submodule.norm_sq_starProjection_eq_inner]

/-- The points of the dyadic grid of level `n` are nondecreasing. -/
private theorem monotone_dyadic (T : ℝ≥0) (n : ℕ) : Monotone fun k : ℕ ↦ k * (T / 2 ^ n) :=
  Nat.mono_cast.mul_const' _

/-- The cells of the dyadic grid of level `n` have length `T / 2 ^ n`. -/
private theorem gridExponential_dyadic_eq {Ω : Type*} (h : ℝ≥0 → ℝ) (T : ℝ≥0) (B : ℝ≥0 → Ω → ℝ)
    (n : ℕ) :
    gridExponential (fun k ↦ k * (T / 2 ^ n)) (fun k _ ↦
        (h (↑(k + 1) * (T / 2 ^ n)) - h (k * (T / 2 ^ n))) / (T / 2 ^ n)) B (2 ^ n) =
      gridExponential (fun k ↦ k * (T / 2 ^ n)) (fun k _ ↦
        (h (↑(k + 1) * (T / 2 ^ n)) - h (k * (T / 2 ^ n))) /
          (((↑(k + 1) * (T / 2 ^ n) : ℝ≥0) : ℝ) - (k * (T / 2 ^ n) : ℝ≥0))) B (2 ^ n) := by
  congr with k ω
  push_cast
  ring

end TauCeti.Probability

namespace ProbabilityTheory.IsPreBrownianReal

open TauCeti TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {h u : ℝ≥0 → ℝ} {τ : ℕ → ℝ≥0} {θ : ℕ → ℝ} {n : ℕ}

/-- The Wiener integral of the step function of a grid. -/
private theorem wienerIntegral_gridStep_ae_eq (hB : IsPreBrownianReal B P)
    (hτ : MonotoneOn τ (Iic n)) (hT : τ n ≤ T) (θ : ℕ → ℝ) :
    hB.wienerIntegral T (gridStep T τ θ n) =ᵐ[P] fun ω ↦
      ∑ k ∈ Finset.range n, θ k * (B (τ (k + 1)) ω - B (τ k) ω) := by
  have hmin {j : ℕ} (hj : j ≤ n) : min (τ j) T = τ j :=
    min_eq_left ((hτ hj (mem_Iic.2 le_rfl) hj).trans hT)
  refine (hB.coeFn_wienerIntegral_sum_indicatorConstLp_Ioc T Finset.univ (s := fun k : Fin n ↦ τ k)
    (t := fun k ↦ τ (k + 1)) (fun k _ ↦ hτ (mem_Iic.2 k.is_lt.le) (mem_Iic.2 k.is_lt)
      (Nat.le_succ k)) fun k ↦ θ k).trans (.of_forall fun ω ↦ ?_)
  refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range (fun k ↦ θ k * (B (τ (k + 1)) ω - B (τ k) ω)) n)
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hmin k.is_lt, hmin k.is_lt.le]

/-- The Wick exponential of the step function of a grid is the density of the grid. -/
private theorem wickExp_gridStep_ae_eq (hB : IsPreBrownianReal B P)
    (hτ : MonotoneOn τ (Iic n)) (hT : τ n ≤ T) (θ : ℕ → ℝ) :
    wickExp (fun f : Lp ℝ 2 (timeMeasure T) ↦ ⇑(hB.wienerIntegral T f)) (gridStep T τ θ n) =ᵐ[P]
      gridExponential τ (fun k _ ↦ θ k) B n := by
  filter_upwards [hB.wienerIntegral_gridStep_ae_eq hτ hT θ] with ω hω
  rw [wickExp_def, hω, norm_gridStep_sq hτ hT, gridExponential_def, Finset.sum_sub_distrib,
    Finset.sum_div]

/-- The Wiener integral of the velocity minus the step function, in terms of the grid values. -/
private theorem wienerIntegral_sub_gridStep_ae_eq (hB : IsPreBrownianReal B P)
    (hu : MemLp u 2 (timeMeasure T)) (hτ : MonotoneOn τ (Iic n)) (hT : τ n ≤ T) (θ : ℕ → ℝ) :
    hB.wienerIntegral T (hu.toLp u - gridStep T τ θ n) =ᵐ[P] fun ω ↦
      hB.wienerIntegral T (hu.toLp u) ω -
        ∑ k ∈ Finset.range n, θ k * (B (τ (k + 1)) ω - B (τ k) ω) := by
  rw [map_sub]
  exact Lp.coeFn_sub_ae_eq_of_ae_eq .rfl (hB.wienerIntegral_gridStep_ae_eq hτ hT θ)

/-- The Wick exponential of the dyadic average of the velocity is the density of the dyadic grid. -/
private theorem wickExp_gridAverageLp_dyadic_ae_eq (hB : IsPreBrownianReal B P)
    (hh : IsCameronMartinShift T h u) (n : ℕ) :
    wickExp (fun f : Lp ℝ 2 (timeMeasure T) ↦ ⇑(hB.wienerIntegral T f))
        (gridAverageLp T (dyadicTime T n) (hh.memLp.toLp u)) =ᵐ[P]
      gridExponential (fun k ↦ k * (T / 2 ^ n)) (fun k _ ↦
        (h (↑(k + 1) * (T / 2 ^ n)) - h (k * (T / 2 ^ n))) / (T / 2 ^ n)) B (2 ^ n) := by
  have hT : ((2 ^ n : ℕ) : ℝ≥0) * (T / 2 ^ n) = T := by
    push_cast
    exact mul_div_cancel₀ _ (by positivity)
  rw [gridExponential_dyadic_eq, funext (dyadicTime_def T n),
    ← gridStep_slope_eq hh ((monotone_dyadic T n).monotoneOn _) hT.le]
  exact hB.wickExp_gridStep_ae_eq ((monotone_dyadic T n).monotoneOn _) hT.le _

/-- For deterministic heights, every real power of a grid exponential is integrable along a Gaussian
process. The grid need not be nondecreasing. -/
theorem _root_.ProbabilityTheory.IsGaussianProcess.integrable_gridExponential_rpow
    (hB : IsGaussianProcess B P) (τ : ℕ → ℝ≥0) (θ : ℕ → ℝ) (n : ℕ) (p : ℝ) :
    Integrable (fun ω ↦ gridExponential τ (fun k _ ↦ θ k) B n ω ^ p) P := by
  have := hB.isProbabilityMeasure
  refine ((integrable_exp_mul_sum_mul_gaussianReal (Finset.range n) (fun _ ↦ inferInstance)
    (fun k _ ↦ (hB.hasGaussianLaw_fun_sub (s := τ (k + 1)) (t := τ k)).hasLaw_gaussianReal)
    θ p).const_mul (exp (-(∑ k ∈ Finset.range n,
      θ k ^ 2 * ((τ (k + 1) : ℝ) - τ k) / 2 * p)))).congr (.of_forall fun ω ↦ ?_)
  simp only [gridExponential_def, ← exp_mul, ← exp_add, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring_nf

/-- **Moments of a grid exponential.** For deterministic heights `θ` on a nondecreasing grid and
every real `p`, the mean of the `p`-th power is
`exp (p (p - 1) / 2 * ∑ₖ (θ k)² (τ (k + 1) - τ k))`. For `p = 1` the mean is one. -/
theorem integral_gridExponential_rpow (hB : IsPreBrownianReal B P) (hτ : MonotoneOn τ (Iic n))
    (θ : ℕ → ℝ) (p : ℝ) :
    ∫ ω, gridExponential τ (fun k _ ↦ θ k) B n ω ^ p ∂P =
      exp (p * (p - 1) *
        (∑ k ∈ Finset.range n, θ k ^ 2 * ((τ (k + 1) : ℝ) - τ k)) / 2) := by
  rw [← norm_gridStep_sq hτ le_rfl, ← (hB.isIsonormal_wienerIntegral (τ n)).integral_wickExp_rpow]
  exact integral_congr_ae ((hB.wickExp_gridStep_ae_eq hτ le_rfl θ).mono fun ω hω ↦ by simp [hω])

/-- Let `h` be a Cameron–Martin shift with velocity `u` on `[0, T]`, and let `τ` be a nondecreasing
grid in `[0, T]` with `h (τ 0) = 0`. The difference of `∫₀ᵀ u dB` and its approximation on the
grid, the sum of the increments of `B` times the slopes of `h`, is independent of the values of `B`
at the grid points. -/
theorem indepFun_wienerIntegral_sub_grid (hB : IsPreBrownianReal B P)
    (hh : IsCameronMartinShift T h u) (hτ : MonotoneOn τ (Iic n)) (h0 : h (τ 0) = 0)
    (hT : τ n ≤ T) :
    IndepFun (fun ω ↦ hB.wienerIntegral T (hh.memLp.toLp u) ω - ∑ k ∈ Finset.range n,
        (h (τ (k + 1)) - h (τ k)) / ((τ (k + 1) : ℝ) - τ k) * (B (τ (k + 1)) ω - B (τ k) ω))
      (fun ω (j : Fin (n + 1)) ↦ B (τ j) ω) P := by
  have hle (j : Fin (n + 1)) : min (τ j) T = τ j :=
    min_eq_left ((hτ.comp_fin_val (Fin.le_last j)).trans hT)
  let e : Fin (n + 1) → Lp ℝ 2 (timeMeasure T) := fun j ↦
    indicatorConstLp 2 (measurableSet_Iic (a := τ j)) (measure_ne_top _ _) 1
  set v := hh.memLp.toLp u - gridStep T τ
    (fun k ↦ (h (τ (k + 1)) - h (τ k)) / ((τ (k + 1) : ℝ) - τ k)) n with hv
  have hX : (fun ω j ↦ hB.wienerIntegral T (e j) ω) =ᵐ[P] fun ω j ↦ B (τ j) ω := by
    filter_upwards [ae_all_iff.2 fun j : Fin (n + 1) ↦ hB.coeFn_toL2 (τ j)] with ω hω
    ext j
    simp [e, hle, hω]
  -- the difference to the step function is orthogonal to the indicators up to the grid points
  have horth (j : Fin (n + 1)) : ⟪v, e j⟫ = 0 := by
    rw [real_inner_comm, hv, inner_sub_right, hh.inner_toLp, hle, inner_gridStep hτ hT j.is_le,
      sum_slope_mul, h0, sub_zero, sub_self]
  -- hence its Wiener integral is independent of the values at the grid points
  refine IndepFun.congr ?_ (hB.wienerIntegral_sub_gridStep_ae_eq hh.memLp hτ hT _) hX
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right
    ((hB.isIsonormal_wienerIntegral T).indep_blockSigma (S := {v}) (T := range e) ?_)
    ((MeasurableSpace.comap_process_pi _).trans_le (iSup_le fun j ↦ ?_))) ?_
  · rintro _ rfl _ ⟨j, rfl⟩
    exact horth j
  · exact (measurable_blockSigma_of_mem (Z := fun f ↦ ⇑(hB.wienerIntegral T f))
      (mem_range_self j)).comap_le
  · exact (measurable_blockSigma_of_mem (Z := fun f ↦ ⇑(hB.wienerIntegral T f))
      (mem_singleton v)).comap_le

/-- For a Cameron–Martin shift `h` with velocity `u` on `[0, T]` and a nondecreasing grid `τ` in
`[0, T]`, the difference of `∫₀ᵀ u dB` and its approximation on the grid is centred Gaussian with
variance `∫₀ᵀ u² - ∑ₖ (h (τ (k + 1)) - h (τ k))² / (τ (k + 1) - τ k)`. -/
theorem hasLaw_wienerIntegral_sub_grid (hB : IsPreBrownianReal B P)
    (hh : IsCameronMartinShift T h u) (hτ : MonotoneOn τ (Iic n)) (hT : τ n ≤ T) :
    HasLaw (fun ω ↦ hB.wienerIntegral T (hh.memLp.toLp u) ω - ∑ k ∈ Finset.range n,
        (h (τ (k + 1)) - h (τ k)) / ((τ (k + 1) : ℝ) - τ k) * (B (τ (k + 1)) ω - B (τ k) ω))
      (gaussianReal 0 (∫ s, u s ^ 2 ∂timeMeasure T - ∑ k ∈ Finset.range n,
        (h (τ (k + 1)) - h (τ k)) ^ 2 / ((τ (k + 1) : ℝ) - τ k)).toNNReal) P := by
  have hn : ‖hh.memLp.toLp u - gridStep T τ
      (fun k ↦ (h (τ (k + 1)) - h (τ k)) / ((τ (k + 1) : ℝ) - τ k)) n‖ ^ 2 =
      ∫ s, u s ^ 2 ∂timeMeasure T - ∑ k ∈ Finset.range n,
        (h (τ (k + 1)) - h (τ k)) ^ 2 / ((τ (k + 1) : ℝ) - τ k) := by
    rw [norm_sub_sq_real, inner_toLp_gridStep hh hτ hT, gridStep_slope_eq hh hτ hT,
      norm_gridAverageLp_toLp_sq_eq_sum_range hh hτ hT,
      L2.norm_sq_eq_integral_sq_of_ae_eq hh.memLp.coeFn_toLp]
    ring
  have h1 := (hB.hasLaw_wienerIntegral T _).congr
    (hB.wienerIntegral_sub_gridStep_ae_eq hh.memLp hτ hT
      fun k ↦ (h (τ (k + 1)) - h (τ k)) / ((τ (k + 1) : ℝ) - τ k)).symm
  rwa [← norm_toNNReal, ← Real.toNNReal_pow (norm_nonneg _), hn] at h1

/-- **Conditional expectation of the Cameron–Martin density given a grid.** Let `h` be a
Cameron–Martin shift with velocity `u` on `[0, T]`, and let `τ` be a nondecreasing grid in `[0, T]`
with `h (τ 0) = 0`, for example a grid that starts at `0`. If `B` is measurable at each grid point,
the conditional expectation of `exp (∫₀ᵀ u dB - ½ ∫₀ᵀ u²)` given the values of `B` at the grid
points is the density of the grid. -/
theorem condExp_exp_wienerIntegral_ae_eq_gridExponential (hB : IsPreBrownianReal B P)
    (hBm : ∀ j ≤ n, Measurable (B (τ j))) (hh : IsCameronMartinShift T h u)
    (hτ : MonotoneOn τ (Iic n)) (h0 : h (τ 0) = 0) (hT : τ n ≤ T) :
    P[fun ω ↦ exp (hB.wienerIntegral T (hh.memLp.toLp u) ω - (∫ s, u s ^ 2 ∂timeMeasure T) / 2) |
      MeasurableSpace.comap (fun ω (j : Fin (n + 1)) ↦ B (τ j) ω) inferInstance] =ᵐ[P]
      gridExponential τ (fun k _ ↦ (h (τ (k + 1)) - h (τ k)) / ((τ (k + 1) : ℝ) - τ k)) B n := by
  rw [← wickExp_toLp (fun f : Lp ℝ 2 (timeMeasure T) ↦ ⇑(hB.wienerIntegral T f)) hh.memLp]
  have hm : Measurable fun ω (j : Fin (n + 1)) ↦ B (τ j) ω :=
    measurable_pi_iff.2 fun j ↦ hBm j j.is_le
  refine ((hB.isIsonormal_wienerIntegral T).condExp_wickExp_of_indep hm.comap_le ?_
    ((IndepFun_iff_Indep _ _ _).1
      ((hB.indepFun_wienerIntegral_sub_grid hh hτ h0 hT).congr
        (hB.wienerIntegral_sub_gridStep_ae_eq hh.memLp hτ hT _).symm .rfl))).trans
          (hB.wickExp_gridStep_ae_eq hτ hT _)
  exact ⟨_, (measurable_comap_sum_mul_sub (fun k ↦ B (τ k)) _ n).stronglyMeasurable,
    hB.wienerIntegral_gridStep_ae_eq hτ hT _⟩

/-- **The mean square error of a grid.** For a Cameron–Martin shift `h` with velocity `u` on
`[0, T]` and a nondecreasing grid `τ` in `[0, T]`, the mean square distance of the Cameron–Martin
density `exp (∫₀ᵀ u dB - ½ ∫₀ᵀ u²)` and the density of the grid is
`exp (∫₀ᵀ u²) - exp (∑ₖ (h (τ (k + 1)) - h (τ k))² / (τ (k + 1) - τ k))`. -/
theorem integral_exp_wienerIntegral_sub_gridExponential_sq (hB : IsPreBrownianReal B P)
    (hh : IsCameronMartinShift T h u) (hτ : MonotoneOn τ (Iic n)) (hT : τ n ≤ T) :
    ∫ ω, (exp (hB.wienerIntegral T (hh.memLp.toLp u) ω - (∫ s, u s ^ 2 ∂timeMeasure T) / 2) -
        gridExponential τ
          (fun k _ ↦ (h (τ (k + 1)) - h (τ k)) / ((τ (k + 1) : ℝ) - τ k)) B n ω) ^ 2 ∂P =
      exp (∫ s, u s ^ 2 ∂timeMeasure T) - exp (∑ k ∈ Finset.range n,
        (h (τ (k + 1)) - h (τ k)) ^ 2 / ((τ (k + 1) : ℝ) - τ k)) := by
  have h1 := (hB.isIsonormal_wienerIntegral T).integral_wickExp_sub_sq (hh.memLp.toLp u)
    (gridStep T τ (fun k ↦ (h (τ (k + 1)) - h (τ k)) / ((τ (k + 1) : ℝ) - τ k)) n)
  rw [inner_toLp_gridStep hh hτ hT, congrArg norm (gridStep_slope_eq hh hτ hT),
    norm_gridAverageLp_toLp_sq_eq_sum_range hh hτ hT,
    L2.norm_sq_eq_integral_sq_of_ae_eq hh.memLp.coeFn_toLp, wickExp_toLp _ hh.memLp] at h1
  refine (integral_congr_ae ?_).trans (h1.trans (by ring))
  filter_upwards [hB.wickExp_gridStep_ae_eq hτ hT _] with ω hω
  rw [hω]

/-- **The densities of nested grids are consistent.** Let `τ` and `σ` be nondecreasing grids such
that every point of `τ` is a point of `σ`, and let `h` be any function with `h (τ 0) = h (σ 0)`. If
`B` is measurable at each point of `τ`, the conditional expectation of the density of `σ` given the
values of `B` at the points of `τ` is the density of `τ`. -/
theorem condExp_gridExponential_ae_eq (hB : IsPreBrownianReal B P) {σ : ℕ → ℝ≥0} {m : ℕ}
    (hBm : ∀ j ≤ n, Measurable (B (τ j))) (hτ : MonotoneOn τ (Iic n))
    (hσ : MonotoneOn σ (Iic m)) (hs : τ '' Iic n ⊆ σ '' Iic m) (h0 : h (τ 0) = h (σ 0)) :
    P[gridExponential σ (fun k _ ↦ (h (σ (k + 1)) - h (σ k)) / ((σ (k + 1) : ℝ) - σ k)) B m |
      MeasurableSpace.comap (fun ω (j : Fin (n + 1)) ↦ B (τ j) ω) inferInstance] =ᵐ[P]
      gridExponential τ (fun k _ ↦ (h (τ (k + 1)) - h (τ k)) / ((τ (k + 1) : ℝ) - τ k)) B n := by
  -- a Cameron–Martin shift with the increments of `h` at the points of `σ`
  set f := gridStep (σ m) σ (fun k ↦ (h (σ (k + 1)) - h (σ k)) / ((σ (k + 1) : ℝ) - σ k)) m
  have hf := isCameronMartinShift_gridStep (T := σ m) σ
    (fun k ↦ (h (σ (k + 1)) - h (σ k)) / ((σ (k + 1) : ℝ) - σ k)) m
  have hk {j : ℕ} (hj : j ≤ n) : ∫ s, f s ∂timeMeasure (τ j) = h (τ j) - h (σ 0) := by
    obtain ⟨i, hi, hij⟩ := hs (mem_image_of_mem τ hj)
    rw [← hij, ← sum_slope_mul σ h i, ← inner_gridStep hσ le_rfl hi,
      inner_indicatorConstLp_Iic_timeMeasure, min_eq_left (hσ hi (mem_Iic.2 le_rfl) hi)]
  have hT : τ n ≤ σ m := by
    obtain ⟨i, hi, hij⟩ := hs (mem_image_of_mem τ (mem_Iic.2 le_rfl))
    exact hij ▸ hσ hi (mem_Iic.2 le_rfl) hi
  -- its density on `[0, σ m]` is the density of `σ`
  have hD := hB.wickExp_gridStep_ae_eq hσ le_rfl
    fun k ↦ (h (σ (k + 1)) - h (σ k)) / ((σ (k + 1) : ℝ) - σ k)
  rw [← Lp.toLp_coeFn (gridStep _ _ _ _) hf.memLp, wickExp_toLp _ hf.memLp] at hD
  refine (condExp_congr_ae hD.symm).trans
    ((hB.condExp_exp_wienerIntegral_ae_eq_gridExponential hBm hf hτ
      ((hk n.zero_le).trans (sub_eq_zero.2 h0)) hT).trans (.of_forall fun ω ↦ ?_))
  refine gridExponential_congr (fun _ _ ↦ rfl) (fun k hkn ↦ ?_) fun _ _ ↦ rfl
  rw [hk hkn, hk hkn.le, sub_sub_sub_cancel_right]

/-- **The martingale of dyadic densities.** For every function `h` and a Brownian motion that is
measurable at each time, the densities of the dyadic grids `k T / 2 ^ n` of `[0, T]` form a
martingale for the filtration generated by the values at the dyadic times. -/
theorem martingale_gridExponential_dyadic (hB : IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (h : ℝ≥0 → ℝ) (T : ℝ≥0) :
    Martingale (fun n ↦ gridExponential (fun k ↦ k * (T / 2 ^ n)) (fun k _ ↦
        (h (↑(k + 1) * (T / 2 ^ n)) - h (k * (T / 2 ^ n))) / (T / 2 ^ n)) B (2 ^ n))
      (Filtration.dyadicNatural B hBm T) P := by
  have hℱ (n : ℕ) : Filtration.dyadicNatural B hBm T n = MeasurableSpace.comap
      (fun ω (j : Fin (2 ^ n + 1)) ↦ B (j * (T / 2 ^ n)) ω) inferInstance := by
    rw [Filtration.dyadicNatural_apply]
    simp only [dyadicTime_def]
  simp only [gridExponential_dyadic_eq]
  refine ⟨fun n ↦ ?_, fun {m n} hmn ↦ ?_⟩
  · rw [hℱ]
    simp only [funext (gridExponential_def _ _ B _), Finset.sum_sub_distrib]
    exact (measurable_exp.comp ((measurable_comap_sum_mul_sub (fun k ↦ B (k * (T / 2 ^ n))) _
      (2 ^ n)).sub_const _)).stronglyMeasurable
  · rw [hℱ]
    refine hB.condExp_gridExponential_ae_eq (fun _ _ ↦ hBm _) ((monotone_dyadic T m).monotoneOn _)
      ((monotone_dyadic T n).monotoneOn _) ?_ (by simp)
    simpa only [range_dyadicTime] using monotone_range_dyadicTime T hmn

/-- **Almost sure convergence of the dyadic densities.** Let `h` be a Cameron–Martin shift with
velocity `u` on `[0, T]`. The densities of the dyadic grids `k T / 2 ^ n` of `[0, T]` tend almost
surely to the Cameron–Martin density `exp (∫₀ᵀ u dB - ½ ∫₀ᵀ u²)`. -/
theorem ae_tendsto_gridExponential_dyadic (hB : IsPreBrownianReal B P)
    (hh : IsCameronMartinShift T h u) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ gridExponential (fun k ↦ k * (T / 2 ^ n)) (fun k _ ↦
        (h (↑(k + 1) * (T / 2 ^ n)) - h (k * (T / 2 ^ n))) / (T / 2 ^ n)) B (2 ^ n) ω) atTop
      (𝓝 (exp (hB.wienerIntegral T (hh.memLp.toLp u) ω - (∫ s, u s ^ 2 ∂timeMeasure T) / 2))) := by
  have hproj (n : ℕ) := isStarProjection_iff_eq_starProjection_range.1
    (isStarProjection_gridAverageLp (T := T) (dyadicTime_monotone T n))
  choose hK hP using hproj
  have hlim := (tendsto_gridAverageLp_dyadicTime (hh.memLp.toLp u)).congr fun n ↦
    DFunLike.congr_fun (hP n) (hh.memLp.toLp u)
  filter_upwards [(hB.isIsonormal_wienerIntegral T).ae_tendsto_wickExp_starProjection
      (monotone_range_gridAverageLp_dyadicTime T) hlim,
    ae_all_iff.2 (hB.wickExp_gridAverageLp_dyadic_ae_eq hh)] with ω hω he
  rw [wickExp_toLp _ hh.memLp] at hω
  refine hω.congr fun n ↦ ?_
  rw [← hP n, he n]

/-- **Convergence of the dyadic densities in `Lᵖ`.** Let `h` be a Cameron–Martin shift with velocity
`u` on `[0, T]`. For every `p < ∞` the densities of the dyadic grids `k T / 2 ^ n` of `[0, T]` tend
in `Lᵖ` to the Cameron–Martin density `exp (∫₀ᵀ u dB - ½ ∫₀ᵀ u²)`. -/
theorem tendsto_eLpNorm_gridExponential_dyadic_sub (hB : IsPreBrownianReal B P)
    (hh : IsCameronMartinShift T h u) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ gridExponential (fun k ↦ k * (T / 2 ^ n)) (fun k _ ↦
        (h (↑(k + 1) * (T / 2 ^ n)) - h (k * (T / 2 ^ n))) / (T / 2 ^ n)) B (2 ^ n) ω -
      exp (hB.wienerIntegral T (hh.memLp.toLp u) ω - (∫ s, u s ^ 2 ∂timeMeasure T) / 2)) p P)
      atTop (𝓝 0) := by
  refine ((hB.isIsonormal_wienerIntegral T).tendsto_eLpNorm_wickExp_sub
    (tendsto_gridAverageLp_dyadicTime (hh.memLp.toLp u)) hp).congr fun n ↦ eLpNorm_congr_ae ?_
  rw [wickExp_toLp _ hh.memLp]
  filter_upwards [hB.wickExp_gridAverageLp_dyadic_ae_eq hh n] with ω hω
  rw [Pi.sub_apply, hω]

end ProbabilityTheory.IsPreBrownianReal
