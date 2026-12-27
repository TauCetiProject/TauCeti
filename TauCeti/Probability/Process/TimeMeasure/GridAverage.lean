/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.CellAverage
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Probability.Process.TimeMeasure
public import TauCeti.Topology.Instances.Real.DyadicGrid
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Integral.L2NormSq
import TauCeti.MeasureTheory.Function.Lp.CellAverage.L2
import TauCeti.MeasureTheory.Function.Lp.CellAverage.Refinement
import TauCeti.Order.Interval.Set.Subdivision
import TauCeti.Order.Interval.Set.Subdivision.Refinement
import TauCeti.Order.Interval.Set.UnorderedInterval

/-!
# Averages over the cells of a time grid

For a finite grid `τ 0 ≤ ⋯ ≤ τ N` of times, the grid average of `u ∈ L²(0, T)` is the step function
that is equal on each cell `(τ k, τ (k + 1)]` to the average of `u` over the cell, and zero outside
the cells. If the grid lies in `[0, T]` and `h t = ∫₀ᵗ u`, its value on the cell is the difference
quotient `(h (τ (k + 1)) - h (τ k)) / (τ (k + 1) - τ k)`. This is how a Cameron–Martin path `h` is
approximated by polygonal paths: the grid average is the derivative of the polygonal path through
the points `(τ k, h (τ k))`. No pointwise derivative of `h` is used.

## Main definitions

* `TauCeti.Probability.gridAverageLp T τ`: the grid average, as a continuous linear operator on
  `L²(0, T)`.

## Main results

* `TauCeti.Probability.gridAverageLp_apply_eq_div`: for a grid in `[0, T]` the value of the grid
  average on each cell is `(∫ u) / (τ (k + 1) - τ k)`, with the integral over the cell.
* `TauCeti.Probability.isStarProjection_gridAverageLp`: the grid average is an orthogonal
  projection.
* `TauCeti.Probability.mem_range_gridAverageLp_iff`: it projects to the functions that are constant
  on each cell and zero outside the cells.
* `TauCeti.Probability.norm_gridAverageLp_sq`: for a grid in `[0, T]` its energy is
  `∑ₖ (∫ u)² / (τ (k + 1) - τ k)`, with the integral over the cell `(τ k, τ (k + 1)]`.
* `TauCeti.Probability.norm_gridAverageLp_le_of_range_subset`: the energy increases when points are
  added to the grid.
* `TauCeti.Probability.tendsto_gridAverageLp_dyadicTime`: along the dyadic grids of `[0, T]` the
  grid averages of `u` tend to `u` in `L²(0, T)`.
* `TauCeti.Probability.tendsto_sum_sq_integral_div_dyadicTime`: the energies along the dyadic grids
  tend to `∫₀ᵀ u²`.

## References

* P. Mörters and Y. Peres, *Brownian Motion*, Cambridge University Press, 2010, Section 1.4.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace TauCeti.Probability

variable {N M : ℕ} {T : ℝ≥0} {τ : Fin (N + 1) → ℝ≥0} {σ : Fin (M + 1) → ℝ≥0}

variable (T τ) in
/-- **The grid average.** For a monotone grid `τ`, the operator on `L²(0, T)` that replaces a
function on each cell `(τ k, τ (k + 1)]` by its average over the cell, and by zero outside the
cells. -/
def gridAverageLp : Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 (timeMeasure T) :=
  cellAverageLp ℝ 2 (timeMeasure T) (s := fun k : Fin N ↦ Ioc (τ k.castSucc) (τ k.succ))
    (fun _ ↦ measurableSet_Ioc) fun _ ↦ measure_ne_top _ _

/-- The grid average is the averaging operator over the cells `(τ k, τ (k + 1)]`. -/
theorem gridAverageLp_def (T : ℝ≥0) (τ : Fin (N + 1) → ℝ≥0) :
    gridAverageLp T τ =
      cellAverageLp ℝ 2 (timeMeasure T) (s := fun k : Fin N ↦ Ioc (τ k.castSucc) (τ k.succ))
        (fun _ ↦ measurableSet_Ioc) fun _ ↦ measure_ne_top _ _ := (rfl)

/-- The grid average is the sum over the cells of the average times the indicator of the cell. -/
theorem gridAverageLp_apply (u : Lp ℝ 2 (timeMeasure T)) :
    gridAverageLp T τ u = ∑ k : Fin N, indicatorConstLp 2
      (measurableSet_Ioc (a := τ k.castSucc) (b := τ k.succ)) (measure_ne_top _ _)
      (⨍ t in Ioc (τ k.castSucc) (τ k.succ), u t ∂timeMeasure T) :=
  cellAverageLp_apply _ _ u

/-- A cell of a monotone grid in `[0, T]` has measure `τ (k + 1) - τ k`. -/
private theorem measureReal_timeMeasure_cell (hτ : Monotone τ) (hT : τ (Fin.last N) ≤ T)
    (k : Fin N) :
    (timeMeasure T).real (Ioc (τ k.castSucc) (τ k.succ)) = τ k.succ - τ k.castSucc := by
  rw [measureReal_def, toReal_timeMeasure_Ioc_of_le T (hτ k.castSucc_le_succ),
    min_eq_left ((hτ (Fin.le_last _)).trans hT), min_eq_left ((hτ (Fin.le_last _)).trans hT)]

/-- **The grid average by difference quotients.** For a monotone grid in `[0, T]`, the value of the
grid average of `u` on the cell `(τ k, τ (k + 1)]` is `(∫ u) / (τ (k + 1) - τ k)`, with the integral
over the cell. -/
theorem gridAverageLp_apply_eq_div (hτ : Monotone τ) (hT : τ (Fin.last N) ≤ T)
    (u : Lp ℝ 2 (timeMeasure T)) :
    gridAverageLp T τ u = ∑ k : Fin N, indicatorConstLp 2
      (measurableSet_Ioc (a := τ k.castSucc) (b := τ k.succ)) (measure_ne_top _ _)
      ((∫ t in Ioc (τ k.castSucc) (τ k.succ), u t ∂timeMeasure T) /
        ((τ k.succ : ℝ) - τ k.castSucc)) := by
  rw [gridAverageLp_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [setAverage_eq, measureReal_timeMeasure_cell hτ hT, smul_eq_mul, inv_mul_eq_div]

/-- **The grid step functions.** For a monotone grid, the range of the grid average consists of the
functions that are constant on each cell `(τ k, τ (k + 1)]` and zero outside the cells. -/
theorem mem_range_gridAverageLp_iff (hτ : Monotone τ) (f : Lp ℝ 2 (timeMeasure T)) :
    f ∈ (gridAverageLp T τ).range ↔ ∃ c : Fin N → ℝ, f = ∑ k, indicatorConstLp 2
      (measurableSet_Ioc (a := τ k.castSucc) (b := τ k.succ)) (measure_ne_top _ _) (c k) :=
  mem_range_cellAverageLp_iff hτ.pairwise_disjoint_on_Ioc_castSucc_succ f

/-- **The grid average is an orthogonal projection** of `L²(0, T)`, for a monotone grid. -/
theorem isStarProjection_gridAverageLp (hτ : Monotone τ) : IsStarProjection (gridAverageLp T τ) :=
  isStarProjection_cellAverageLp _ _ hτ.pairwise_disjoint_on_Ioc_castSucc_succ

/-- **The energy of the grid average.** For a monotone grid in `[0, T]`, the squared norm of the
grid average of `u` is the sum over the cells of `(∫ u)² / (τ (k + 1) - τ k)`, with the integral
over the cell. Cells of length zero contribute zero. -/
theorem norm_gridAverageLp_sq (hτ : Monotone τ) (hT : τ (Fin.last N) ≤ T)
    (u : Lp ℝ 2 (timeMeasure T)) :
    ‖gridAverageLp T τ u‖ ^ 2 = ∑ k : Fin N,
      (∫ t in Ioc (τ k.castSucc) (τ k.succ), u t ∂timeMeasure T) ^ 2 /
        ((τ k.succ : ℝ) - τ k.castSucc) := by
  rw [gridAverageLp, norm_cellAverageLp_sq _ _ hτ.pairwise_disjoint_on_Ioc_castSucc_succ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [setAverage_eq, measureReal_timeMeasure_cell hτ hT, norm_smul, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]
  rcases eq_or_ne ((τ k.succ : ℝ) - τ k.castSucc) 0 with h0 | h0
  · simp [h0]
  · field_simp

/-- If every point of the grid `τ` is a point of the monotone grid `σ`, then every grid average for
`τ` is a grid average for `σ`. -/
theorem range_gridAverageLp_le_of_range_subset (hσ : Monotone σ) (h : range τ ⊆ range σ) :
    (gridAverageLp T τ).range ≤ (gridAverageLp T σ).range :=
  range_cellAverageLp_le_of_refines _ _ _ _ hσ.pairwise_disjoint_on_Ioc_castSucc_succ
    (hσ.exists_Ioc_castSucc_succ_eq_biUnion h)

/-- **The energy increases under refinement.** If every point of the monotone grid `τ` is a point of
the monotone grid `σ`, then the grid average for `τ` has at most the norm of that for `σ`. -/
theorem norm_gridAverageLp_le_of_range_subset (hτ : Monotone τ) (hσ : Monotone σ)
    (h : range τ ⊆ range σ) (u : Lp ℝ 2 (timeMeasure T)) :
    ‖gridAverageLp T τ u‖ ≤ ‖gridAverageLp T σ u‖ :=
  norm_cellAverageLp_le_of_refines _ _ hτ.pairwise_disjoint_on_Ioc_castSucc_succ _ _
    hσ.pairwise_disjoint_on_Ioc_castSucc_succ (hσ.exists_Ioc_castSucc_succ_eq_biUnion h) u

/-- For a monotone grid that starts at zero, the indicator of the times up to a grid point is a grid
average. -/
theorem indicatorConstLp_Iic_mem_range_gridAverageLp (hτ : Monotone τ) (h0 : τ 0 = 0)
    (k : Fin (N + 1)) :
    indicatorConstLp 2 (measurableSet_Iic (a := τ k)) (measure_ne_top (timeMeasure T) _) (1 : ℝ) ∈
      (gridAverageLp T τ).range := by
  induction k using Fin.induction with
  | zero =>
    have hz : indicatorConstLp 2 (measurableSet_Iic (a := τ 0)) (measure_ne_top (timeMeasure T) _)
        (1 : ℝ) = 0 := by
      simp [indicatorConstLp_eq_zero_iff, h0]
    exact hz ▸ Submodule.zero_mem _
  | succ k ih =>
    have hc : indicatorConstLp 2 (measurableSet_Ioc (a := τ k.castSucc) (b := τ k.succ))
        (measure_ne_top (timeMeasure T) _) (1 : ℝ) ∈ (gridAverageLp T τ).range :=
      ⟨_, cellAverageLp_indicatorConstLp hτ.pairwise_disjoint_on_Ioc_castSucc_succ k 1⟩
    have h := indicatorConstLp_disjoint_union (p := 2) (μ := timeMeasure T)
      (measurableSet_Iic (a := τ k.castSucc))
      (measurableSet_Ioc (a := τ k.castSucc) (b := τ k.succ)) (measure_ne_top _ _)
      (measure_ne_top _ _) (Iic_disjoint_Ioc le_rfl) (1 : ℝ)
    simp_rw [Iic_union_Ioc_eq_Iic (hτ k.castSucc_le_succ)] at h
    rw [h]
    exact Submodule.add_mem _ ih hc

/-- **Convergence of the dyadic averages.** The averages of `u ∈ L²(0, T)` over the cells of the
dyadic grids of `[0, T]` tend to `u` in `L²(0, T)`. -/
theorem tendsto_gridAverageLp_dyadicTime (u : Lp ℝ 2 (timeMeasure T)) :
    Tendsto (fun n ↦ gridAverageLp T (dyadicTime T n) u) atTop (𝓝 u) := by
  have hproj (n : ℕ) := isStarProjection_iff_eq_starProjection_range.1
    (isStarProjection_gridAverageLp (T := T) (dyadicTime_monotone T n))
  choose hK hP using hproj
  have hmono : Monotone fun n ↦ (gridAverageLp T (dyadicTime T n)).range := fun m n hmn ↦
    range_gridAverageLp_le_of_range_subset (dyadicTime_monotone T n)
      (monotone_range_dyadicTime T hmn)
  set V := (⨆ n, (gridAverageLp T (dyadicTime T n)).range).topologicalClosure
  -- The indicator of `(-∞, a]` depends continuously on `a`, and for dyadic `a` it is in `V`.
  have hcont : Continuous fun a : ℝ≥0 ↦ indicatorConstLp 2 (measurableSet_Iic (a := a))
      (measure_ne_top (timeMeasure T) _) (1 : ℝ) := by
    refine continuous_indicatorConstLp_set (by norm_num) fun x ↦ ?_
    simp_rw [Iic_symmDiff_Iic, uIoc_comm _ x, timeMeasure_uIoc]
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have hc : Continuous fun y : ℝ≥0 ↦ |((min x T : ℝ≥0) : ℝ) - (min y T : ℝ≥0)| := by fun_prop
    simpa using hc.tendsto x
  have hmem (a : ℝ≥0) : indicatorConstLp 2 (measurableSet_Iic (a := a))
      (measure_ne_top (timeMeasure T) _) (1 : ℝ) ∈ V := by
    rw [← indicatorConstLp_Iic_min_timeMeasure]
    refine mem_closure_iff.2 fun O hO ha ↦ ?_
    obtain ⟨n, k, hk⟩ := exists_dyadicTime_mem_open (min_le_right a T) (hO.preimage hcont) ha
    exact ⟨_, hk, Submodule.mem_iSup_of_mem n (indicatorConstLp_Iic_mem_range_gridAverageLp
      (dyadicTime_monotone T n) (dyadicTime_zero T n) k)⟩
  have hdense : ⊤ ≤ V := by
    rw [← topologicalClosure_span_indicatorConstLp_Iic_eq_top (μ := timeMeasure T)
      fun _ ↦ measure_ne_top _ _]
    exact Submodule.topologicalClosure_minimal _
      (Submodule.span_le.2 (range_subset_iff.2 hmem)) (Submodule.isClosed_topologicalClosure _)
  have h := Submodule.starProjection_tendsto_self _ hmono u hdense
  exact h.congr fun n ↦ (DFunLike.congr_fun (hP n) u).symm

/-- The norms of the averages of `u ∈ L²(0, T)` over the cells of the dyadic grids of `[0, T]`
increase with the level of the grid. -/
theorem monotone_norm_gridAverageLp_dyadicTime (u : Lp ℝ 2 (timeMeasure T)) :
    Monotone fun n ↦ ‖gridAverageLp T (dyadicTime T n) u‖ := fun m n hmn ↦
  norm_gridAverageLp_le_of_range_subset (dyadicTime_monotone T m) (dyadicTime_monotone T n)
    (monotone_range_dyadicTime T hmn) u

/-- **Convergence of the dyadic energies.** For `u ∈ L²(0, T)` the sums over the cells of the dyadic
grids of `[0, T]` of `(∫ u)² / (T / 2ⁿ)`, with the integral over the cell, tend to `∫₀ᵀ u²`. -/
theorem tendsto_sum_sq_integral_div_dyadicTime {u : ℝ≥0 → ℝ} (hu : MemLp u 2 (timeMeasure T)) :
    Tendsto (fun n ↦ ∑ k : Fin (2 ^ n),
      (∫ t in Ioc (dyadicTime T n k.castSucc) (dyadicTime T n k.succ), u t ∂timeMeasure T) ^ 2 /
        (T / 2 ^ n)) atTop (𝓝 (∫ t, u t ^ 2 ∂timeMeasure T)) := by
  have h := (tendsto_gridAverageLp_dyadicTime (hu.toLp u)).norm.pow 2
  rw [L2.norm_sq_eq_integral_sq_of_ae_eq hu.coeFn_toLp] at h
  refine h.congr fun n ↦ ?_
  rw [norm_gridAverageLp_sq (dyadicTime_monotone T n) (dyadicTime_le T n _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [setIntegral_congr_ae measurableSet_Ioc (hu.coeFn_toLp.mono fun t ht _ ↦ ht),
    ← NNReal.coe_sub (dyadicTime_monotone T n k.castSucc_le_succ), dyadicTime_succ_sub_castSucc]
  simp

end TauCeti.Probability
