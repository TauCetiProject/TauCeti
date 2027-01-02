/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.CellAverage
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Cell averages in `L²`

Let `s i` be finitely many pairwise disjoint cells of finite measure. The operator
`TauCeti.cellAverageLp` replaces a function on each cell by its average, and by zero outside the
cells. On `L²(μ; E)`, for a Hilbert space `E`, it is an orthogonal projection. By
`TauCeti.mem_range_cellAverageLp_iff` it projects to the functions that are constant on each cell
and zero outside the cells.

## Main results

* `TauCeti.norm_cellAverageLp_sq`: the squared norm of the average of `f` is
  `∑ i, μ (s i) ‖⨍_{s i} f‖²`, for values in any Banach space.
* `TauCeti.inner_cellAverageLp_left`: the inner product of the average of `f` with `g` is
  `∑ i, μ (s i) ⟪⨍_{s i} f, ⨍_{s i} g⟫`.
* `TauCeti.isStarProjection_cellAverageLp`: the average is an orthogonal projection.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {α ι E 𝕜 : Type*} [MeasurableSpace α] [Fintype ι] {s : ι → Set α} {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **The norm of the cell average.** For pairwise disjoint cells, the squared `L²` norm of the cell
average of `f` is the sum over the cells of the measure of the cell times the squared norm of the
average. -/
theorem norm_cellAverageLp_sq [NormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    (hs : ∀ i, MeasurableSet (s i)) (hμs : ∀ i, μ (s i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint s)) (f : Lp E 2 μ) :
    ‖cellAverageLp 𝕜 2 μ hs hμs f‖ ^ 2 = ∑ i, μ.real (s i) * ‖⨍ x in s i, f x ∂μ‖ ^ 2 := by
  rw [cellAverageLp_apply, norm_sum_indicatorConstLp (by norm_num) (by norm_num) hs hμs hd]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)

variable [RCLike 𝕜] [InnerProductSpace 𝕜 E]

/-- The inner product of the cell average of `f` with `g` is the sum over the cells of the measure
of the cell times the inner product of the averages of `f` and `g`. The cells need not be disjoint.
-/
theorem inner_cellAverageLp_left (hs : ∀ i, MeasurableSet (s i)) (hμs : ∀ i, μ (s i) ≠ ∞)
    (f g : Lp E 2 μ) :
    ⟪cellAverageLp 𝕜 2 μ hs hμs f, g⟫_𝕜 =
      ∑ i, μ.real (s i) • ⟪⨍ x in s i, f x ∂μ, ⨍ x in s i, g x ∂μ⟫_𝕜 := by
  rw [cellAverageLp_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [L2.inner_indicatorConstLp_eq_inner_setIntegral, ← measure_smul_setAverage _ (hμs i),
    inner_smul_right_eq_smul]

/-- The cell averaging operator is self-adjoint on `L²`. The cells need not be disjoint. -/
theorem isSelfAdjoint_cellAverageLp (hs : ∀ i, MeasurableSet (s i)) (hμs : ∀ i, μ (s i) ≠ ∞) :
    IsSelfAdjoint (cellAverageLp 𝕜 2 μ hs hμs : Lp E 2 μ →L[𝕜] Lp E 2 μ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  rw [ContinuousLinearMap.coe_coe, inner_cellAverageLp_left, ← inner_conj_symm,
    inner_cellAverageLp_left, map_sum]
  simp [RCLike.real_smul_eq_coe_mul]

/-- **The cell averaging operator is an orthogonal projection** of `L²`, for pairwise disjoint
cells. -/
theorem isStarProjection_cellAverageLp (hs : ∀ i, MeasurableSet (s i)) (hμs : ∀ i, μ (s i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint s)) :
    IsStarProjection (cellAverageLp 𝕜 2 μ hs hμs : Lp E 2 μ →L[𝕜] Lp E 2 μ) :=
  ⟨isIdempotentElem_cellAverageLp hd, isSelfAdjoint_cellAverageLp hs hμs⟩

end TauCeti
