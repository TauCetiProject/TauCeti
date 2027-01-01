/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.OneDimensional.Basic
public import TauCeti.NumericalAnalysis.ConservationLaws.Grid.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalAverage
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Analysis.BoundedVariation.OneDimensional.Comparison
import TauCeti.Analysis.BoundedVariation.Poincare
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Covering.MovingBall
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Measure.Haar.SmulAdd
import TauCeti.MeasureTheory.Measure.IntegerSlabs
import TauCeti.NumericalAnalysis.ConservationLaws.Grid.Variation
import TauCeti.Order.Interval.Set.RealGrid

/-!
# Cell averages and piecewise constant reconstructions

For a mesh width `Δx > 0` the real line is cut into the cells `[j Δx, (j + 1) Δx)` with
`j : ℤ`. A finite volume scheme starts from the cell averages `TauCeti.cellAverage Δx u₀ j` of a
datum `u₀ : ℝ → E` and represents a grid function `v : ℤ → E` by its piecewise constant
reconstruction `TauCeti.finiteVolumeReconstruction Δx v`, with value `v j` on cell `j`.
For locally integrable `u : ℝ → ℝ`, `TauCeti.essVar u` is the total variation of its
distributional derivative on the whole line, possibly infinite.

For locally integrable real-valued data, cell averages do not increase the variation.
Since averaging recovers the grid values of a reconstruction, its essential variation is at
least the grid variation. The reverse bound follows from monotonicity of the cell index.
The averages are the integrals over `s ∈ (0, 1]` of the samples `u₀ (j Δx + s Δx)`, and for
almost every `s` all these samples are Lebesgue values of `u₀`, so their grid variation is at
most the essential variation. Finally the Poincaré inequality on each cell bounds the `L¹` distance
of `u₀` to the reconstruction of its cell averages by `Δx` times the essential variation.

## Main definitions

* `TauCeti.cellAverage Δx u₀ j`: the average of `u₀` over `[j Δx, (j + 1) Δx]`.
* `TauCeti.finiteVolumeReconstruction Δx v`: the function with value `v j` on `[j Δx, (j + 1) Δx)`.

## Main results

* `TauCeti.measurable_natFloor_div_floor_div`, `TauCeti.locallyIntegrable_natFloor_div_floor_div`:
  a function of the time level and spatial cell is measurable and locally integrable.
* `TauCeti.cellAverage_finiteVolumeReconstruction`: the cell averages of the reconstruction of
  `v` are `v` when the values lie in a complete real normed space.
* `MeasureTheory.LocallyIntegrable.ae_tendsto_finiteVolumeReconstruction_cellAverage`: the
  reconstructions of the cell averages of a locally integrable function with values in a complete
  space converge to it almost everywhere as `Δx → 0⁺`.
* `TauCeti.essVar_finiteVolumeReconstruction`: the essential variation of the reconstruction of
  `v` is `gridTV v`.
* `TauCeti.gridTV_cellAverage_le`: the cell averages of a locally integrable `u₀` have grid
  variation at most `essVar u₀`.
* `TauCeti.lintegral_finiteVolumeReconstruction_sub_le`: the reconstruction of the cell averages
  is within `Δx essVar u₀` of `u₀` in `L¹`.

## References

* R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge University Press,
  2002, §4.1 and §6.7.
* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, §3.2 (essential variation on the line).
-/

public section

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal Topology

namespace TauCeti

variable {E : Type*} {Δx : ℝ}

/-- The piecewise constant function with value `v j` on the cell `[j Δx, (j + 1) Δx)`. -/
noncomputable def finiteVolumeReconstruction (Δx : ℝ) (v : ℤ → E) (x : ℝ) : E := v ⌊x / Δx⌋

/-- The defining formula of `finiteVolumeReconstruction`. -/
theorem finiteVolumeReconstruction_def (Δx : ℝ) (v : ℤ → E) (x : ℝ) :
    finiteVolumeReconstruction Δx v x = v ⌊x / Δx⌋ :=
  (rfl)

/-- The reconstruction takes the value `v j` on cell `j`. -/
theorem finiteVolumeReconstruction_of_mem (v : ℤ → E) {x : ℝ} {j : ℤ}
    (hx : x ∈ Ico (j * Δx) ((j + 1) * Δx)) : finiteVolumeReconstruction Δx v x = v j := by
  rw [← Real.gridCell_eq_Ico] at hx
  have hΔx := Real.pos_of_mem_gridCell hx
  rw [finiteVolumeReconstruction, (Real.mem_gridCell_iff_floor hΔx j x).1 hx]

/-- The reconstruction is measurable. -/
theorem measurable_finiteVolumeReconstruction [MeasurableSpace E] (Δx : ℝ) (v : ℤ → E) :
    Measurable (finiteVolumeReconstruction Δx v) :=
  (measurable_of_countable v).comp (measurable_id.div_const Δx).floor

/-- A grid function in time and space, evaluated at the time level `⌊t / τ⌋₊` and the cell `⌊x / h⌋`
of `(t, x)`, is measurable. -/
theorem measurable_natFloor_div_floor_div [MeasurableSpace E] (c : ℕ → ℤ → E) (τ h : ℝ) :
    Measurable fun z : ℝ × ℝ ↦ c ⌊z.1 / τ⌋₊ ⌊z.2 / h⌋ :=
  (measurable_of_countable fun z : ℕ × ℤ ↦ c z.1 z.2).comp
    ((measurable_fst.div_const _).nat_floor.prodMk (measurable_snd.div_const _).floor)

/-- A grid function in time and space, evaluated at the time level `⌊t / τ⌋₊` and the cell `⌊x / h⌋`
of `(t, x)`, is locally integrable, since it takes finitely many values on each bounded set. The
steps `τ` and `h` may be any real numbers. -/
theorem locallyIntegrable_natFloor_div_floor_div [NormedAddCommGroup E] (c : ℕ → ℤ → E) (τ h : ℝ)
    {ν : Measure (ℝ × ℝ)} [IsLocallyFiniteMeasure ν] :
    LocallyIntegrable (fun z : ℝ × ℝ ↦ c ⌊z.1 / τ⌋₊ ⌊z.2 / h⌋) ν := by
  refine locallyIntegrable_iff.2 fun K hK ↦ ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  set v : ℕ × ℤ → E := fun z ↦ c z.1 z.2
  set S := Finset.Iic ⌊R / |τ|⌋₊ ×ˢ Finset.Icc ⌊-(R / |h|)⌋ ⌊R / |h|⌋
  refine Measure.integrableOn_of_bounded (M := ∑ z ∈ S, ‖v z‖) hK.measure_lt_top.ne
    ((continuous_of_discreteTopology (f := v)).stronglyMeasurable.comp_measurable
      ((measurable_fst.div_const _).nat_floor.prodMk
        (measurable_snd.div_const _).floor)).aestronglyMeasurable
    (ae_restrict_of_forall_mem hK.measurableSet fun z hz ↦ ?_)
  have hzR := hR hz
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at hzR
  have hdiv {a c : ℝ} (ha : ‖a‖ ≤ R) : |a / c| ≤ R / |c| := by
    rw [abs_div]
    exact div_le_div_of_nonneg_right ha (abs_nonneg c)
  refine Finset.single_le_sum (f := fun z ↦ ‖v z‖) (fun _ _ ↦ norm_nonneg _)
    (a := (⌊z.1 / τ⌋₊, ⌊z.2 / h⌋)) ?_
  have h2 := abs_le.1 (hdiv (c := h) hzR.2)
  exact Finset.mem_product.2 ⟨Finset.mem_Iic.2 (Nat.floor_mono ((le_abs_self _).trans
    (hdiv hzR.1))), Finset.mem_Icc.2 ⟨Int.floor_mono h2.1, Int.floor_mono h2.2⟩⟩

/-- The reconstruction is locally integrable for every mesh width, including zero and
negative widths. -/
theorem locallyIntegrable_finiteVolumeReconstruction [NormedAddCommGroup E]
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] (Δx : ℝ) (v : ℤ → E) :
    LocallyIntegrable (finiteVolumeReconstruction Δx v) μ := by
  refine (locallyIntegrable_iff (μ := μ)).2 fun K hK ↦ ?_
  obtain ⟨a, ha⟩ := hK.bddBelow
  obtain ⟨b, hb⟩ := hK.bddAbove
  refine IntegrableOn.mono_set ?_ fun x hx ↦ show x ∈ Icc a b from ⟨ha hx, hb hx⟩
  refine Measure.integrableOn_of_bounded
    (M := ∑ j ∈ Finset.Icc ⌊min (a / Δx) (b / Δx)⌋ ⌊max (a / Δx) (b / Δx)⌋, ‖v j‖)
    measure_Icc_lt_top.ne
    ((continuous_of_discreteTopology (f := v)).stronglyMeasurable.comp_measurable
      (measurable_id.div_const Δx).floor).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun x hx ↦ ?_))
  refine Finset.single_le_sum (f := fun j ↦ ‖v j‖) (fun _ _ ↦ norm_nonneg _) ?_
  have hle : x / Δx ∈ uIcc (a / Δx) (b / Δx) := by
    rw [← Set.image_div_const_uIcc]
    exact ⟨x, Set.Icc_subset_uIcc hx, rfl⟩
  exact Finset.mem_Icc.2 ⟨Int.floor_mono hle.1, Int.floor_mono hle.2⟩

/-- The integral of a nonnegative reconstruction is the absolute mesh width times the
sum of its grid values. -/
theorem lintegral_finiteVolumeReconstruction (hΔx : Δx ≠ 0) (a : ℤ → ℝ≥0∞) :
    ∫⁻ x, finiteVolumeReconstruction Δx a x = ENNReal.ofReal |Δx| * ∑' j, a j := by
  have h := Measure.lintegral_comp_inv_smul volume (fun x : ℝ ↦ a ⌊x⌋) hΔx
  rw [lintegral_eq_tsum_intCast_of_constant_on_Ico (f := fun x ↦ a ⌊x⌋)
    (fun n t ht ↦ by simp [Int.floor_eq_on_Ico n t ht])] at h
  simpa [finiteVolumeReconstruction_def, div_eq_inv_mul] using h

/-- The integral of the extended norm of the reconstruction difference is the mesh width
times the sum of the extended norms of the grid differences, even for an infinite sum. -/
theorem lintegral_finiteVolumeReconstruction_sub [Sub E] [ENorm E]
    (hΔx : 0 < Δx) (v w : ℤ → E) :
    ∫⁻ x, ‖finiteVolumeReconstruction Δx v x - finiteVolumeReconstruction Δx w x‖ₑ =
      ENNReal.ofReal Δx * ∑' j, ‖v j - w j‖ₑ := by
  simpa only [abs_of_pos hΔx, finiteVolumeReconstruction_def] using
    lintegral_finiteVolumeReconstruction hΔx.ne' (fun j ↦ ‖v j - w j‖ₑ)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The average of `u₀` over the cell `[j Δx, (j + 1) Δx]`. -/
noncomputable def cellAverage (Δx : ℝ) (u₀ : ℝ → E) (j : ℤ) : E :=
  Δx⁻¹ • ∫ x in (j * Δx)..((j + 1) * Δx), u₀ x

/-- The defining formula of `cellAverage`. -/
theorem cellAverage_def (Δx : ℝ) (u₀ : ℝ → E) (j : ℤ) :
    cellAverage Δx u₀ j = Δx⁻¹ • ∫ x in (j * Δx)..((j + 1) * Δx), u₀ x :=
  (rfl)

/-- A cell average is the integral over `s ∈ [0, 1]` of the samples `u₀ (Δx s + j Δx)`, for a
mesh width `Δx` of either sign. -/
theorem cellAverage_eq_intervalIntegral (hΔx : Δx ≠ 0) (u₀ : ℝ → E) (j : ℤ) :
    cellAverage Δx u₀ j = ∫ s in (0 : ℝ)..1, u₀ (Δx * s + j * Δx) := by
  rw [intervalIntegral.integral_comp_mul_add _ hΔx, cellAverage_def]
  congr 2 <;> ring

/-- In a complete space, averaging a constant over a cell of nonzero width returns
that constant. -/
@[simp]
theorem cellAverage_const [CompleteSpace E] (hΔx : Δx ≠ 0) (c : E) (j : ℤ) :
    cellAverage Δx (fun _ ↦ c) j = c := by
  simp [cellAverage_eq_intervalIntegral hΔx]

/-- Cell averages preserve sums of functions integrable on the cell. -/
theorem _root_.IntervalIntegrable.cellAverage_add {u v : ℝ → E} {j : ℤ}
    (hu : IntervalIntegrable u volume (j * Δx) ((j + 1) * Δx))
    (hv : IntervalIntegrable v volume (j * Δx) ((j + 1) * Δx)) :
    cellAverage Δx (fun x ↦ u x + v x) j = cellAverage Δx u j + cellAverage Δx v j := by
  simp only [cellAverage_def, intervalIntegral.integral_add hu hv, smul_add]

/-- Cell averages preserve differences of functions integrable on the cell. -/
theorem _root_.IntervalIntegrable.cellAverage_sub {u v : ℝ → E} {j : ℤ}
    (hu : IntervalIntegrable u volume (j * Δx) ((j + 1) * Δx))
    (hv : IntervalIntegrable v volume (j * Δx) ((j + 1) * Δx)) :
    cellAverage Δx (fun x ↦ u x - v x) j = cellAverage Δx u j - cellAverage Δx v j := by
  simp only [cellAverage_def, intervalIntegral.integral_sub hu hv, smul_sub]

/-- Scalar multiplication commutes with cell averaging. -/
@[simp]
theorem cellAverage_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (Δx : ℝ) (c : 𝕜) (u : ℝ → E) (j : ℤ) :
    cellAverage Δx (fun x ↦ c • u x) j = c • cellAverage Δx u j := by
  simp only [cellAverage_def, intervalIntegral.integral_smul, smul_comm Δx⁻¹ c]

/-- Let `S` be a closed convex subset of a complete space. If the data are interval integrable
on a cell of nonzero width and lie in `S` almost everywhere, their cell average lies in `S`. -/
theorem _root_.Convex.cellAverage_mem [CompleteSpace E] {S : Set E} (hS : Convex ℝ S)
    (hSc : IsClosed S) (hΔx : Δx ≠ 0) {u₀ : ℝ → E} {j : ℤ}
    (hu₀ : IntervalIntegrable u₀ volume (j * Δx) ((j + 1) * Δx))
    (h : ∀ᵐ x ∂volume.restrict (uIoc (j * Δx) ((j + 1) * Δx)), u₀ x ∈ S) :
    cellAverage Δx u₀ j ∈ S := by
  have hlen : (j + 1) * Δx - j * Δx = Δx := by ring
  have havg := interval_average_eq u₀ (j * Δx) ((j + 1) * Δx)
  rw [hlen] at havg
  rw [cellAverage_def, ← havg]
  refine hS.set_average_mem hSc ?_ (by finiteness) h
    (intervalIntegrable_iff.mp hu₀)
  rw [Real.volume_uIoc, hlen]
  exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr hΔx)).ne'

/-- A cell average is the average over the open cell. -/
theorem cellAverage_eq_setAverage (hΔx : 0 ≤ Δx) (u₀ : ℝ → E) (j : ℤ) :
    cellAverage Δx u₀ j = ⨍ x in Ioo (j * Δx) ((j + 1) * Δx), u₀ x := by
  have hlen : (j + 1) * Δx - j * Δx = Δx := by ring
  rw [cellAverage_def, intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  simp [setAverage_eq, hlen, hΔx]

/-- **Cell averages invert the reconstruction.** For grid values in a complete space and any
nonzero mesh width `Δx`, averaging the piecewise constant reconstruction of `v` recovers `v`. -/
@[simp]
theorem cellAverage_finiteVolumeReconstruction [CompleteSpace E] (hΔx : Δx ≠ 0) (v : ℤ → E) :
    cellAverage Δx (finiteVolumeReconstruction Δx v) = v := by
  funext j
  -- For either sign of Δx, the normalized sample has floor j on the open unit interval.
  have hconst : ∀ s ∈ Ioo (0 : ℝ) 1, finiteVolumeReconstruction Δx v (Δx * s + j * Δx) = v j := by
    intro s hs
    rw [finiteVolumeReconstruction_def]
    congr 1
    rw [mul_comm (j : ℝ) Δx, floor_add_mul_intCast_div hΔx, mul_div_cancel_left₀ _ hΔx,
      Int.floor_eq_zero_iff.mpr (Ioo_subset_Ico_self hs), zero_add]
  rw [cellAverage_eq_intervalIntegral hΔx, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hconst]
  simp

/-- **Cell averages converge almost everywhere.** As the mesh width decreases to `0`, the
piecewise constant reconstruction of the cell averages of a locally integrable function with
values in a complete space converges to the function at almost every point. -/
theorem _root_.MeasureTheory.LocallyIntegrable.ae_tendsto_finiteVolumeReconstruction_cellAverage
    [CompleteSpace E] {u₀ : ℝ → E} (hu₀ : LocallyIntegrable u₀ volume) :
    ∀ᵐ x, Tendsto (fun h ↦ finiteVolumeReconstruction h (cellAverage h u₀) x) (𝓝[>] 0)
      (𝓝 (u₀ x)) := by
  filter_upwards [volume.ae_tendsto_average_ball hu₀ 1] with x hx
  -- The cell of `x` is the ball of radius `h / 2` about its midpoint.
  have hr : Tendsto (fun h : ℝ ↦ h / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun h hh ↦ half_pos hh⟩
    simpa using ((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
  refine (hx (fun h ↦ (⌊x / h⌋ + 1 / 2) * h) _ hr ?_).congr' ?_
  · filter_upwards [eventually_mem_nhdsWithin] with h hh
    have hcell := Real.mem_gridCell_floor hh x
    rw [Real.gridCell_eq_Ico] at hcell
    rw [Real.closedBall_eq_Icc]
    constructor <;> linarith [hcell.1, hcell.2]
  · filter_upwards [eventually_mem_nhdsWithin] with h hh
    rw [finiteVolumeReconstruction_def, cellAverage_eq_setAverage (le_of_lt hh), Real.ball_eq_Ioo]
    ring_nf

/-- For almost every `s`, the samples `j ↦ u₀ (Δx s + j Δx)` of a locally integrable `u₀`
have grid variation at most the essential variation of `u₀`. -/
theorem _root_.MeasureTheory.LocallyIntegrable.ae_gridTV_comp_mul_add_le
    {u₀ : ℝ → ℝ} (hu₀ : LocallyIntegrable u₀ volume)
    (hΔx : 0 < Δx) : ∀ᵐ s, gridTV (fun j : ℤ ↦ u₀ (Δx * s + j * Δx)) ≤ essVar u₀ := by
  have hae := IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub volume hu₀
  -- For almost every shift, all the samples are Lebesgue values simultaneously.
  have hall : ∀ᵐ s, ∀ j : ℤ, Tendsto (fun r ↦ ⨍ y in Metric.closedBall (Δx * s + j * Δx) r,
      ‖u₀ y - u₀ (Δx * s + j * Δx)‖) (𝓝[>] 0) (𝓝 0) :=
    ae_all_iff.2 fun j ↦ by
      simpa only [smulAddMap_apply, smul_eq_mul] using
        (Measure.quasiMeasurePreserving_smulAddMap volume hΔx.ne' (j * Δx)).ae hae
  filter_upwards [hall] with s hs
  rw [gridTV_eq_eVariationOn]
  exact (hu₀.locallyIntegrableOn ⊤).eVariationOn_le_totalVariationOn
    (Ω := ⊤) (x := fun j : ℤ ↦ Δx * s + j * Δx)
    (fun i j hij ↦ by dsimp only; gcongr) (fun _ _ ↦ subset_univ _) hs

/-- **Cell averages do not increase the variation.** The grid variation of the cell averages of
a locally integrable `u₀` is at most its essential variation. -/
theorem gridTV_cellAverage_le (hΔx : 0 < Δx) {u₀ : ℝ → ℝ} (hu₀ : LocallyIntegrable u₀ volume) :
    gridTV (cellAverage Δx u₀) ≤ essVar u₀ := by
  have hm (j : ℤ) : AEStronglyMeasurable (fun s ↦ u₀ (Δx * s + j * Δx))
      (volume.restrict (Ioc 0 1)) := by
    refine AEStronglyMeasurable.restrict ?_
    simpa only [Function.comp_def, smulAddMap_apply, smul_eq_mul] using
      hu₀.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_smulAddMap volume hΔx.ne' (j * Δx))
  calc gridTV (cellAverage Δx u₀)
      ≤ ∑' j : ℤ, ∫⁻ s in Ioc 0 1, ‖u₀ (Δx * s + ↑(j + 1) * Δx) - u₀ (Δx * s + j * Δx)‖ₑ := by
        rw [gridTV_def]
        refine tsum_le_tsum fun j ↦ ?_
        rw [cellAverage_eq_intervalIntegral hΔx.ne', cellAverage_eq_intervalIntegral hΔx.ne',
          intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one]
        exact TauCeti.MeasureTheory.enorm_integral_sub_integral_le_lintegral_enorm_sub
          (hm (j + 1)) (hm j)
    _ = ∫⁻ s in Ioc 0 1, gridTV (fun j : ℤ ↦ u₀ (Δx * s + j * Δx)) := by
        rw [← lintegral_tsum (f := fun (j : ℤ) (s : ℝ) ↦
          ‖u₀ (Δx * s + ↑(j + 1) * Δx) - u₀ (Δx * s + j * Δx)‖ₑ)
          fun j ↦ ((hm (j + 1)).sub (hm j)).eNorm]
        simp only [gridTV_def]
    _ ≤ ∫⁻ _ in Ioc 0 1, essVar u₀ := lintegral_mono_ae (ae_restrict_of_ae
        (hu₀.ae_gridTV_comp_mul_add_le hΔx))
    _ = essVar u₀ := by simp

/-- **The variation of a reconstruction.** The essential variation of the piecewise constant
reconstruction of a grid function `v` is the grid variation of `v`, finite or not. -/
@[simp]
theorem essVar_finiteVolumeReconstruction (hΔx : 0 < Δx) (v : ℤ → ℝ) :
    essVar (finiteVolumeReconstruction Δx v) = gridTV v := by
  refine le_antisymm ?_ ?_
  · -- the reconstruction is `v` after the monotone map `x ↦ ⌊x / Δx⌋`
    rw [gridTV_eq_eVariationOn]
    refine (Opens.totalVariationOn_le_eVariationOn ⊤ _).trans ?_
    exact eVariationOn.comp_le_of_monotoneOn v (fun x ↦ ⌊x / Δx⌋)
      (fun x _ y _ hxy ↦ Int.floor_mono (div_le_div_of_nonneg_right hxy hΔx.le)) (mapsTo_univ _ _)
  · simpa only [cellAverage_finiteVolumeReconstruction hΔx.ne'] using
      gridTV_cellAverage_le hΔx (locallyIntegrable_finiteVolumeReconstruction Δx v)

/-- **The projection error.** The piecewise constant reconstruction of the cell averages of a
locally integrable `u₀` is within `Δx essVar u₀` of `u₀` in `L¹`. -/
theorem lintegral_finiteVolumeReconstruction_sub_le (hΔx : 0 < Δx) {u₀ : ℝ → ℝ}
    (hu₀ : LocallyIntegrable u₀ volume) :
    ∫⁻ x, ‖finiteVolumeReconstruction Δx (cellAverage Δx u₀) x - u₀ x‖ₑ ≤
      ENNReal.ofReal Δx * essVar u₀ := by
  have hlen (j : ℤ) : (j + 1) * Δx - j * Δx = Δx := by ring
  -- the open cells, as open sets; `hI` gives their underlying sets
  obtain ⟨I, hI⟩ : ∃ I : ℤ → Opens ℝ, ∀ j, (I j : Set ℝ) = Ioo (j * Δx) ((j + 1) * Δx) :=
    ⟨fun j ↦ ⟨Ioo (j * Δx) ((j + 1) * Δx), isOpen_Ioo⟩, fun _ ↦ rfl⟩
  have hIeq (j : ℤ) : I j = ⟨Ioo (j * Δx) ((j + 1) * Δx), isOpen_Ioo⟩ := Opens.ext (hI j)
  have hcells : Pairwise fun i j : ℤ ↦
      Disjoint (Ico (i * Δx) ((i + 1) * Δx)) (Ico (j * Δx) ((j + 1) * Δx)) := by
    intro i j hij
    rw [← Real.gridCell_eq_Ico, ← Real.gridCell_eq_Ico]
    exact Real.pairwise_disjoint_gridCell Δx hij
  have hdisj : Pairwise fun i j ↦ Disjoint (I i) (I j) := by
    intro i j hij
    rw [← Opens.coe_disjoint, hI, hI]
    exact (hcells hij).mono Ioo_subset_Ico_self Ioo_subset_Ico_self
  have hcover : ⋃ j : ℤ, Ico (j * Δx) ((j + 1) * Δx) = univ := by
    simpa only [Real.gridCell_eq_Ico] using Real.iUnion_gridCell hΔx
  rw [← setLIntegral_univ, ← hcover, lintegral_iUnion (fun _ ↦ measurableSet_Ico) hcells]
  calc ∑' j : ℤ, ∫⁻ x in Ico (j * Δx) ((j + 1) * Δx),
        ‖finiteVolumeReconstruction Δx (cellAverage Δx u₀) x - u₀ x‖ₑ
      = ∑' j : ℤ, ∫⁻ x in I j, ‖u₀ x - ⨍ y in I j, u₀ y‖ₑ := by
        refine tsum_congr fun j ↦ ?_
        rw [hI, ← setLIntegral_congr Ioo_ae_eq_Ico]
        refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
        rw [finiteVolumeReconstruction_of_mem _ (Ioo_subset_Ico_self hx),
          cellAverage_eq_setAverage hΔx.le, eNorm_sub_rev]
    _ ≤ ∑' j : ℤ, ENNReal.ofReal Δx * totalVariationOn volume (I j) u₀ := by
        gcongr with j
        have hloc := hu₀.locallyIntegrableOn (Ioo (j * Δx) ((j + 1) * Δx))
        have h := hloc.setLIntegral_Ioo_enorm_sub_setAverage_le_mul_totalVariationOn
        rw [hlen] at h
        rwa [hI, hIeq]
    _ = ENNReal.ofReal Δx * totalVariationOn volume (⨆ j, I j) u₀ := by
        rw [ENNReal.tsum_mul_left,
          (hu₀.locallyIntegrableOn _).totalVariationOn_iSup_of_pairwise_disjoint hdisj]
    _ ≤ ENNReal.ofReal Δx * essVar u₀ := by
        gcongr
        exact totalVariationOn_mono le_top

end TauCeti
