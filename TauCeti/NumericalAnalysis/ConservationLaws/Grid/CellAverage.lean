/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.TotalVariation
public import TauCeti.NumericalAnalysis.ConservationLaws.Grid.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Analysis.BoundedVariation.OneDimensional.Comparison
import TauCeti.Analysis.BoundedVariation.Poincare
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Affine
import TauCeti.MeasureTheory.Measure.IntegerSlabs
import TauCeti.NumericalAnalysis.ConservationLaws.Grid.Variation

/-!
# Cell averages and piecewise constant reconstructions

For a mesh width `Δx > 0` the real line is cut into the cells `[j Δx, (j + 1) Δx)` with
`j : ℤ`. A finite volume scheme starts from the cell averages `TauCeti.cellAverage Δx u₀ j` of a
datum `u₀` and represents a grid function `v : ℤ → ℝ` by its piecewise constant reconstruction
`TauCeti.finiteVolumeReconstruction Δx v`, with value `v j` on cell `j`. Variations are measured
by the essential variation `TauCeti.essVar u`, the variation of the distributional derivative of
`u` on the whole line; it may be infinite.

The essential variation of a reconstruction is the grid variation: it is at most the pointwise
variation of the reconstruction, which is that of the grid function, and the values at the cell
midpoints, which are Lebesgue points, recover it. Cell averages do not increase the variation:
the averages are the integrals over `s ∈ (0, 1]` of the samples `u₀ (j Δx + s Δx)`, and for almost
every `s` all these samples are Lebesgue values of `u₀`, so their grid variation is at most the
essential variation. Finally the Poincaré inequality on each cell bounds the `L¹` distance of
`u₀` to the reconstruction of its cell averages by `Δx` times the essential variation.

## Main definitions

* `TauCeti.essVar u`: the essential variation `|Du|(ℝ)` of `u : ℝ → ℝ`.
* `TauCeti.cellAverage Δx u₀ j`: the average of `u₀` over `[j Δx, (j + 1) Δx]`.
* `TauCeti.finiteVolumeReconstruction Δx v`: the function with value `v j` on `[j Δx, (j + 1) Δx)`.

## Main results

* `TauCeti.cellAverage_finiteVolumeReconstruction`: the cell averages of the reconstruction of
  `v` are `v`.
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

/-- The essential variation of `u : ℝ → ℝ`: the total variation of its distributional derivative
on the whole line, possibly infinite. It depends only on the almost everywhere class of `u`. -/
noncomputable abbrev essVar (u : ℝ → ℝ) : ℝ≥0∞ := totalVariationOn volume ⊤ u

/-- The average of `u₀` over the cell `[j Δx, (j + 1) Δx]`. -/
noncomputable def cellAverage (Δx : ℝ) (u₀ : ℝ → ℝ) (j : ℤ) : ℝ :=
  (∫ x in (j * Δx)..((j + 1) * Δx), u₀ x) / Δx

/-- The defining formula of `cellAverage`. -/
theorem cellAverage_def (Δx : ℝ) (u₀ : ℝ → ℝ) (j : ℤ) :
    cellAverage Δx u₀ j = (∫ x in (j * Δx)..((j + 1) * Δx), u₀ x) / Δx :=
  (rfl)

/-- The piecewise constant function with value `v j` on the cell `[j Δx, (j + 1) Δx)`. -/
noncomputable def finiteVolumeReconstruction (Δx : ℝ) (v : ℤ → ℝ) (x : ℝ) : ℝ := v ⌊x / Δx⌋

/-- The defining formula of `finiteVolumeReconstruction`. -/
theorem finiteVolumeReconstruction_def (Δx : ℝ) (v : ℤ → ℝ) (x : ℝ) :
    finiteVolumeReconstruction Δx v x = v ⌊x / Δx⌋ :=
  (rfl)

variable {Δx : ℝ}

/-- The reconstruction takes the value `v j` on cell `j`. -/
theorem finiteVolumeReconstruction_of_mem (v : ℤ → ℝ) {x : ℝ} {j : ℤ}
    (hx : x ∈ Ico (j * Δx) ((j + 1) * Δx)) : finiteVolumeReconstruction Δx v x = v j := by
  -- a nonempty cell has positive width
  have hΔx : 0 < Δx := by nlinarith [hx.1.trans_lt hx.2]
  rw [finiteVolumeReconstruction, (floor_div_eq_iff_mem_Ico hΔx).2 hx]

/-- The reconstruction is measurable. -/
theorem measurable_finiteVolumeReconstruction (Δx : ℝ) (v : ℤ → ℝ) :
    Measurable (finiteVolumeReconstruction Δx v) :=
  (measurable_of_countable v).comp (measurable_id.div_const Δx).floor

/-- The reconstruction is locally integrable: on a compact set it takes finitely many values. -/
theorem locallyIntegrable_finiteVolumeReconstruction (Δx : ℝ) (v : ℤ → ℝ) :
    LocallyIntegrable (finiteVolumeReconstruction Δx v) := by
  refine (locallyIntegrable_iff (μ := volume)).2 fun K hK ↦ ?_
  obtain ⟨a, ha⟩ := hK.bddBelow
  obtain ⟨b, hb⟩ := hK.bddAbove
  refine IntegrableOn.mono_set ?_ fun x hx ↦ show x ∈ Icc a b from ⟨ha hx, hb hx⟩
  refine Measure.integrableOn_of_bounded
    (M := ∑ j ∈ Finset.Icc ⌊min (a / Δx) (b / Δx)⌋ ⌊max (a / Δx) (b / Δx)⌋, ‖v j‖)
    measure_Icc_lt_top.ne (measurable_finiteVolumeReconstruction Δx v).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun x hx ↦ ?_))
  refine Finset.single_le_sum (f := fun j ↦ ‖v j‖) (fun _ _ ↦ norm_nonneg _) ?_
  have hle : min (a / Δx) (b / Δx) ≤ x / Δx ∧ x / Δx ≤ max (a / Δx) (b / Δx) := by
    rcases le_total 0 Δx with h | h
    · exact ⟨min_le_of_left_le (div_le_div_of_nonneg_right hx.1 h),
        le_max_of_le_right (div_le_div_of_nonneg_right hx.2 h)⟩
    · exact ⟨min_le_of_right_le (div_le_div_of_nonpos_of_le h hx.2),
        le_max_of_le_left (div_le_div_of_nonpos_of_le h hx.1)⟩
  exact Finset.mem_Icc.2 ⟨Int.floor_mono hle.1, Int.floor_mono hle.2⟩

/-- The `L¹` distance between two reconstructions is the mesh width times the `ℓ¹` distance
between the grid functions, even when the distance is infinite. -/
theorem lintegral_finiteVolumeReconstruction_sub (hΔx : 0 < Δx) (v w : ℤ → ℝ) :
    ∫⁻ x, ‖finiteVolumeReconstruction Δx v x - finiteVolumeReconstruction Δx w x‖ₑ =
      ENNReal.ofReal Δx * ∑' j, ‖v j - w j‖ₑ := by
  have h := Measure.lintegral_comp_inv_smul volume (fun x : ℝ ↦ ‖v ⌊x⌋ - w ⌊x⌋‖ₑ) hΔx.ne'
  rw [lintegral_eq_tsum_intCast_of_constant_on_Ico (f := fun x ↦ ‖v ⌊x⌋ - w ⌊x⌋‖ₑ)
    (fun n t ht ↦ by simp [Int.floor_eq_on_Ico n t ht])] at h
  simpa [finiteVolumeReconstruction_def, div_eq_inv_mul, abs_of_pos hΔx] using h

/-- **The variation of a reconstruction.** The essential variation of the piecewise constant
reconstruction of a grid function `v` is the grid variation of `v`, finite or not. -/
@[simp]
theorem essVar_finiteVolumeReconstruction (hΔx : 0 < Δx) (v : ℤ → ℝ) :
    essVar (finiteVolumeReconstruction Δx v) = gridTV v := by
  rw [gridTV_eq_eVariationOn]
  refine le_antisymm ?_ ?_
  · -- the reconstruction is `v` after the monotone map `x ↦ ⌊x / Δx⌋`
    refine (Real.totalVariationOn_le_eVariationOn ⊤ _).trans ?_
    exact eVariationOn.comp_le_of_monotoneOn v (fun x ↦ ⌊x / Δx⌋)
      (fun x _ y _ hxy ↦ Int.floor_mono (div_le_div_of_nonneg_right hxy hΔx.le)) (mapsTo_univ _ _)
  · -- the reconstruction is constant near each cell midpoint `(j + 1 / 2) Δx`
    refine Real.eVariationOn_le_totalVariationOn (Ω := ⊤) (x := fun j : ℤ ↦ (j + 1 / 2) * Δx)
      ((locallyIntegrable_finiteVolumeReconstruction Δx v).locallyIntegrableOn _)
      (fun i j hij ↦ by dsimp only; gcongr) (fun _ _ ↦ subset_univ _) fun j ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hΔx)] with r hr
    rw [setAverage_congr_fun (g := fun _ ↦ (0 : ℝ)) measurableSet_closedBall
      (ae_of_all _ fun y hy ↦ ?_), average_zero]
    rw [finiteVolumeReconstruction_of_mem v, sub_self, norm_zero]
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hy
    constructor <;> nlinarith [hr.2]

/-- A cell average is the integral over `s ∈ [0, 1]` of the samples `u₀ (Δx s + j Δx)`, for a
mesh width `Δx` of either sign. -/
theorem cellAverage_eq_intervalIntegral (hΔx : Δx ≠ 0) (u₀ : ℝ → ℝ) (j : ℤ) :
    cellAverage Δx u₀ j = ∫ s in (0 : ℝ)..1, u₀ (Δx * s + j * Δx) := by
  rw [intervalIntegral.integral_comp_mul_add _ hΔx, cellAverage_def, smul_eq_mul, div_eq_inv_mul]
  congr 2 <;> ring

/-- Averaging a constant over a cell of nonzero width returns that constant. -/
@[simp]
theorem cellAverage_const (hΔx : Δx ≠ 0) (c : ℝ) (j : ℤ) :
    cellAverage Δx (fun _ ↦ c) j = c := by
  simp [cellAverage_eq_intervalIntegral hΔx]

/-- Cell averages preserve sums of functions integrable on the cell. -/
theorem cellAverage_add {u v : ℝ → ℝ} {j : ℤ}
    (hu : IntervalIntegrable u volume (j * Δx) ((j + 1) * Δx))
    (hv : IntervalIntegrable v volume (j * Δx) ((j + 1) * Δx)) :
    cellAverage Δx (fun x ↦ u x + v x) j = cellAverage Δx u j + cellAverage Δx v j := by
  simp only [cellAverage_def, intervalIntegral.integral_add hu hv, add_div]

/-- Cell averages preserve differences of functions integrable on the cell. -/
theorem cellAverage_sub {u v : ℝ → ℝ} {j : ℤ}
    (hu : IntervalIntegrable u volume (j * Δx) ((j + 1) * Δx))
    (hv : IntervalIntegrable v volume (j * Δx) ((j + 1) * Δx)) :
    cellAverage Δx (fun x ↦ u x - v x) j = cellAverage Δx u j - cellAverage Δx v j := by
  simp only [cellAverage_def, intervalIntegral.integral_sub hu hv, sub_div]

/-- Scalar multiplication commutes with cell averaging. -/
@[simp]
theorem cellAverage_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 ℝ] [NormSMulClass 𝕜 ℝ]
    [SMulCommClass ℝ 𝕜 ℝ] (Δx : ℝ) (c : 𝕜) (u : ℝ → ℝ) (j : ℤ) :
    cellAverage Δx (fun x ↦ c • u x) j = c • cellAverage Δx u j := by
  simp only [cellAverage_def, div_eq_inv_mul, ← smul_eq_mul,
    intervalIntegral.integral_smul, smul_comm Δx⁻¹ c]

/-- Almost everywhere bounds on the initial data hold at every cell average. -/
theorem cellAverage_mem_Icc (hΔx : Δx ≠ 0) {u₀ : ℝ → ℝ} (hu₀ : LocallyIntegrable u₀ volume)
    {m M : ℝ} (h : ∀ᵐ x, u₀ x ∈ Icc m M) (j : ℤ) : cellAverage Δx u₀ j ∈ Icc m M := by
  have hs : ∀ᵐ s, u₀ (Δx * s + j * Δx) ∈ Icc m M :=
    ((measurePreserving_add_right volume (j * Δx)).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul volume hΔx)).ae h
  have hi : IntervalIntegrable (fun s ↦ u₀ (Δx * s + j * Δx)) volume 0 1 :=
    hu₀.intervalIntegrable_comp_mul_add _ _ _ _
  rw [cellAverage_eq_intervalIntegral hΔx]
  constructor
  · simpa using intervalIntegral.integral_mono_ae zero_le_one
      (intervalIntegrable_const (c := m)) hi (hs.mono fun _ hx ↦ hx.1)
  · simpa using intervalIntegral.integral_mono_ae zero_le_one hi
      (intervalIntegrable_const (c := M)) (hs.mono fun _ hx ↦ hx.2)

/-- A cell average is the average over the open cell. -/
theorem cellAverage_eq_setAverage (hΔx : 0 < Δx) (u₀ : ℝ → ℝ) (j : ℤ) :
    cellAverage Δx u₀ j = ⨍ x in Ioo (j * Δx) ((j + 1) * Δx), u₀ x := by
  have hlen : (j + 1) * Δx - j * Δx = Δx := by ring
  rw [cellAverage_def, intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  simp [setAverage_eq, hlen, hΔx.le, div_eq_inv_mul]

/-- **Cell averages invert the reconstruction.** The cell averages of the piecewise constant
reconstruction of `v` are the values of `v`, for a mesh width `Δx` of either sign. -/
@[simp]
theorem cellAverage_finiteVolumeReconstruction (hΔx : Δx ≠ 0) (v : ℤ → ℝ) :
    cellAverage Δx (finiteVolumeReconstruction Δx v) = v := by
  funext j
  -- on `(0, 1)` the sample `Δx s + j Δx` lies in cell `j`, where the reconstruction is `v j`
  have hconst : ∀ s ∈ Ioo (0 : ℝ) 1, finiteVolumeReconstruction Δx v (Δx * s + j * Δx) = v j := by
    intro s hs
    rw [finiteVolumeReconstruction_def]
    congr 1
    rw [Int.floor_eq_iff, add_div, mul_div_cancel_left₀ _ hΔx,
      mul_div_cancel_right₀ _ hΔx]
    constructor <;> linarith [hs.1, hs.2]
  rw [cellAverage_eq_intervalIntegral hΔx, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hconst]
  simp

/-- For almost every `s`, all the samples `u₀ (Δx s + j Δx)` with `j : ℤ` are Lebesgue values of
a locally integrable `u₀`, so their grid variation is at most the essential variation. -/
theorem ae_gridTV_comp_mul_add_le {u₀ : ℝ → ℝ} (hu₀ : LocallyIntegrable u₀ volume)
    (hΔx : 0 < Δx) : ∀ᵐ s, gridTV (fun j : ℤ ↦ u₀ (Δx * s + j * Δx)) ≤ essVar u₀ := by
  have hae := IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub volume hu₀
  have hall : ∀ᵐ s, ∀ j : ℤ, Tendsto (fun r ↦ ⨍ y in Metric.closedBall (Δx * s + j * Δx) r,
      ‖u₀ y - u₀ (Δx * s + j * Δx)‖) (𝓝[>] 0) (𝓝 0) :=
    ae_all_iff.2 fun j ↦ ((measurePreserving_add_right volume (j * Δx)).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul volume hΔx.ne')).ae hae
  filter_upwards [hall] with s hs
  rw [gridTV_eq_eVariationOn]
  exact Real.eVariationOn_le_totalVariationOn (Ω := ⊤) (x := fun j : ℤ ↦ Δx * s + j * Δx)
    (hu₀.locallyIntegrableOn _)
    (fun i j hij ↦ by dsimp only; gcongr) (fun _ _ ↦ subset_univ _) hs

/-- **Cell averages do not increase the variation.** The grid variation of the cell averages of
a locally integrable `u₀` is at most its essential variation. -/
theorem gridTV_cellAverage_le (hΔx : 0 < Δx) {u₀ : ℝ → ℝ} (hu₀ : LocallyIntegrable u₀ volume) :
    gridTV (cellAverage Δx u₀) ≤ essVar u₀ := by
  have hint (j : ℤ) : IntervalIntegrable (fun s ↦ u₀ (Δx * s + j * Δx)) volume 0 1 :=
    hu₀.intervalIntegrable_comp_mul_add _ _ _ _
  calc gridTV (cellAverage Δx u₀)
      ≤ ∑' j : ℤ, ∫⁻ s in Ioc 0 1, ‖u₀ (Δx * s + ↑(j + 1) * Δx) - u₀ (Δx * s + j * Δx)‖ₑ := by
        rw [gridTV_def]
        refine tsum_le_tsum fun j ↦ ?_
        rw [cellAverage_eq_intervalIntegral hΔx.ne', cellAverage_eq_intervalIntegral hΔx.ne',
          ← intervalIntegral.integral_sub (hint (j + 1)) (hint j),
          intervalIntegral.integral_of_le zero_le_one]
        exact eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ s in Ioc 0 1, gridTV (fun j : ℤ ↦ u₀ (Δx * s + j * Δx)) := by
        rw [← lintegral_tsum (f := fun (j : ℤ) (s : ℝ) ↦
          ‖u₀ (Δx * s + ↑(j + 1) * Δx) - u₀ (Δx * s + j * Δx)‖ₑ)
          fun j ↦ ((hint (j + 1)).1.sub (hint j).1).eNorm.aemeasurable]
        simp only [gridTV_def]
    _ ≤ ∫⁻ _ in Ioc 0 1, essVar u₀ := lintegral_mono_ae (ae_restrict_of_ae
        (ae_gridTV_comp_mul_add_le hu₀ hΔx))
    _ = essVar u₀ := by simp

/-- **The projection error.** The piecewise constant reconstruction of the cell averages of a
locally integrable `u₀` is within `Δx essVar u₀` of `u₀` in `L¹`, by the Poincaré inequality on
each cell. -/
theorem lintegral_finiteVolumeReconstruction_sub_le (hΔx : 0 < Δx) {u₀ : ℝ → ℝ}
    (hu₀ : LocallyIntegrable u₀ volume) :
    ∫⁻ x, ‖finiteVolumeReconstruction Δx (cellAverage Δx u₀) x - u₀ x‖ₑ ≤
      ENNReal.ofReal Δx * essVar u₀ := by
  have hcell (x : ℝ) (j : ℤ) := floor_div_eq_iff_mem_Ico hΔx (x := x) (j := j)
  have hlen (j : ℤ) : (j + 1) * Δx - j * Δx = Δx := by ring
  -- the open cells, as open sets; `hI` gives their underlying sets
  obtain ⟨I, hI⟩ : ∃ I : ℤ → Opens ℝ, ∀ j, (I j : Set ℝ) = Ioo (j * Δx) ((j + 1) * Δx) :=
    ⟨fun j ↦ ⟨Ioo (j * Δx) ((j + 1) * Δx), isOpen_Ioo⟩, fun _ ↦ rfl⟩
  have hIeq (j : ℤ) : I j = ⟨Ioo (j * Δx) ((j + 1) * Δx), isOpen_Ioo⟩ := Opens.ext (hI j)
  have hdisj : Pairwise fun i j ↦ Disjoint (I i) (I j) := fun i j hij ↦
    Opens.coe_disjoint.1 <| Set.disjoint_left.2 fun x hi hj ↦ by
      rw [hI] at hi hj
      exact hij (((hcell x i).2 (Ioo_subset_Ico_self hi)).symm.trans
        ((hcell x j).2 (Ioo_subset_Ico_self hj)))
  have hcover : ⋃ j : ℤ, Ico (j * Δx) ((j + 1) * Δx) = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨_, (hcell x _).1 rfl⟩
  rw [← setLIntegral_univ, ← hcover, lintegral_iUnion (fun _ ↦ measurableSet_Ico)
    fun i j hij ↦ Set.disjoint_left.2 fun x hi hj ↦ hij (((hcell x i).2 hi).symm.trans
      ((hcell x j).2 hj))]
  calc ∑' j : ℤ, ∫⁻ x in Ico (j * Δx) ((j + 1) * Δx),
        ‖finiteVolumeReconstruction Δx (cellAverage Δx u₀) x - u₀ x‖ₑ
      = ∑' j : ℤ, ∫⁻ x in I j, ‖u₀ x - ⨍ y in I j, u₀ y‖ₑ := by
        refine tsum_congr fun j ↦ ?_
        rw [hI, ← setLIntegral_congr Ioo_ae_eq_Ico]
        refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
        rw [finiteVolumeReconstruction_of_mem _ (Ioo_subset_Ico_self hx),
          cellAverage_eq_setAverage hΔx, eNorm_sub_rev]
    _ ≤ ∑' j : ℤ, ENNReal.ofReal Δx * totalVariationOn volume (I j) u₀ := by
        gcongr with j
        have h := setLIntegral_Ioo_enorm_sub_setAverage_le_mul_totalVariationOn
          (hu₀.locallyIntegrableOn (Ioo (j * Δx) ((j + 1) * Δx)))
        rw [hlen] at h
        rwa [hI, hIeq]
    _ = ENNReal.ofReal Δx * totalVariationOn volume (⨆ j, I j) u₀ := by
        rw [ENNReal.tsum_mul_left,
          totalVariationOn_iSup_of_pairwise_disjoint (hu₀.locallyIntegrableOn _) hdisj]
    _ ≤ ENNReal.ofReal Δx * essVar u₀ := by
        gcongr
        exact totalVariationOn_mono le_top

end TauCeti
