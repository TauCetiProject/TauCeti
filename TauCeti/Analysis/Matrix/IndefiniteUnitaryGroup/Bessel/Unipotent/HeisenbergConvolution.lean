/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.FloorHeisenberg
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Unipotent.DualColumnGaussian
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Unipotent.Volume
import TauCeti.MeasureTheory.Measure.Lebesgue.GaussianBall

/-!
# The floor Heisenberg measures at `ℂ` convolve to the measure of the unipotent Bessel group

Let `G = Matrix.unitaryGroupOf (TauCeti.splitGram ϱ T)` for `T = TauCeti.middleGram 1`: the unitary
group of the split form with basis `e_a`, `x_i`, `z`, `e*_a` and `h(z, z) = -1`. Let
`U = TauCeti.besselU ϱ T` be its unipotent Bessel group, with the measure
`μ_U = TauCeti.besselUVolume ϱ κ 1`, Lebesgue measure in the free entries of `U`. At the place `ℂ`
the floor Heisenberg measures `η_l = TauCeti.HermitianPlace.floorHeisenbergMeasureAt` are Lebesgue
measure on the Heisenberg groups of the floors, and their ascending convolution
`η_0 ∗ₘ ⋯ ∗ₘ η_{ϱ-1}` is `μ_U`, carried to `G` by the inclusion
(`TauCeti.ascConv_floorHeisenbergMeasureAt_eq_map_besselUVolume`).

The convolution is supported on `U`
(`TauCeti.HermitianPlace.ae_ascConv_floorHeisenbergMeasureAt_mem_unipotentBelow`) and invariant
under right translation by `U`
(`TauCeti.HermitianPlace.ascConv_floorHeisenbergMeasureAt_mconv_dirac`), so its pull-back to `U` is
a scalar multiple of the unimodular Haar measure `μ_U`
(`MeasureTheory.Measure.exists_eq_smul_of_isMulRightInvariant`). Evaluating both sides on
`TauCeti.dualColumnGaussian` gives integral one against the convolution
(`Matrix.IsHermitian.lintegral_dualColumnGaussian_ascConv`) and against `μ_U` (by inversion
invariance of `μ_U` together with `TauCeti.dualColumnSq_inv` and
`TauCeti.lintegral_dualColumnGaussian_inv_besselUVolume`), forcing the scalar to be `1`.

## Main results

* `TauCeti.dualColumnSq_inv`: at `y⁻¹ = J y* J`, `dualColumnSq ϱ y⁻¹` is the sum of squares of the
  free entries of `y`.
* `TauCeti.lintegral_dualColumnGaussian_inv_besselUVolume`: `y ↦ dualColumnGaussian ϱ y.val⁻¹` has
  integral one against `TauCeti.besselUVolume ϱ κ 1`.
* `TauCeti.ascConv_floorHeisenbergMeasureAt_eq_map_besselUVolume`: the ascending convolution of the
  floor Heisenberg measures at `ℂ` is `μ_U`.

## Provenance

Adapted from [ShortProof], file `grh/src/New/Spanning/Frames/RealPlaceGauge.lean`, declarations
`New.Floors.dualColumnGaussian_inv`, `New.Floors.lintegral_dualColumnGaussian_inv_besselHaar`, and
`New.Floors.ascConv_heisenbergMeasure_eq_besselHaar`. There the measure of `U` is
`New.Shape.besselHaar`; here it is `TauCeti.besselUVolume`.

## References

* [ShortProof]: `lsernau/grh-lean` at commit `72fead102f663d5c7a407964a13dc0cf9d977207`
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix MeasureTheory Measure Finset
open scoped ENNReal Real

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **At `y⁻¹` the free entries of the columns `e*_b` are those of the rows `e_b` of `y`**: as
`y⁻¹ = J y* J`, the entry of `y⁻¹` at `(i, e*_b)` is `± conj (y (e_b, i'))` for the index `i'`
opposite to `i`, and the entry at `(e_b, e*_b)` is `conj (y (e_b, e*_b))`. -/
theorem dualColumnSq_inv (y : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) :
    dualColumnSq ϱ y⁻¹ = ∑ x, ‖(besselUFreeEntries y.val.val).1 x‖ ^ 2 +
      ∑ b, (besselUFreeEntries y.val.val).2 b ^ 2 := by
  have hJ : splitGram ϱ (middleGram (κ := κ) (1 : ℂ)) * splitGram ϱ (middleGram (κ := κ) 1) = 1 :=
    splitGram_middleGram_one_mul_self
  have hinv : (y⁻¹).val.val = splitGram ϱ (middleGram (κ := κ) (1 : ℂ)) * star y.val.val *
      splitGram ϱ (middleGram (κ := κ) 1) := by
    rw [Subgroup.coe_inv, val_inv_of_mem_unitaryGroupOf ⟨⟨_, _, hJ, hJ⟩, rfl⟩ y.property,
      Matrix.inv_eq_left_inv hJ]
  have hentry (b : Fin ϱ) (i : BesselIndex ϱ κ) :
      ‖(y⁻¹).val.val i (.inr (.inr b))‖ = ‖y.val.val (.inl b) (oppositeSplitIndex i)‖ := by
    rw [hinv]
    rcases i with c | (k | u) | c <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hdiag (b : Fin ϱ) : ((y⁻¹).val.val (.inl b) (.inr (.inr b))).im =
      -(y.val.val (.inl b) (.inr (.inr b))).im := by
    rw [hinv]
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hfree : ∑ x, ‖(besselUFreeEntries y.val.val).1 x‖ ^ 2 =
      ∑ b : Fin ϱ, ∑ i : BesselIndex ϱ κ with b.val < splitFloor i,
        ‖y.val.val (.inl b) i‖ ^ 2 := by
    simp only [besselUFreeEntries_fst_apply]
    refine (sum_subtype (univ.filter IsBesselUFreePos) (by simp)
      (fun x : Fin ϱ × BesselIndex ϱ κ ↦ ‖y.val.val (.inl x.1) x.2‖ ^ 2)).symm.trans ?_
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [sum_filter]
    exact sum_congr rfl fun i _ ↦ by simp only [isBesselUFreePos_iff_lt_splitFloor]
  rw [dualColumnSq_def, prefixSum_of_le le_rfl, hfree, sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun b _ ↦ ?_
    rw [sum_filter, sum_filter, ← Equiv.sum_comp (oppositeSplitIndex_involutive.toPerm _)]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [Function.Involutive.coe_toPerm, splitFloor_oppositeSplitIndex, hentry,
      oppositeSplitIndex_oppositeSplitIndex]
  · refine sum_congr rfl fun b _ ↦ ?_
    rw [hdiag, neg_sq, besselUFreeEntries_snd_apply]

/-- **The function `y ↦ dualColumnGaussian ϱ y⁻¹` has integral one against `μ_U`**: it is the
standard Gaussian in the free entries of `y`, which `μ_U` carries to Lebesgue measure. -/
theorem lintegral_dualColumnGaussian_inv_besselUVolume :
    ∫⁻ y : besselU ϱ (middleGram (κ := κ) (1 : ℂ)), dualColumnGaussian ϱ y.val⁻¹
      ∂besselUVolume ϱ κ 1 = 1 := by
  have he := measurePreserving_besselUFreeEntriesMeasurableEquiv (ϱ := ϱ) (κ := κ) (N := 1)
    (star_one ℂ)
  have hgauss : ∫⁻ c : BesselUFreeCoords ϱ κ,
      ENNReal.ofReal (Real.exp (-π * (∑ x, ‖c.1 x‖ ^ 2 + ∑ b, c.2 b ^ 2))) = 1 := by
    simp_rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [volume_eq_prod,
      lintegral_prod_mul
        (f := fun v : {x : Fin ϱ × BesselIndex ϱ κ // IsBesselUFreePos x} → ℂ ↦
          ENNReal.ofReal (Real.exp (-π * ∑ x, ‖v x‖ ^ 2)))
        (g := fun w : Fin ϱ → ℝ ↦ ENNReal.ofReal (Real.exp (-π * ∑ b, w b ^ 2)))
        (ENNReal.continuous_ofReal.comp (by fun_prop)).aemeasurable
        (ENNReal.continuous_ofReal.comp (by fun_prop)).aemeasurable,
      lintegral_ofReal_exp_neg_pi_mul_sum_sq_norm]
    simpa only [one_mul, Real.norm_eq_abs, sq_abs] using
      lintegral_ofReal_exp_neg_pi_mul_sum_sq_norm (α := fun _ : Fin ϱ ↦ ℝ)
  rw [← hgauss, ← he.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  refine lintegral_congr fun y ↦ ?_
  rw [dualColumnGaussian_def, dualColumnSq_inv, besselUFreeEntriesMeasurableEquiv_apply]

/-- **The ascending convolution of the floor Heisenberg measures at `ℂ` is the measure of the
unipotent Bessel group**: `η_0 ∗ₘ ⋯ ∗ₘ η_{ϱ-1}` is `TauCeti.besselUVolume ϱ κ 1`, Lebesgue measure
in the free entries of `U`, carried to `G` by the inclusion. -/
theorem ascConv_floorHeisenbergMeasureAt_eq_map_besselUVolume :
    ascConv (HermitianPlace.complex.floorHeisenbergMeasureAt ϱ
        (isHermitian_middleGram (κ := κ) (star_one ℂ))) ϱ =
      (besselUVolume ϱ κ 1).map Subtype.val := by
  have hT := isHermitian_middleGram (κ := κ) (star_one ℂ)
  set η := ascConv (HermitianPlace.complex.floorHeisenbergMeasureAt ϱ hT) ϱ
  set μU := besselUVolume ϱ κ (1 : ℂ)
  have : μU.IsHaarMeasure := isHaarMeasure_besselUVolume (star_one ℂ)
  have hemb : MeasurableEmbedding
      (Subtype.val : besselU ϱ (middleGram (κ := κ) (1 : ℂ)) → _) :=
    MeasurableEmbedding.subtypeVal (isClosed_besselU _).measurableSet
  set ν := η.comap (Subtype.val : besselU ϱ (middleGram (κ := κ) (1 : ℂ)) → _)
  have hmap : ν.map Subtype.val = η := by
    rw [hemb.map_comap, Subtype.range_coe_subtype]
    refine Measure.restrict_eq_self_of_ae_mem ?_
    filter_upwards
      [HermitianPlace.complex.ae_ascConv_floorHeisenbergMeasureAt_mem_unipotentBelow ϱ hT ϱ]
      with x hx
    rwa [unipotentBelow_eq_besselU le_rfl] at hx
  have hinv : ν.IsMulRightInvariant := ⟨fun y ↦ by
    have hU : y.val ∈ unipotentBelow ϱ (middleGram (κ := κ) (1 : ℂ)) ϱ := by
      rw [unipotentBelow_eq_besselU le_rfl]
      exact y.property
    have hη := HermitianPlace.complex.ascConv_floorHeisenbergMeasureAt_mconv_dirac hT ϱ hU
    rw [Measure.mconv_dirac] at hη
    have hcomp : Subtype.val ∘ (· * y) = (· * y.val) ∘ Subtype.val :=
      funext fun x ↦ Subgroup.coe_mul _ x y
    refine hemb.map_injective ?_
    rw [Measure.map_map hemb.measurable (measurable_mul_const y), hcomp,
      ← Measure.map_map (measurable_mul_const y.val) hemb.measurable, hmap, hη]⟩
  obtain ⟨d, hd⟩ := exists_eq_smul_of_isMulRightInvariant μU (ν := ν)
  have hη_eq : η = d • μU.map Subtype.val := by
    rw [← hmap, hd, Measure.map_smul]
    exact hemb.measurable.aemeasurable
  have hd_eq : d = 1 := by
    have h1 : ∫⁻ g, dualColumnGaussian ϱ g ∂η = 1 := hT.lintegral_dualColumnGaussian_ascConv ϱ
    rw [hη_eq, lintegral_smul_measure, lintegral_map (measurable_dualColumnGaussian ϱ)
      hemb.measurable, ← lintegral_inv_eq_self (μ := μU) (fun y ↦ dualColumnGaussian ϱ y.val)] at h1
    simpa only [Subgroup.coe_inv, μU, lintegral_dualColumnGaussian_inv_besselUVolume, mul_one,
      smul_eq_mul] using h1
  rw [hη_eq, hd_eq, one_smul]

end TauCeti
