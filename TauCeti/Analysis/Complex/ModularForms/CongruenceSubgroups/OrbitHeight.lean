/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.QuotientMeasure
public import TauCeti.NumberTheory.Modular.OrbitHeight

/-!
# The distribution of the height on `Γ \ ℍ`

The part of `SL(2, ℤ) \ ℍ` above height `1` is the cusp `{|x| ≤ 1/2, y > 1}` with the measure
`dx dy / y²`, on which the height `H` of an orbit is `y`. So the height is distributed there as
`dy / y²`. For `Γ ≤ SL(2, ℤ)`, the quotient `Γ \ ℍ` covers this cusp `[SL(2, ℤ) : ±Γ]` times, and
the hyperbolic measure `μ_Γ` satisfies

`∫_{H > 1} φ(H) dμ_Γ = [SL(2, ℤ) : ±Γ] ∫_1^∞ φ(y) dy / y²`.

where the index may be infinite. The formula treats all cusps of `Γ \ ℍ` at once: for `Γ` of finite
index, a cusp of width `w` contributes `w`, and the widths add up to the index.

## Main results

* `Subgroup.setLIntegral_comp_quotientOrbitHeight_eq_card_mul`: the formula above, for every `Γ` and
  every measurable `φ ≥ 0`, with the index counted in `ℕ∞` in the image of `SL(2, ℤ)` in
  `PSL(2, ℝ)`.
* `Subgroup.setLIntegral_comp_quotientOrbitHeight_eq_index_mul`: the formula for `Γ` of finite
  index, with the natural number `[SL(2, ℤ) : ±Γ]`.
-/

public section

open MeasureTheory MulAction Set TauCeti.ModularGroup UpperHalfPlane
open scoped ENNReal MatrixGroups Modular

namespace Subgroup

variable (Γ : Subgroup SL(2, ℤ))

/-- **The distribution of the height on `Γ \ ℍ` above height `1`.** For a measurable `φ ≥ 0`, the
integral of `φ (H)` over the part `H > 1` of `Γ \ ℍ`, where `H` is the height, is
`∫_1^∞ φ(y) dy / y²` times the index, counted in `ℕ∞`, of the image of `Γ` in that of `SL(2, ℤ)` in
`PSL(2, ℝ)`. -/
theorem setLIntegral_comp_quotientOrbitHeight_eq_card_mul {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x in {x | 1 < Γ.quotientOrbitHeight x}, φ (Γ.quotientOrbitHeight x) ∂Γ.quotientVolume =
      ENat.card (psl2zToPSL2R.range ⧸ (Γ.map sl2zToPSL2R).subgroupOf psl2zToPSL2R.range) *
        ∫⁻ y in Ioi 1, ENNReal.ofReal (y ^ 2)⁻¹ * φ y := by
  set ψ : ℝ → ℝ≥0∞ := (Ioi 1).indicator φ
  have hψ : Measurable ψ := hφ.indicator measurableSet_Ioi
  have hmeas : MeasurableSet {x | 1 < Γ.quotientOrbitHeight x} :=
    (isOpen_lt continuous_const Γ.continuous_quotientOrbitHeight).measurableSet
  have hinv (g : psl2zToPSL2R.range) (z : ℍ) : ψ (orbitHeight (g • z)) = ψ (orbitHeight z) := by
    obtain ⟨_, γ, rfl⟩ := g
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective γ
    rw [Subgroup.smul_def, UpperHalfPlane.psl2zToPSL2R_smul]
    exact congrArg ψ (orbitHeight_smul γ z)
  -- The integral over the standard fundamental domain of `PSL(2, ℤ)`.
  have hone : ∫⁻ z in (_root_.ModularGroup.fdo : Set ℍ), ψ (orbitHeight z) =
      ∫⁻ y in Ioi 1, ENNReal.ofReal (y ^ 2)⁻¹ * φ y := by
    have hset : {z : ℍ | z.re ∈ Icc (-(1 / 2) : ℝ) (1 / 2) ∧ 1 < z.im} = {z | 1 < z.im} ∩ 𝒟 := by
      ext z
      have hz : 1 < z.im → 1 ≤ Complex.normSq z := fun h ↦ by
        rw [Complex.normSq_apply]
        nlinarith [mul_self_nonneg (z : ℂ).re, UpperHalfPlane.coe_im z]
      simp only [mem_ofPred_eq, mem_inter_iff, _root_.ModularGroup.fd, mem_Icc, ← abs_le]
      tauto
    rw [← setLIntegral_congr _root_.ModularGroup.fd_ae_eq_fdo]
    calc ∫⁻ z in 𝒟, ψ (orbitHeight z)
        = ∫⁻ z in 𝒟, {z : ℍ | 1 < z.im}.indicator (fun z ↦ φ z.im) z :=
          setLIntegral_congr_fun _root_.ModularGroup.isClosed_fd.measurableSet fun z hz ↦ by
            simp only [ψ, indicator, orbitHeight_eq_im_of_mem_fd hz, mem_Ioi, mem_ofPred_eq]
      _ = ∫⁻ z in {z : ℍ | z.re ∈ Icc (-(1 / 2) : ℝ) (1 / 2) ∧ 1 < z.im}, φ z.im := by
          rw [setLIntegral_indicator
            (isOpen_lt continuous_const UpperHalfPlane.continuous_im).measurableSet, hset]
      _ = ∫⁻ y in Ioi 1, ENNReal.ofReal (y ^ 2)⁻¹ * φ y := by
          rw [setLIntegral_setOf_re_mem_and_lt_im measurableSet_Icc zero_le_one
            (φ := fun z ↦ φ z.im)
              (hφ.comp UpperHalfPlane.continuous_im.measurable).aemeasurable]
          refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
          have hy0 : 0 < y := one_pos.trans hy
          norm_num [ofComplex_apply_of_im_pos, hy0]
  obtain ⟨s, -, -, hs⟩ := exists_isFundamentalDomain (Γ.map sl2zToPSL2R)
  calc ∫⁻ x in {x | 1 < Γ.quotientOrbitHeight x}, φ (Γ.quotientOrbitHeight x) ∂Γ.quotientVolume
      = ∫⁻ x, ψ (Γ.quotientOrbitHeight x) ∂Γ.quotientVolume := by
        rw [← lintegral_indicator hmeas]
        refine lintegral_congr fun x ↦ ?_
        simp only [ψ, ← indicator_comp_right, Set.preimage, mem_Ioi, Function.comp_def]
    _ = ∫⁻ z in s, ψ (orbitHeight z) := by
        simpa only [Function.comp_apply, quotientOrbitHeight_mk] using
          Γ.lintegral_quotientVolume hs
            (hψ.comp Γ.continuous_quotientOrbitHeight.measurable).aemeasurable
    _ = ENat.card (psl2zToPSL2R.range ⧸ (Γ.map sl2zToPSL2R).subgroupOf psl2zToPSL2R.range) *
          ∫⁻ z in (_root_.ModularGroup.fdo : Set ℍ), ψ (orbitHeight z) :=
        isFundamentalDomain_fdo_psl2zToPSL2RRange.setLIntegral_eq_card_mul_of_le hs
          Γ.map_sl2zToPSL2R_le_range_psl2zToPSL2R hinv
    _ = _ := by rw [hone]

/-- **The distribution of the height on `Γ \ ℍ` above height `1`, for `Γ` of finite index**: for a
measurable `φ ≥ 0`, the integral of `φ (H)` over the part `H > 1` of `Γ \ ℍ`, where `H` is the
height, is `[SL(2, ℤ) : ±Γ] ∫_1^∞ φ(y) dy / y²`. -/
theorem setLIntegral_comp_quotientOrbitHeight_eq_index_mul [Γ.FiniteIndex] {φ : ℝ → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ x in {x | 1 < Γ.quotientOrbitHeight x}, φ (Γ.quotientOrbitHeight x) ∂Γ.quotientVolume =
      Γ.withCenter.index * ∫⁻ y in Ioi 1, ENNReal.ofReal (y ^ 2)⁻¹ * φ y := by
  rw [Γ.setLIntegral_comp_quotientOrbitHeight_eq_card_mul hφ, ENat.card_eq_coe_natCard,
    ENat.toENNReal_coe, ← Subgroup.index, ← relIndex, relIndex_map_sl2zToPSL2R]

end Subgroup
