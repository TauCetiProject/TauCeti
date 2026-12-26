/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Carleson.Area.Functional
public import TauCeti.MeasureTheory.Measure.Carleson.Basic
public import TauCeti.MeasureTheory.Measure.Doubling
import TauCeti.Data.Set.Lattice.Succ
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Measure.Carleson.Duality.Layers
import TauCeti.MeasureTheory.Measure.Carleson.Duality.Remainder

/-!
# The duality inequality for tent spaces

Let `μ` be a locally finite doubling measure with constant `D` on a pseudometric space `X` with
measurable open sets. For functions `F` and `G` on `X × ℝ` with a.e. measurable `‖F ·‖ₑ` and
`‖G ·‖ₑ`, let `A(F)` be the area functional of `F` of aperture `1`, and let `‖ν_G‖_C` be the
Carleson norm of the measure `ν_G` with density `‖G‖ₑ²` with respect to `dμ dt / t`. The main result
is the inequality

`∫∫ ‖F‖ₑ ‖G‖ₑ dμ dt / t ≤ 16 * D³ * ‖ν_G‖_C^(1/2) * ∫ A(F) dμ`

of Coifman, Meyer and Stein. So `‖F‖ₑ ‖G‖ₑ` has a finite integral if `∫ A(F) dμ < ∞`, which is the
condition `F ∈ T¹₂`, and `‖ν_G‖_C < ∞`, which is the condition `G ∈ T^∞₂`. The number
`‖ν_G‖_C^(1/2)` is the supremum of the Carleson functional `C(G)`
(`MeasureTheory.Measure.iSup_carlesonFunctional_eq_carlesonNorm_rpow`).

For the levels `2ᵏ`, `k ∈ ℤ`, let `T_k` be the tent over the maximal enlargement of
`{A(F) > 2ᵏ}`. The upper half-space is the union of the layers `T_k \ T_{k+1}`, the intersection of
all `T_k`, and the complement of their union. The last two sets do not contribute to the integral,
and the integrals over the layers are summed.

## Main result

* `TauCeti.IsDoubling.lintegral_enorm_mul_enorm_le_carlesonNorm_rpow_mul_lintegral_areaFunctional`:
  the duality inequality.

## References

* R. R. Coifman, Y. Meyer, E. M. Stein, *Some new function spaces and their applications to
  harmonic analysis*, J. Funct. Anal. **62** (1985), 304–335.
-/

public section

open MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {E E' : Type*} [ENorm E] [ENorm E']

namespace TauCeti.IsDoubling

variable [IsLocallyFiniteMeasure μ] {D : ℝ≥0}

/-- The sum of the integrals over the layers between the tents for the levels `2ᵏ`, `k ∈ ℤ`. -/
private lemma tsum_setLIntegral_layer_le (hD : IsDoubling μ D) {F : X × ℝ → E} {G : X × ℝ → E'}
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) μ.upperHalfSpaceMeasure)
    (hG : AEMeasurable (fun p => ‖G p‖ₑ) μ.upperHalfSpaceMeasure)
    (hA : Measurable (μ.areaFunctional 1 F)) :
    ∑' k : ℤ, ∫⁻ p in tent (maximalEnlargement μ {x | 2 ^ k < μ.areaFunctional 1 F x}) \
      tent (maximalEnlargement μ {x | 2 ^ (k + 1) < μ.areaFunctional 1 F x}),
        ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure ≤
      16 * D ^ 3 * (μ.squareFunctionMeasure G).carlesonNorm μ ^ (1 / 2 : ℝ) *
        ∫⁻ x, μ.areaFunctional 1 F x ∂μ := by
  set N := (μ.squareFunctionMeasure G).carlesonNorm μ ^ (1 / 2 : ℝ)
  have hsum := tsum_zpow_mul_measure_inter_le_setLIntegral_rpow (μ := μ) (S := univ) (N := 2)
    (p := 1) hA.aemeasurable one_pos ENNReal.one_lt_two
  simp only [ENNReal.rpow_one, univ_inter, Measure.restrict_univ, ENNReal.one_sub_inv_two,
    inv_inv] at hsum
  have hlayer (k : ℤ) :
      ∫⁻ p in tent (maximalEnlargement μ {x | 2 ^ k < μ.areaFunctional 1 F x}) \
        tent (maximalEnlargement μ {x | 2 ^ (k + 1) < μ.areaFunctional 1 F x}),
          ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure ≤
        8 * D ^ 3 * N * (2 ^ k * μ {x | 2 ^ k < μ.areaFunctional 1 F x}) :=
    calc _ ≤ 2 * D * N * (2 ^ (k + 1) *
          μ (maximalEnlargement μ {x | 2 ^ k < μ.areaFunctional 1 F x})) :=
          hD.setLIntegral_enorm_mul_enorm_tent_sdiff_le hF hG _ _
      _ ≤ 2 * D * N * (2 ^ (k + 1) * (2 * D ^ 2 * μ {x | 2 ^ k < μ.areaFunctional 1 F x})) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (hD.measure_maximalEnlargement_le _))
      _ = 8 * D ^ 3 * N * (2 ^ k * μ {x | 2 ^ k < μ.areaFunctional 1 F x}) := by
          rw [ENNReal.zpow_add two_ne_zero ENNReal.ofNat_ne_top, zpow_one]
          ring
  calc _ ≤ ∑' k : ℤ, 8 * D ^ 3 * N * (2 ^ k * μ {x | 2 ^ k < μ.areaFunctional 1 F x}) :=
        tsum_le_tsum hlayer
    _ ≤ 8 * D ^ 3 * N * (2 * ∫⁻ x, μ.areaFunctional 1 F x ∂μ) := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul' le_rfl hsum
    _ = 16 * D ^ 3 * N * ∫⁻ x, μ.areaFunctional 1 F x ∂μ := by ring

/-- If `D ≠ 0` and `N * I = ∞`, then the bound `16 * D ^ 3 * N ^ (1 / 2) * I` is infinite. -/
private lemma mul_rpow_half_mul_eq_top (hD : D ≠ 0) {N I : ℝ≥0∞} (h : N * I = ∞) :
    16 * D ^ 3 * N ^ (1 / 2 : ℝ) * I = ∞ := by
  have hpos : (0 : ℝ) < 1 / 2 := by norm_num
  have htop : N ^ (1 / 2 : ℝ) * I = ∞ := by
    simpa only [ENNReal.mul_eq_top, ne_eq, ENNReal.rpow_eq_zero_iff_of_pos hpos,
      ENNReal.rpow_eq_top_iff_of_pos hpos] using h
  rw [mul_assoc (16 * (D : ℝ≥0∞) ^ 3), htop,
    ENNReal.mul_top (mul_ne_zero (by norm_num) (pow_ne_zero 3 (ENNReal.coe_ne_zero.2 hD)))]

/-- **The duality inequality for tent spaces** (Coifman–Meyer–Stein). Let `μ` be a locally finite
doubling measure with constant `D` on a space with measurable open sets, and let `‖F ·‖ₑ` and
`‖G ·‖ₑ` be a.e. measurable for `μ.upperHalfSpaceMeasure`, which is `dμ dt / t`. Then the integral
of `‖F ·‖ₑ * ‖G ·‖ₑ` is at most `16 * D³ * ‖ν_G‖_C^(1/2)` times the integral of the area functional
of `F` of aperture `1`, where `‖ν_G‖_C` is the Carleson norm of the measure
`μ.squareFunctionMeasure G` with density `‖G ·‖ₑ²`. -/
theorem lintegral_enorm_mul_enorm_le_carlesonNorm_rpow_mul_lintegral_areaFunctional
    (hD : IsDoubling μ D) {F : X × ℝ → E} {G : X × ℝ → E'}
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) μ.upperHalfSpaceMeasure)
    (hG : AEMeasurable (fun p => ‖G p‖ₑ) μ.upperHalfSpaceMeasure) :
    ∫⁻ p, ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure ≤
      16 * D ^ 3 * (μ.squareFunctionMeasure G).carlesonNorm μ ^ (1 / 2 : ℝ) *
        ∫⁻ x, μ.areaFunctional 1 F x ∂μ := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  have : μ.IsOpenPosMeasure := hD.isOpenPosMeasure hμ
  have : SecondCountableTopology X := secondCountableTopology_of_isDoubling hD
  have hA : Measurable (μ.areaFunctional 1 F) :=
    Measure.measurable_areaFunctional measurable_dist 1 F
  by_cases hN : (μ.squareFunctionMeasure G).carlesonNorm μ * ∫⁻ x, μ.areaFunctional 1 F x ∂μ = ∞
  · -- The right side is infinite, because a doubling constant of a nonzero measure is at least `1`.
    exact le_top.trans_eq
      (mul_rpow_half_mul_eq_top (one_pos.trans_le (hD.one_le hμ)).ne' hN).symm
  let T (k : ℤ) : Set (X × ℝ) := tent (maximalEnlargement μ {x | 2 ^ k < μ.areaFunctional 1 F x})
  have hT : Antitone T := fun i j hij => tent_mono <| maximalEnlargement_mono fun x hx => by
    rw [mem_ofPred_eq] at hx ⊢
    exact (ENNReal.zpow_le_of_le one_le_two hij).trans_lt hx
  have hlayers := hT.iUnion_eq_iInter_union_iUnion_sdiff_succ
  simp only [Order.succ_eq_add_one] at hlayers
  have hcover : (⋃ k, T k)ᶜ ∪ ((⋂ k, T k) ∪ ⋃ k, T k \ T (k + 1)) = univ := by
    rw [← hlayers, compl_union_self]
  have hout : ∫⁻ p in (⋃ k, T k)ᶜ, ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure = 0 := by
    refine ENNReal.lintegral_mul_eq_zero_of_lintegral_rpow_eq_zero (g := fun p => ‖G p‖ₑ)
      zero_le_two hF.restrict ?_
    simp_rw [ENNReal.rpow_two]
    exact Measure.setLIntegral_enorm_sq_compl_iUnion_tent_eq_zero hD.measure_ball_ne_top F
  have hin : ∫⁻ p in ⋂ k, T k, ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure = 0 := by
    simp_rw [mul_comm ‖F _‖ₑ]
    refine ENNReal.lintegral_mul_eq_zero_of_lintegral_rpow_eq_zero (g := fun p => ‖F p‖ₑ)
      zero_le_two hG.restrict ?_
    simp_rw [ENNReal.rpow_two]
    rw [← Measure.squareFunctionMeasure_apply μ G (s := ⋂ k, T k)
      (MeasurableSet.iInter fun k => measurableSet_tent _).nullMeasurableSet]
    exact hD.measure_iInter_tent_maximalEnlargement_eq_zero hA.aemeasurable hN
  calc ∫⁻ p, ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure
      = ∫⁻ p in univ, ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure := (setLIntegral_univ _).symm
    _ ≤ ∫⁻ p in (⋃ k, T k)ᶜ, ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure +
          (∫⁻ p in ⋂ k, T k, ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure +
            ∑' k, ∫⁻ p in T k \ T (k + 1), ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure) :=
        (lintegral_mono_set hcover.superset).trans <| (lintegral_union_le _ _ _).trans <|
          add_le_add le_rfl <| (lintegral_union_le _ _ _).trans <|
            add_le_add le_rfl (lintegral_iUnion_le _ _)
    _ ≤ _ := by
        rw [hout, hin, zero_add, zero_add]
        exact tsum_setLIntegral_layer_le hD hF hG hA

end TauCeti.IsDoubling
