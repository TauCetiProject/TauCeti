/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Frame.Fiber
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.GramSection.Measure
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.System
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Haar.TotalMass

/-!
# The mean value inequality over the Gram matrix of two frames

Let `J = splitGram ϱ (middleGram 1)` on the index type `BesselIndex ϱ κ`, of size `N`, let
`γ_Z = TauCeti.besselGramSection k Z` be the Gram section on the open cell, and let
`R⁰ = U⁰ ι(U(κ))` be the fixer of the Bessel frame, with the measure `ds = du dh`, where `du` is
`TauCeti.besselU0Volume ϱ κ 1` and `dh` a Haar probability measure `μ` on `U(κ)`. For every
measurable `f ≥ 0` on `U(J)`,

`∫_Ω c g(Z)^(m-1) ∫_{R⁰} ∫_{R⁰} f(s' γ_Z s) ds ds' dZ ≤ (vol U(N))⁻¹ ∫ f dg`,

where `Ω` is the open cell, `g(Z) = TauCeti.gramDisc 1 Z`, `m = |κ|`,
`c = TauCeti.besselOpenCellConstant ϱ m`, and `dg` is the Cayley measure on `U(J)` built from
Lebesgue measure on skew-Hermitian matrices, reindexed along an enumeration `e` of the index type.

The proof writes the left side as the integral of `g ↦ ∫ f(g s) ds` against
`TauCeti.besselGramSectionMeasure k μ`, that is, as an integral of `f` against the convolution of
that measure with `ds`. That measure lies below the fibre measure of the Gram map at the Bessel
frame (`TauCeti.isLeFiberMeasure_besselGramSectionMeasure`), so its convolution with `ds` is at
most a constant times the Cayley measure (`TauCeti.mconv_besselU0Volume_mconv_splitInclusion_le`).

## Main results

* `TauCeti.lintegral_besselGramSection_le`: the inequality with the density
  `2^(-ϱ) π^m g(Z)^(m-1) / (m-1)!` and the constant `(2^(ϱ+1) vol U(m))⁻¹`.
* `TauCeti.lintegral_besselOpenCellConstant_mul_le`: the inequality with the weight
  `c g(Z)^(m-1)` and the constant `(vol U(N))⁻¹`.

## References

* Adapted from `New.RealPlace.lintegral_gramSection_le` in
  `src/New/Spanning/Bessel/MeanValue.lean` of leanprover-community/riemann-hypothesis at
  `bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, Copyright
  2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean), with the measure on
  `U(J)` the Cayley measure and the measure on `U⁰` the measure of its free entries.
-/

public section

open Matrix Matrix.unitaryGroupOf MeasureTheory Set Fin TauCeti.Matrix
open scoped ENNReal Real Nat

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "J" => splitGram ϱ (middleGram (κ := κ) (1 : ℂ))
local notation "M" => Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) ℂ
local notation "ℚ₀" => besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)) × unitaryGroup κ ℂ

variable [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)))]
  [BorelSpace (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)))]
  [MeasurableSpace (unitaryGroup κ ℂ)] [BorelSpace (unitaryGroup κ ℂ)]

/-- **The mean value inequality against the Cayley measure.** For a Haar probability measure `μ`
on `U(κ)` and measurable `f ≥ 0` on `U(J)`, the integral over the open cell of
`2^(-ϱ) π^m g(Z)^(m-1) / (m-1)!` times `∫∫ f(s' γ_Z s) ds ds'`, with `ds` the measure `du dh` on
`U⁰ × U(κ)`, is at most `(2^(ϱ+1) vol U(m))⁻¹` times the integral of `f` against the Cayley
measure, `m = |κ|`. -/
theorem lintegral_besselGramSection_le {N : ℕ} (e : BesselIndex ϱ κ ≃ Fin N) (k : κ)
    (μ : Measure (unitaryGroup κ ℂ)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] {f : unitaryGroupOf J → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ Z in besselOpenCell ℂ ϱ, ENNReal.ofReal (π ^ Fintype.card κ *
        gramDisc 1 Z ^ (Fintype.card κ - 1) / (Fintype.card κ - 1)! / 2 ^ ϱ) *
        ∫⁻ q' : ℚ₀, ∫⁻ q : ℚ₀, f (q'.1.val * splitInclusion ϱ 1 q'.2 * besselGramSection k Z *
          (q.1.val * splitInclusion ϱ 1 q.2)) ∂(besselU0Volume ϱ κ 1).prod μ
          ∂(besselU0Volume ϱ κ 1).prod μ ≤
      (2 ^ (ϱ + 1) * ENNReal.ofReal (unitaryGroupVolume (Fintype.card κ)))⁻¹ *
        ∫⁻ g, f g ∂cayleyMeasure J
          ((skewHermitianLebesgue N).map (reindexSkewAdjoint ℝ e.symm)) := by
  have hsec : Measurable fun p : M × ℚ₀ ↦
      p.2.1.val * splitInclusion ϱ 1 p.2.2 * besselGramSection k p.1 :=
    (Continuous.measurable (by fun_prop)).mul ((measurable_besselGramSection k).comp measurable_fst)
  have hfix : Measurable fun q : ℚ₀ ↦ q.1.val * splitInclusion ϱ 1 q.2 :=
    Continuous.measurable (by fun_prop)
  have hmconv : (besselU0Volume ϱ κ 1).map Subtype.val ∗ₘ μ.map (splitInclusion ϱ 1) =
      ((besselU0Volume ϱ κ 1).prod μ).map fun q : ℚ₀ ↦ q.1.val * splitInclusion ϱ 1 q.2 := by
    rw [Measure.mconv, Measure.map_prod_map _ _ (Continuous.measurable (by fun_prop))
      (continuous_splitInclusion ϱ 1).measurable, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hle := mconv_besselU0Volume_mconv_splitInclusion_le e
    (by simpa only [besselFrameMatrix_eq_submatrix] using
      isLeFiberMeasure_besselGramSectionMeasure k μ) μ
  have hdens : Measurable fun p : M × ℚ₀ ↦ ENNReal.ofReal (π ^ Fintype.card κ *
      gramDisc 1 p.1 ^ (Fintype.card κ - 1) / (Fintype.card κ - 1)! / 2 ^ ϱ) :=
    (Continuous.measurable (by simp only [gramDisc_def]; fun_prop)).ennreal_ofReal
  have hin : Measurable fun g : unitaryGroupOf J ↦ ∫⁻ q : ℚ₀, f (g *
      (q.1.val * splitInclusion ϱ 1 q.2)) ∂(besselU0Volume ϱ κ 1).prod μ :=
    Measurable.lintegral_prod_right' (f := fun p : unitaryGroupOf J × ℚ₀ ↦
      f (p.1 * (p.2.1.val * splitInclusion ϱ 1 p.2.2)))
      (hf.comp (Continuous.measurable (by fun_prop)))
  have hcomp : Measurable fun p : M × ℚ₀ ↦ ∫⁻ q : ℚ₀, f (p.2.1.val * splitInclusion ϱ 1 p.2.2 *
      besselGramSection k p.1 * (q.1.val * splitInclusion ϱ 1 q.2))
        ∂(besselU0Volume ϱ κ 1).prod μ := hin.comp hsec
  calc
    _ = ∫⁻ g, ∫⁻ q : ℚ₀, f (g * (q.1.val * splitInclusion ϱ 1 q.2)) ∂(besselU0Volume ϱ κ 1).prod μ
          ∂besselGramSectionMeasure k μ := by
      rw [besselGramSectionMeasure_def, lintegral_map hin hsec,
        lintegral_withDensity_eq_lintegral_mul _ hdens hcomp,
        lintegral_prod _ (hdens.mul hcomp).aemeasurable]
      exact lintegral_congr fun Z ↦
        (lintegral_const_mul _ (hcomp.comp measurable_prodMk_left)).symm
    _ = ∫⁻ g, f g ∂(besselGramSectionMeasure k μ ∗ₘ
          ((besselU0Volume ϱ κ 1).map Subtype.val ∗ₘ μ.map (splitInclusion ϱ 1))) := by
      rw [hmconv, Measure.lintegral_mconv hf]
      refine lintegral_congr fun g ↦ ?_
      exact (lintegral_map (hf.comp (measurable_const_mul g)) hfix).symm
    _ ≤ _ := by
      grw [hle, lintegral_smul_measure, smul_eq_mul]

/-- **The mean value inequality over the Gram matrix of two frames.** For a Haar probability
measure `μ` on `U(κ)` and measurable `f ≥ 0` on `U(J)`, the integral over the open cell of
`c g(Z)^(m-1) ∫∫ f(s' γ_Z s) ds ds'`, with `c = TauCeti.besselOpenCellConstant ϱ m`, `m = |κ|`
and `ds` the measure `du dh` on `U⁰ × U(κ)`, is at most `(vol U(N))⁻¹` times the integral of `f`
against the Cayley measure. -/
theorem lintegral_besselOpenCellConstant_mul_le {N : ℕ} (e : BesselIndex ϱ κ ≃ Fin N) (k : κ)
    (μ : Measure (unitaryGroup κ ℂ)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] {f : unitaryGroupOf J → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ Z in besselOpenCell ℂ ϱ, ENNReal.ofReal (besselOpenCellConstant ϱ (Fintype.card κ) *
        gramDisc 1 Z ^ (Fintype.card κ - 1)) *
        ∫⁻ q' : ℚ₀, ∫⁻ q : ℚ₀, f (q'.1.val * splitInclusion ϱ 1 q'.2 * besselGramSection k Z *
          (q.1.val * splitInclusion ϱ 1 q.2)) ∂(besselU0Volume ϱ κ 1).prod μ
          ∂(besselU0Volume ϱ κ 1).prod μ ≤
      (ENNReal.ofReal (unitaryGroupVolume N))⁻¹ * ∫⁻ g, f g ∂cayleyMeasure J
        ((skewHermitianLebesgue N).map (reindexSkewAdjoint ℝ e.symm)) := by
  have hN : N = Fintype.card κ + (2 * ϱ + 1) := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at h
    lia
  have hk := unitaryGroupVolume_pos (Fintype.card κ)
  have hr := unitaryGroupVolume_pos N
  let c : ℝ := 2 ^ (ϱ + 1) * unitaryGroupVolume (Fintype.card κ) / unitaryGroupVolume N
  have hc : 0 < c := by positivity
  have h2 : (2 : ℝ≥0∞) ^ (ϱ + 1) = ENNReal.ofReal (2 ^ (ϱ + 1)) := by
    rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  have hconst : ENNReal.ofReal c *
      (2 ^ (ϱ + 1) * ENNReal.ofReal (unitaryGroupVolume (Fintype.card κ)))⁻¹ =
        (ENNReal.ofReal (unitaryGroupVolume N))⁻¹ := by
    rw [h2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_inv_of_pos hr, ← ENNReal.ofReal_mul hc.le]
    congr 1
    simp only [c]
    field_simp
  calc
    _ = ENNReal.ofReal c * ∫⁻ Z in besselOpenCell ℂ ϱ, ENNReal.ofReal (π ^ Fintype.card κ *
        gramDisc 1 Z ^ (Fintype.card κ - 1) / (Fintype.card κ - 1)! / 2 ^ ϱ) *
        ∫⁻ q' : ℚ₀, ∫⁻ q : ℚ₀, f (q'.1.val * splitInclusion ϱ 1 q'.2 * besselGramSection k Z *
          (q.1.val * splitInclusion ϱ 1 q.2)) ∂(besselU0Volume ϱ κ 1).prod μ
          ∂(besselU0Volume ϱ κ 1).prod μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun Z ↦ ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, besselOpenCellConstant_def, ← hN]
      congr 2
      simp only [c]
      field_simp
      ring
    _ ≤ _ := by
      grw [lintegral_besselGramSection_le e k μ hf, ← mul_assoc, hconst]

end TauCeti
