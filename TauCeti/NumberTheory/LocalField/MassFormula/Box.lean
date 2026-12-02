/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.LocalFieldScaling
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.LinearAlgebra.Matrix.MulVec
import TauCeti.NumberTheory.LocalField.Haar.Character
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RingTheory.Valuation.ValuativeRel.ResidueCard

/-!
# Diagonal images of the integer box

`TauCeti.image_diagonal_mulVec_integerBox` describes diagonal images of `TauCeti.integerBox`
coordinatewise using `Matrix.image_diagonal_mulVec_univ_pi`. The one-dimensional formula
`MeasureTheory.Measure.addHaar_setOf_valuation_le_uniformizer_zpow` then gives
`MeasureTheory.Measure.addHaarMeasure_image_diagonal_integerBox`, including negative exponents.
-/

public section

open Set ValuativeRel MeasureTheory
open scoped ENNReal NNReal Pointwise

namespace TauCeti

/-- Scalars with equal valuations define the same scalar multiple of the integer ring. -/
theorem valuation_smul_integerRing_eq {K : Type*} [Field K] [ValuativeRel K] {a b : K}
    (h : valuation K a = valuation K b) :
    a • (𝒪[K] : Set K) = b • (𝒪[K] : Set K) := by
  by_cases hb : b = 0
  · have ha : a = 0 := (valuation K).zero_iff.mp (by rw [h, hb, map_zero])
    rw [ha, hb]
  · have ha : a ≠ 0 := (valuation K).ne_zero_iff.mp (h.trans_ne ((valuation K).ne_zero_iff.mpr hb))
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ ha, Set.mem_smul_set_iff_inv_smul_mem₀ hb]
    simp only [SetLike.mem_coe, Valuation.mem_integer_iff, smul_eq_mul, map_mul, map_inv₀, h]

variable {K ι : Type*} [Field K] [ValuativeRel K] [Fintype ι] [DecidableEq ι]

/-- If the `i`-th diagonal entry has the valuation of `π ^ e i`, the image of
`integerBox K ι` has `i`-th factor `π ^ e i • 𝒪[K]`. -/
theorem image_diagonal_mulVec_integerBox {d : ι → K} {π : K} {e : ι → ℤ}
    (hd : ∀ i, valuation K (d i) = valuation K π ^ e i) :
    (Matrix.diagonal d).mulVec '' integerBox K ι =
      univ.pi (fun i ↦ π ^ e i • (𝒪[K] : Set K)) := by
  rw [integerBox_def, Matrix.image_diagonal_mulVec_univ_pi]
  refine Set.pi_congr rfl fun i _ ↦ ?_
  apply valuation_smul_integerRing_eq
  simpa only [map_zpow₀] using hd i

variable [TopologicalSpace K] [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- For an additive Haar measure, a diagonal image of `integerBox K ι` has
`(Nat.card 𝓀[K]) ^ (-∑ i, e i)` times its volume, where `e i` is the exponent of the
uniformizer `ϖ` in the valuation of the `i`-th diagonal entry. -/
theorem _root_.MeasureTheory.Measure.addHaarMeasure_image_diagonal_integerBox
    (μ : Measure (ι → K)) [μ.IsAddHaarMeasure]
    {d : ι → K} {ϖ : 𝒪[K]} {e : ι → ℤ} (hϖ : Irreducible ϖ)
    (hd : ∀ i, valuation K (d i) = valuation K (ϖ : K) ^ e i) :
    μ ((Matrix.diagonal d).mulVec '' integerBox K ι) =
      (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-∑ i, e i) * μ (integerBox K ι) := by
  have hϖ₀ : (ϖ : K) ≠ 0 := Subtype.coe_ne_coe.mpr hϖ.ne_zero
  let s (i : ι) : Set K := (ϖ : K) ^ e i • (𝒪[K] : Set K)
  have himage : Set.image (Matrix.diagonal d).mulVec (integerBox K ι) = univ.pi s :=
    image_diagonal_mulVec_integerBox hd
  have hs (i : ι) : IsOpen (s i) :=
    Valuation.isOpen_integer.smul₀ (zpow_ne_zero _ hϖ₀)
  let ν : Measure K := Measure.addHaarMeasure (integerPositiveCompacts K)
  have : ν.IsAddHaarMeasure := Measure.isAddHaarMeasure_addHaarMeasure _
  let ρ : Measure (ι → K) := Measure.pi fun _ : ι ↦ ν
  have : ρ.IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have hν : ν (𝒪[K] : Set K) = 1 := by
    rw [← coe_integerPositiveCompacts]
    exact Measure.addHaarMeasure_self
  have hfactor (i : ι) : ν (s i) = (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-e i) := by
    have hball : s i = {x | valuation K x ≤ uniformizer K ^ e i} := by
      dsimp only [s]
      rw [smul_integer_eq_setOf_normalizedAbsoluteValue_le]
      simp only [normalizedAbsoluteValue_le_normalizedAbsoluteValue_iff, map_zpow₀ (valuation K),
        valuation_eq_uniformizer_of_irreducible hϖ]
    rw [hball, Measure.addHaar_setOf_valuation_le_uniformizer_zpow, hν, mul_one]
  have hq : (Nat.card 𝓀[K] : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr (natCard_residueField_ne_zero K)
  have hρ : ρ (univ.pi s) = (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-∑ i, e i) := by
    dsimp only [ρ]
    rw [Measure.pi_pi, ← Finset.sum_neg_distrib]
    simp only [hfactor]
    simp only [← ENNReal.coe_natCast, ← ENNReal.coe_zpow hq, ← ENNReal.ofNNReal_finsetProd,
      Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (IsUnit.mk0 _ hq)]
  have hbox : ρ (integerBox K ι) = 1 := by
    simp only [ρ, integerBox_def, Measure.pi_pi, hν, Finset.prod_const_one]
  rw [himage,
    Measure.measure_isAddHaarMeasure_eq_smul_of_isOpen μ ρ
      (isOpen_set_pi finite_univ fun i _ ↦ hs i),
    Measure.measure_isAddHaarMeasure_eq_smul_of_isOpen μ ρ isOpen_integerBox,
    hρ, hbox]
  simp only [ENNReal.smul_def, smul_eq_mul, mul_one]
  exact mul_comm _ _

end TauCeti
