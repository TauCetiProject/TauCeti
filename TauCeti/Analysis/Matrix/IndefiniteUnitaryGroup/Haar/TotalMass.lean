/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Gram.Polar
public import TauCeti.MeasureTheory.Measure.HermitianMatrix.GramDensity
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The total mass of the Cayley measure of `U(n)`

Let `μ^c` be the Cayley measure (`Matrix.unitaryGroupOf.cayleyMeasure`) on the compact unitary
group `U(n) = Matrix.unitaryGroupOf 1` of the identity form, built from the Lebesgue measure
`TauCeti.skewHermitianLebesgue n` of skew-Hermitian matrices. Its total mass is
`vol U(n) = ∏_{1 ≤ i ≤ n} 2 π ^ i / (i - 1)!` (`TauCeti.unitaryGroupVolume`), so the compact-dual
measure `μ^c / vol U(n)` is a probability measure, and by uniqueness of Haar measure it is the
Haar probability measure of `U(n)`.

## Proof

Compute the Lebesgue measure of the set of `Y ∈ M_n(ℂ)` whose Gram matrix `Yᴴ Y` lies in a small
open neighbourhood `S` of `1` in two ways. The density of the Gram map near the identity
(`TauCeti.exists_lintegral_hermitianGram_eq`) gives `(vol U(n) / 2 ^ n) vol(S)`. The polar formula
(`Matrix.IsGramSection.lintegral_eq_of_mul_self_eq_one`), applied to a section of the Gram map
over `S` (`Matrix.exists_isGramSection`), gives `2 ^ (-n) μ^c(U(n)) vol(S)`. Since `S` is open,
nonempty and bounded, `0 < vol(S) < ∞`, and the two expressions give `μ^c(U(n)) = vol U(n)`.

## Main results

* `Matrix.unitaryGroupOf.cayleyMeasure_one_univ`: `μ^c(U(n)) = vol U(n)`.
* `Matrix.unitaryGroupOf.isProbabilityMeasure_inv_smul_cayleyMeasure_one`: `μ^c / vol U(n)` is a
  probability measure.
* `Matrix.unitaryGroupOf.eq_inv_smul_cayleyMeasure_one`: every Haar probability measure on `U(n)`
  is `μ^c / vol U(n)`.

## Provenance

Adapted from `New.isProbabilityMeasure_haarU` in `src/Lib/DiscreteSeries/Haar/TotalMass.lean` of
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), where
the Haar measure is normalised by `vol U(n)` in its definition. The volume of `U(n)` goes back to
L. K. Hua, *Harmonic analysis of functions of several complex variables in the classical domains*,
1963, Chapter III; see also I. G. Macdonald, *The volume of a compact Lie group*, Invent. Math. 56
(1980).
-/

public section

noncomputable section

open MeasureTheory Set TauCeti
open scoped ENNReal

namespace Matrix

namespace unitaryGroupOf

variable {n : ℕ}

/-- The set of `Y` with `Yᴴ * 1 * Y ∈ S` is the preimage of `S` under the Gram map. -/
private theorem preimage_conjTranspose_mul_one_mul_eq
    (S : Set (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ))) :
    (fun Y : Matrix (Fin n) (Fin n) ℂ ↦ Yᴴ * 1 * Y) ⁻¹' ((↑) '' S) = hermitianGram ⁻¹' S := by
  ext Y
  simp only [mem_preimage, mem_image, Matrix.mul_one]
  refine ⟨fun ⟨T, hT, hTY⟩ ↦ ?_, fun h ↦ ⟨_, h, coe_hermitianGram Y⟩⟩
  rwa [show hermitianGram Y = T from Subtype.ext ((coe_hermitianGram Y).trans hTY.symm)]

variable [MeasurableSpace (unitaryGroupOf (1 : Matrix (Fin n) (Fin n) ℂ))]
  [BorelSpace (unitaryGroupOf (1 : Matrix (Fin n) (Fin n) ℂ))]

/-- **The total mass of the Cayley measure of `U(n)`**: the Cayley measure of the unitary group
of the identity form, built from `TauCeti.skewHermitianLebesgue n`, has total mass
`vol U(n) = TauCeti.unitaryGroupVolume n`. -/
theorem cayleyMeasure_one_univ :
    cayleyMeasure (1 : Matrix (Fin n) (Fin n) ℂ) (skewHermitianLebesgue n) univ =
      ENNReal.ofReal (unitaryGroupVolume n) := by
  obtain ⟨W, hW_open, hW_one, hW⟩ := exists_lintegral_hermitianGram_eq n
  obtain ⟨V, σ, hσ, hV_one, -⟩ := exists_isGramSection isHermitian_one (n := Fin n) isUnit_one
  set O := Metric.ball (⟨1, IsSelfAdjoint.one _⟩ :
    selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) 1
  set S := V ∩ W ∩ O
  have hS : IsOpen S := (hσ.isOpen.inter hW_open).inter Metric.isOpen_ball
  have hS_pos : hermitianLebesgue n S ≠ 0 :=
    hS.measure_ne_zero _ ⟨_, ⟨hV_one, hW_one⟩, Metric.mem_ball_self one_pos⟩
  have hS_fin : hermitianLebesgue n S ≠ ∞ :=
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  -- The polar formula for `J = 1` over `S`, with `K = 1`.
  have hpolar := (hσ.mono hS (inter_subset_left.trans inter_subset_left))
    |>.lintegral_eq_of_mul_self_eq_one isHermitian_one (Matrix.mul_one 1) (K := 1) measurable_one
  -- The density of the Gram map near `1`, with `G` the indicator of `S`.
  have hdens := hW (S.indicator 1) (measurable_one.indicator hS.measurableSet)
    (support_indicator_subset.trans (inter_subset_left.trans inter_subset_right))
  rw [preimage_conjTranspose_mul_one_mul_eq] at hpolar
  simp only [Pi.one_apply, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    one_mul] at hpolar
  have hgram : ∫⁻ Y : Matrix (Fin n) (Fin n) ℂ, S.indicator 1 (hermitianGram Y) =
      volume ((hermitianGram : Matrix (Fin n) (Fin n) ℂ → _) ⁻¹' S) := by
    rw [← lintegral_indicator_one (measurable_hermitianGram (l := Fin n) (m := Fin n)
      hS.measurableSet)]
    rfl
  rw [hgram, hpolar, lintegral_indicator_one hS.measurableSet, ENNReal.ofReal_div_of_pos
    (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul,
    mul_assoc] at hdens
  have h2 : (2 : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2' : (2 : ℝ≥0∞) ^ n ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  exact (ENNReal.mul_left_inj hS_pos hS_fin).1
    ((ENNReal.mul_right_inj (ENNReal.inv_ne_zero.2 h2') (ENNReal.inv_ne_top.2 h2)).1 hdens)

/-- **The compact-dual measure of `U(n)` is a probability measure**: the Cayley measure of the
unitary group of the identity form, divided by `vol U(n) = TauCeti.unitaryGroupVolume n`, has total
mass one. -/
theorem isProbabilityMeasure_inv_smul_cayleyMeasure_one :
    IsProbabilityMeasure ((ENNReal.ofReal (unitaryGroupVolume n))⁻¹ •
      cayleyMeasure (1 : Matrix (Fin n) (Fin n) ℂ) (skewHermitianLebesgue n)) := by
  refine ⟨?_⟩
  rw [smul_apply, cayleyMeasure_one_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (unitaryGroupVolume_pos n)).ne'
      ENNReal.ofReal_ne_top]

/-- **The compact-dual measure of `U(n)` is its Haar probability measure**: every left Haar
measure on the unitary group of the identity form with total mass one is the Cayley measure
divided by `vol U(n) = TauCeti.unitaryGroupVolume n`. -/
theorem eq_inv_smul_cayleyMeasure_one
    (μ : Measure (unitaryGroupOf (1 : Matrix (Fin n) (Fin n) ℂ)))
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] :
    μ = (ENNReal.ofReal (unitaryGroupVolume n))⁻¹ •
      cayleyMeasure (1 : Matrix (Fin n) (Fin n) ℂ) (skewHermitianLebesgue n) := by
  have h1 : IsUnit (1 : Matrix (Fin n) (Fin n) ℂ) := isUnit_one
  have := (isClosedEmbedding_val h1).locallyCompactSpace
  have := isProbabilityMeasure_inv_smul_cayleyMeasure_one (n := n)
  have := isHaarMeasure_cayleyMeasure (skewHermitianLebesgue n) isHermitian_one h1
  have : ((ENNReal.ofReal (unitaryGroupVolume n))⁻¹ •
      cayleyMeasure (1 : Matrix (Fin n) (Fin n) ℂ) (skewHermitianLebesgue n)).IsHaarMeasure :=
    Measure.IsHaarMeasure.smul _ (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (unitaryGroupVolume_pos n)).ne')
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

end unitaryGroupOf

end Matrix
