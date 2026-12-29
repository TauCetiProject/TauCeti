/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Gram.Polar
public import TauCeti.MeasureTheory.Measure.HermitianMatrix.GramDensity
public import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Haar.Transport
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable

/-!
# The compact-dual measure and the total mass of the Cayley measure of `U(n)`

For a matrix `A` of size `n`, the **compact-dual measure** `μ^{cd}_A` on the unitary group
`U(A) = Matrix.unitaryGroupOf A` (`Matrix.unitaryGroupOf.compactDualMeasure`) is the Cayley
measure `μ^c_A` (`Matrix.unitaryGroupOf.cayleyMeasure`) built from the Lebesgue measure
`TauCeti.skewHermitianLebesgue n` of skew-Hermitian matrices, divided by
`vol U(n) = ∏_{1 ≤ i ≤ n} 2 π ^ i / (i - 1)!` (`TauCeti.unitaryGroupVolume`). So
`μ^{cd}_A = μ^c_A / vol U(n)` is the image under the Cayley chart
`S ↦ (1 + A⁻¹ S / 2)(1 - A⁻¹ S / 2)⁻¹` of `|det (1 - A⁻¹ S / 2)|^(-2 n) dS / vol U(n)`.
For an invertible hermitian `A` and the Borel measurable structure on `U(A)`, `μ^{cd}_A` is a Haar
measure of `U(A)`. Its normalisation depends on `A`, since the chart is written in the coordinate
`A⁻¹ S`: for `A = 2 • 1` the group `U(A)` is `U(n)`, but `μ^{cd}_A = 2 ^ (n ^ 2) μ^{cd}_1`. For a
sign matrix `A = diag(±1)`, such as `TauCeti.Fock.signMatrix ε`, it is the Haar measure of
`U(A) = U(p, q)` normalised compatibly with the compact dual `U(n)`, whose density at the identity
in Cayley coordinates does not depend on the signature.

For the compact unitary group `U(n) = Matrix.unitaryGroupOf 1` of the identity form, the Cayley
measure `μ^c_1` has total mass `vol U(n)`, so `μ^{cd}_1` is a probability measure, and by
uniqueness of Haar measure it is the Haar probability measure of `U(n)`.

## Proof

Compute the Lebesgue measure of the set of `Y ∈ M_n(ℂ)` whose Gram matrix `Yᴴ Y` lies in a small
open neighbourhood `S` of `1` in two ways. The density of the Gram map near the identity
(`TauCeti.exists_restrict_map_hermitianGram_eq`) gives `(vol U(n) / 2 ^ n) vol(S)`. The polar
formula (`Matrix.IsGramSection.lintegral_eq_of_mul_self_eq_one`), applied to a section of the Gram
map over `S` (`Matrix.exists_isGramSection`), gives `2 ^ (-n) μ^c(U(n)) vol(S)`, where `μ^c` is the
Cayley measure of `U(n)`. Since `S` is open, nonempty and bounded, `0 < vol(S) < ∞`, and the two
expressions give `μ^c(U(n)) = vol U(n)`.

## Main definitions

* `Matrix.unitaryGroupOf.compactDualMeasure A`: the compact-dual measure `μ^{cd}_A` on `U(A)`.

## Main results

* `Matrix.unitaryGroupOf.isHaarMeasure_compactDualMeasure`: for an invertible hermitian `A` and
  the Borel measurable structure on `U(A)`, `μ^{cd}_A` is a Haar measure.
* `Matrix.unitaryGroupOf.measurePreserving_frameEquiv_compactDualMeasure`: for hermitian matrices
  `A` and `B` with `xᴴ A x = B` and `|det A| = |det B|`, the change of frame `g ↦ x⁻¹ g x`
  preserves the compact-dual measure.
* `Matrix.unitaryGroupOf.cayleyMeasure_one_univ`: the Cayley measure of `U(n)` has total mass
  `vol U(n)`.
* `Matrix.unitaryGroupOf.isProbabilityMeasure_compactDualMeasure_one`,
  `Matrix.unitaryGroupOf.isHaarMeasure_compactDualMeasure_one`: the instances saying that
  `μ^{cd}_1` is a probability measure and a Haar measure.
* `Matrix.unitaryGroupOf.eq_compactDualMeasure_one`: every Haar probability measure on `U(n)` is
  `μ^{cd}_1`.

## Provenance

Adapted from `New.haarU` in `src/Lib/DiscreteSeries/Haar/CayleyChart.lean` and
`New.isProbabilityMeasure_haarU` in `src/Lib/DiscreteSeries/Haar/TotalMass.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), where the Haar
measure is normalised by `vol U(n)` in its definition.
`Matrix.unitaryGroupOf.measurePreserving_frameEquiv_compactDualMeasure` is adapted from
`New.DiscreteSeries.measurePreserving_frameEquiv` in `src/Lib/Weil/Periods/Grading.lean` of the
same repository (revision `72fead102f663d5c7a407964a13dc0cf9d977207`), generalised from sign-form
involutions to any hermitian matrices with equal determinant modulus. The volume of `U(n)` goes back
to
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

section CompactDualMeasure

variable (A : Matrix (Fin n) (Fin n) ℂ) [MeasurableSpace (unitaryGroupOf A)]

/-- The **compact-dual measure** `μ^{cd}_A = μ^c_A / vol U(n)` on the unitary group of `A`: the
Cayley measure `μ^c_A` built from the Lebesgue measure of the skew-Hermitian matrices, divided by
`vol U(n) = TauCeti.unitaryGroupVolume n`. -/
def compactDualMeasure : Measure (unitaryGroupOf A) :=
  (ENNReal.ofReal (unitaryGroupVolume n))⁻¹ • cayleyMeasure A (skewHermitianLebesgue n)

/-- The defining formula of the compact-dual measure. -/
theorem compactDualMeasure_def :
    compactDualMeasure A =
      (ENNReal.ofReal (unitaryGroupVolume n))⁻¹ • cayleyMeasure A (skewHermitianLebesgue n) :=
  (rfl)

variable {A} [BorelSpace (unitaryGroupOf A)]

/-- For an invertible hermitian `A` and the Borel measurable structure on `U(A)`, the compact-dual
measure is a Haar measure on `U(A)`. -/
theorem isHaarMeasure_compactDualMeasure (hA : A.IsHermitian) (hA' : IsUnit A) :
    (compactDualMeasure A).IsHaarMeasure :=
  have := isHaarMeasure_cayleyMeasure (skewHermitianLebesgue n) hA hA'
  Measure.IsHaarMeasure.smul _ (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (unitaryGroupVolume_pos n)).ne')

/-- **Change of frame preserves the compact-dual measure** when `|det A| = |det B|`: for hermitian
matrices `A` and `B` with `xᴴ A x = B` and `‖A.det‖ = ‖B.det‖`, the frame identification
`g ↦ x⁻¹ g x` carries the compact-dual measure of `U(A)` to that of `U(B)`. -/
theorem measurePreserving_frameEquiv_compactDualMeasure {B : Matrix (Fin n) (Fin n) ℂ}
    {x : GL (Fin n) ℂ} [MeasurableSpace (unitaryGroupOf B)] [BorelSpace (unitaryGroupOf B)]
    (hA : A.IsHermitian) (hx : star (x : Matrix (Fin n) (Fin n) ℂ) * A * x = B)
    (hdet : ‖A.det‖ = ‖B.det‖) :
    MeasurePreserving (frameEquiv hx) (compactDualMeasure A) (compactDualMeasure B) := by
  have hb : star (x : Matrix (Fin n) (Fin n) ℂ) * ((1 : ℝ) • A) * x = B := by rwa [one_smul]
  have hab : x⁻¹ * x ∈ unitaryGroupOf B := by rw [inv_mul_cancel]; exact one_mem _
  have hfun : ⇑(transport (one_ne_zero (α := ℝ)) hb hab) = ⇑(frameEquiv hx) :=
    congrArg DFunLike.coe (transport_eq_frameEquiv hb hab hx)
  by_cases hA' : IsUnit A
  · have hmp := measurePreserving_transport (skewHermitianLebesgue n) hA hA' one_ne_zero hb hab hdet
    rw [compactDualMeasure_def, compactDualMeasure_def, ← hfun]
    exact hmp.smul_measure _
  · have hB' : ¬ IsUnit B := fun hB' ↦ hA' <| by
      rw [isUnit_iff_isUnit_det] at hB' ⊢
      have h1 : (star (x : Matrix (Fin n) (Fin n) ℂ) * A * x).det ≠ 0 := by
        rw [hx]; exact hB'.ne_zero
      simp only [det_mul, mul_ne_zero_iff] at h1
      exact h1.1.2.isUnit
    have hAinv : A⁻¹ = 0 := nonsing_inv_apply_not_isUnit A (mt (isUnit_iff_isUnit_det A).2 hA')
    have hBinv : B⁻¹ = 0 := nonsing_inv_apply_not_isUnit B (mt (isUnit_iff_isUnit_det B).2 hB')
    have hmeas : Measurable (frameEquiv hx) := by
      rw [← hfun]
      exact (continuous_transport one_ne_zero hb hab).measurable
    have hdA : cayleyDensity A = fun _ ↦ 1 := funext fun S ↦ by simp [cayleyDensity_def, hAinv]
    have hdB : cayleyDensity B = fun _ ↦ 1 := funext fun S ↦ by simp [cayleyDensity_def, hBinv]
    have hcA : cayleyChartUnitary A = fun _ ↦ 1 := funext fun S ↦ unitaryGroupOf.ext <| by
      simp [cayleyChartUnitary_def, cayleyChart_eq, hAinv]
    have hcB : cayleyChartUnitary B = fun _ ↦ 1 := funext fun S ↦ unitaryGroupOf.ext <| by
      simp [cayleyChartUnitary_def, cayleyChart_eq, hBinv]
    have hmp : MeasurePreserving (frameEquiv hx)
        (cayleyMeasure A (skewHermitianLebesgue n))
        (cayleyMeasure B (skewHermitianLebesgue n)) := by
      refine ⟨hmeas, ?_⟩
      rw [cayleyMeasure_def, cayleyMeasure_def, hdA, hdB, hcA, hcB,
        Measure.map_map hmeas measurable_const]
      simp only [Function.comp_def, map_one]
    rw [compactDualMeasure_def, compactDualMeasure_def]
    exact hmp.smul_measure _

end CompactDualMeasure

variable [MeasurableSpace (unitaryGroupOf (1 : Matrix (Fin n) (Fin n) ℂ))]
  [BorelSpace (unitaryGroupOf (1 : Matrix (Fin n) (Fin n) ℂ))]

/-- **The total mass of the Cayley measure of `U(n)`**: the Cayley measure of the unitary group
of the identity form, built from `TauCeti.skewHermitianLebesgue n`, has total mass
`vol U(n) = TauCeti.unitaryGroupVolume n`. -/
theorem cayleyMeasure_one_univ :
    cayleyMeasure (1 : Matrix (Fin n) (Fin n) ℂ) (skewHermitianLebesgue n) univ =
      ENNReal.ofReal (unitaryGroupVolume n) := by
  obtain ⟨W, hW_open, hW_one, hW⟩ := exists_restrict_map_hermitianGram_eq n
  obtain ⟨V, σ, hσ, hV_one, -⟩ := exists_isGramSection isHermitian_one (n := Fin n) isUnit_one
  set O := Metric.ball (⟨1, IsSelfAdjoint.one _⟩ :
    selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) 1
  set S := V ∩ W ∩ O
  have hS : IsOpen S := (hσ.isOpen.inter hW_open).inter Metric.isOpen_ball
  have hSW : S ⊆ W := inter_subset_left.trans inter_subset_right
  have hS_pos : hermitianLebesgue n S ≠ 0 :=
    hS.measure_ne_zero _ ⟨_, ⟨hV_one, hW_one⟩, Metric.mem_ball_self one_pos⟩
  have hS_fin : hermitianLebesgue n S ≠ ∞ :=
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  -- The density of the Gram map near `1`, evaluated at `S ⊆ W`.
  have hmass : volume ((hermitianGram : Matrix (Fin n) (Fin n) ℂ → _) ⁻¹' S) =
      ENNReal.ofReal (unitaryGroupVolume n / 2 ^ n) * hermitianLebesgue n S := by
    simpa only [Measure.restrict_eq_self _ hSW, smul_apply, smul_eq_mul,
      Measure.map_apply measurable_hermitianGram hS.measurableSet] using congrArg (· S) hW
  -- The polar formula for `J = 1` over `S`, with `K = 1`.
  have hpolar := (hσ.mono hS (inter_subset_left.trans inter_subset_left))
    |>.lintegral_eq_of_mul_self_eq_one isHermitian_one (Matrix.mul_one 1) (K := 1) measurable_one
  have hgram : (fun Y : Matrix (Fin n) (Fin n) ℂ ↦ Yᴴ * 1 * Y) = (↑) ∘ hermitianGram :=
    funext fun Y ↦ by rw [Matrix.mul_one, Function.comp_apply, coe_hermitianGram]
  rw [hgram, preimage_comp, Subtype.coe_injective.preimage_image] at hpolar
  simp only [Pi.one_apply, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    one_mul] at hpolar
  have hc : ENNReal.ofReal (unitaryGroupVolume n / 2 ^ n) =
      (2 ^ n)⁻¹ * ENNReal.ofReal (unitaryGroupVolume n) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul]
  rw [hmass, hc, mul_assoc] at hpolar
  have h2 : (2 : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2' : (2 : ℝ≥0∞) ^ n ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  exact ((ENNReal.mul_left_inj hS_pos hS_fin).1
    ((ENNReal.mul_right_inj (ENNReal.inv_ne_zero.2 h2') (ENNReal.inv_ne_top.2 h2)).1 hpolar)).symm

/-- **The compact-dual measure of `U(n)` is a probability measure**: the Cayley measure of the
unitary group of the identity form, divided by `vol U(n) = TauCeti.unitaryGroupVolume n`, has total
mass one. -/
instance isProbabilityMeasure_compactDualMeasure_one :
    IsProbabilityMeasure (compactDualMeasure (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  refine ⟨?_⟩
  rw [compactDualMeasure_def, smul_apply, cayleyMeasure_one_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (unitaryGroupVolume_pos n)).ne'
      ENNReal.ofReal_ne_top]

/-- The compact-dual measure of `U(n)` is a Haar measure. -/
instance isHaarMeasure_compactDualMeasure_one :
    (compactDualMeasure (1 : Matrix (Fin n) (Fin n) ℂ)).IsHaarMeasure :=
  isHaarMeasure_compactDualMeasure isHermitian_one isUnit_one

/-- **The compact-dual measure of `U(n)` is its Haar probability measure**: every left Haar
measure on the unitary group of the identity form with total mass one is the compact-dual
measure, the Cayley measure divided by `vol U(n) = TauCeti.unitaryGroupVolume n`. -/
theorem eq_compactDualMeasure_one
    (μ : Measure (unitaryGroupOf (1 : Matrix (Fin n) (Fin n) ℂ)))
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] :
    μ = compactDualMeasure (1 : Matrix (Fin n) (Fin n) ℂ) :=
  Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

end unitaryGroupOf

end Matrix
