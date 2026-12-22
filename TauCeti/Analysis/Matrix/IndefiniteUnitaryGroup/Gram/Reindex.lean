/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Haar.Reindex
import TauCeti.Analysis.Matrix.SkewAdjoint
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Gram.Fiber
import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix

/-!
# Measures below the Gram fiber on bases, for any index type

Let `A` be a Hermitian involution indexed by a finite type `n`, and let `e : n ≃ Fin r` enumerate
the standard basis of `ℂⁿ`. For `n = Fin r`, measures on `U(A)` below the Gram fiber on bases are
bounded by `Matrix.unitaryGroupOf.le_inv_two_pow_smul_cayleyMeasure_of_isLeFiberMeasure`. Reindexing
along `e` gives the bound for `n`, with the Lebesgue measure of the skew-Hermitian matrices read in
the coordinates of `e`.

## Main results

* `Matrix.unitaryGroupOf.le_inv_two_pow_smul_cayleyMeasure_of_isLeFiberMeasure_submatrix`: the
  bound.
-/

public section

open MeasureTheory TauCeti
open scoped ENNReal

namespace Matrix.unitaryGroupOf

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
  [MeasurableSpace (unitaryGroupOf A)] [BorelSpace (unitaryGroupOf A)] {r : ℕ}

/-- Reindexing the rows carries a measure below the Gram fiber at the basis in the order of `e` to a
measure below the Gram fiber at `1` for the reindexed form. -/
private theorem isLeFiberMeasure_map_reindexContinuousMulEquiv (hA : A.IsHermitian) (e : n ≃ Fin r)
    [MeasurableSpace (unitaryGroupOf (A.submatrix e.symm e.symm))]
    [BorelSpace (unitaryGroupOf (A.submatrix e.symm e.symm))] {μ : Measure (unitaryGroupOf A)}
    (hμ : IsLeFiberMeasure volume (hermitianLebesgue r) hA.gram
      (hA.gram ((1 : Matrix n n ℂ).submatrix id e.symm))
      (μ.map fun g ↦ (g.val : Matrix n n ℂ) * (1 : Matrix n n ℂ).submatrix id e.symm)) :
    IsLeFiberMeasure volume (hermitianLebesgue r) (hA.submatrix e.symm).gram
      ((hA.submatrix e.symm).gram 1) ((μ.map (reindexContinuousMulEquiv e A)).map
        fun g ↦ (g.val : Matrix (Fin r) (Fin r) ℂ)) := by
  have hA' : (A.submatrix e.symm e.symm).IsHermitian := hA.submatrix e.symm
  let φ := fun Y : Matrix n (Fin r) ℂ ↦ Y.submatrix e.symm id
  have hφ : MeasurePreserving φ := volume_preserving_submatrix e.symm (Equiv.refl _)
  have hφc : Continuous φ := continuous_id.matrix_submatrix _ _
  have hgram : hA'.gram ∘ φ = hA.gram := funext fun Y ↦ Subtype.ext <| by
    rw [Function.comp_apply, IsHermitian.coe_gram, IsHermitian.coe_gram]
    simp [φ, conjTranspose_submatrix, submatrix_mul_equiv]
  have hgram_one : hA.gram ((1 : Matrix n n ℂ).submatrix id e.symm) = hA'.gram 1 := by
    rw [← hgram, Function.comp_apply]
    simp [φ]
  have hmul (g : unitaryGroupOf A) :
      φ ((g.val : Matrix n n ℂ) * (1 : Matrix n n ℂ).submatrix id e.symm) =
        ((reindexContinuousMulEquiv e A g).val : Matrix (Fin r) (Fin r) ℂ) := by
    ext i j
    simp [φ, Matrix.mul_apply, Matrix.one_apply]
  rw [← hgram] at hμ
  have h := hμ.map hφ.measurable hφc hA'.measurable_gram
  rw [hφ.map_eq, Measure.map_map hφ.measurable
    (continuous_val.matrix_mul continuous_const).measurable] at h
  rw [Measure.map_map continuous_val.measurable
    (map_continuous (reindexContinuousMulEquiv e A)).measurable, ← hgram_one, ← hgram]
  simpa only [Function.comp_def, hmul] using h

/-- **Measures below the Gram fiber on bases, for any index type.** Let `A` be a Hermitian
involution indexed by `n`, and let `e : n ≃ Fin r` enumerate the standard basis. A measure `μ` on
`U(A)` whose image under `g ↦ g E`, for the basis `E` in the order of `e`, is below the fiber
measure of the Gram map is at most `2 ^ (-r)` times the Cayley measure of `U(A)` built from
`TauCeti.skewHermitianLebesgue r` in the coordinates of `e`. -/
theorem le_inv_two_pow_smul_cayleyMeasure_of_isLeFiberMeasure_submatrix
    (hA : A.IsHermitian) (hAA : A * A = 1) (e : n ≃ Fin r) {μ : Measure (unitaryGroupOf A)}
    (hμ : IsLeFiberMeasure volume (hermitianLebesgue r) hA.gram
      (hA.gram ((1 : Matrix n n ℂ).submatrix id e.symm))
      (μ.map fun g ↦ (g.val : Matrix n n ℂ) * (1 : Matrix n n ℂ).submatrix id e.symm)) :
    μ ≤ ((2 : ℝ≥0∞) ^ r)⁻¹ •
      cayleyMeasure A ((skewHermitianLebesgue r).map (reindexSkewAdjoint ℝ e.symm)) := by
  let : MeasurableSpace (unitaryGroupOf (A.submatrix e.symm e.symm)) := borel _
  have : BorelSpace (unitaryGroupOf (A.submatrix e.symm e.symm)) := ⟨rfl⟩
  let Φ := reindexContinuousMulEquiv e A
  have hA' : (A.submatrix e.symm e.symm).IsHermitian := hA.submatrix e.symm
  have hAA' : A.submatrix e.symm e.symm * A.submatrix e.symm e.symm = 1 := by
    simp [submatrix_mul_equiv, hAA]
  have hΦ : Measurable Φ := (map_continuous Φ).measurable
  have hle := Measure.map_mono
    (le_inv_two_pow_smul_cayleyMeasure_of_isLeFiberMeasure hA' hAA'
      (isLeFiberMeasure_map_reindexContinuousMulEquiv hA e hμ))
    (map_continuous Φ.symm).measurable
  have hρ : reindexSkewAdjoint ℝ e ∘ reindexSkewAdjoint ℝ (α := ℂ) e.symm = id := by
    rw [← symm_reindexSkewAdjoint]
    exact funext (reindexSkewAdjoint ℝ e).apply_symm_apply
  have hcayley := map_reindexContinuousMulEquiv_cayleyMeasure hA e
    ((skewHermitianLebesgue r).map (reindexSkewAdjoint ℝ e.symm))
  rw [Measure.map_map (continuous_reindexSkewAdjoint (R := ℝ) (α := ℂ) e).measurable
    (continuous_reindexSkewAdjoint (R := ℝ) (α := ℂ) e.symm).measurable, hρ,
    Measure.map_id] at hcayley
  have hid : Φ.symm ∘ Φ = id := funext Φ.symm_apply_apply
  have hΨ : Measurable Φ.symm := (map_continuous Φ.symm).measurable
  rwa [← hcayley, Measure.map_smul _ hΨ.aemeasurable,
    Measure.map_map hΨ hΦ, Measure.map_map hΨ hΦ, hid, Measure.map_id, Measure.map_id] at hle

end Matrix.unitaryGroupOf
