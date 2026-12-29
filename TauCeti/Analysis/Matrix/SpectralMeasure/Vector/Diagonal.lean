/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Vector
public import TauCeti.LinearAlgebra.Matrix.Hermitian.Basic
import TauCeti.Analysis.Matrix.SpectralMeasure.Support
import TauCeti.MeasureTheory.Integral.Bochner.Dirac
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# The scalar spectral measure of a diagonal matrix

The scalar spectral measure of the diagonal matrix with real entries `d i` at a vector `b` is
`∑ i, |b i|² δ_(d i)`. The definition of the measure uses an eigenbasis that Mathlib chooses, which
need not be the standard basis; the measure does not depend on this choice.

In particular every finite measure on `ℝ` with finite support, `∑ i, w i δ_(d i)` with `w i ≥ 0`, is
the scalar spectral measure of a diagonal matrix, at the vector with entries `√(w i)`. This is how
statements about Krylov methods are tested on prescribed eigenvalues and weights.

## Main results

* `Matrix.vectorSpectralMeasure_diagonal`: the scalar spectral measure of a diagonal matrix.
* `Matrix.vectorSpectralMeasure_diagonal_real`: the same for a real diagonal matrix, without the
  coercion of its entries to `𝕜`.
-/

public section

open MeasureTheory

namespace Matrix

/-- The scalar spectral measure of the diagonal matrix with real entries `d i` at `b` is
`∑ i, |b i|² δ_(d i)`. -/
theorem vectorSpectralMeasure_diagonal {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    (d : ι → ℝ) (b : ι → 𝕜) :
    (isHermitian_diagonal_ofReal (𝕜 := 𝕜) d).vectorSpectralMeasure b =
      ∑ i, ENNReal.ofReal (‖b i‖ ^ 2) • Measure.dirac (d i) := by
  set hA := isHermitian_diagonal_ofReal (𝕜 := 𝕜) d
  have hfin : IsFiniteMeasure (∑ i, ENNReal.ofReal (‖b i‖ ^ 2) • Measure.dirac (d i)) :=
    ⟨by simp [ENNReal.sum_lt_top]⟩
  -- both measures are carried by the diagonal entries and have the same moments
  refine TauCeti.Measure.ext_of_forall_lt_card_integral_pow_eq_of_support (Finset.univ.image d)
    ?_ ?_ fun k _ ↦ ?_
  · refine measure_mono_null (Set.compl_subset_compl.2 ?_) Measure.measure_compl_support
    have hs : spectrum ℝ (diagonal fun i ↦ (d i : 𝕜)) = Set.range d :=
      spectrum_real_diagonal_ofReal d
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← hs,
      hA.spectrum_real_eq_range_eigenvalues]
    exact hA.support_vectorSpectralMeasure_subset_range_eigenvalues b
  · simp
  · refine RCLike.ofReal_injective (K := 𝕜) ?_
    have hr : ∫ x, x ^ k ∂(∑ i, ENNReal.ofReal (‖b i‖ ^ 2) • Measure.dirac (d i)) =
        ∑ i, ‖b i‖ ^ 2 * d i ^ k := by
      simp_rw [← ENNReal.ofNNReal_toNNReal, Measure.coe_nnreal_smul]
      rw [(continuous_pow k).stronglyMeasurable.integral_finsetSum_smul_dirac]
      simp
    rw [hA.integral_pow_vectorSpectralMeasure, hr, diagonal_pow]
    simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Pi.pow_apply, RCLike.star_def,
      RCLike.ofReal_sum, RCLike.ofReal_mul, RCLike.ofReal_pow, ← RCLike.conj_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The scalar spectral measure of the real diagonal matrix with entries `d i` at a real vector `b`
is `∑ i, (b i)² δ_(d i)`. This is `Matrix.vectorSpectralMeasure_diagonal` for `𝕜 = ℝ`, without the
coercion `ℝ → 𝕜` on the entries of the matrix. -/
theorem vectorSpectralMeasure_diagonal_real {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
    (hA : (diagonal d).IsHermitian) (b : ι → ℝ) :
    hA.vectorSpectralMeasure b = ∑ i, ENNReal.ofReal (b i ^ 2) • Measure.dirac (d i) := by
  simpa only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs] using
    vectorSpectralMeasure_diagonal (𝕜 := ℝ) d b

end Matrix
