/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Basic
public import TauCeti.Analysis.Normed.Module.UMD.Basic
import TauCeti.Analysis.Fourier.Haar.UMDBound
import TauCeti.Analysis.Fourier.Multiplier.LinearChangeOfVariables
import TauCeti.Analysis.Fourier.Multiplier.Mihlin.ImaginaryPower
import TauCeti.Analysis.Fourier.Multiplier.Mihlin.Isotropic

/-!
# Shifted imaginary powers on UMD-valued `Lᵖ`

The isotropic Mihlin theorem applied to `mihlinBound_add_norm_sq_cpow_mul_I` gives a
polynomial multiplier bound independent of the nonnegative shift. This covers both the
homogeneous powers of the norm and the imaginary powers used for Bessel potentials.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.5–5.6.
-/

public section

open MeasureTheory Module
open scoped ENNReal NNReal

namespace TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞}

/-- The symbols `(a + ‖ξ‖²) ^ (t * I / 2)` are Fourier multipliers on
UMD-valued `Lᵖ`, with polynomial growth of degree at most the dimension, uniformly
in the shift `a ≥ 0`. Taking `a = 0` gives homogeneous powers and `a = 1` gives imaginary
powers of the Japanese bracket. -/
theorem exists_fourierMultiplierBound_add_norm_sq_cpow_mul_I (hp : 1 < p) (ht : p ≠ ∞)
    (hX : UMD.beta ℝ X p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ a : ℝ, 0 ≤ a → ∀ t : ℝ, FourierMultiplierBound p
      (fun ξ : E ↦ ((a + ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ (t * Complex.I / 2) • ContinuousLinearMap.id ℂ X)
      (C * (1 + ‖t‖₊) ^ finrank ℝ E) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine ⟨1, fun a ha t ↦ ?_⟩
    have h (ξ : E) : ‖ξ‖ = 0 := by rw [Subsingleton.elim ξ 0, norm_zero]
    simp only [h, zero_pow two_ne_zero, add_zero, finrank_zero_of_subsingleton, pow_zero, mul_one]
    apply (fourierMultiplierBound_id.smul ((a : ℂ) ^ (t * Complex.I / 2))).mono
    rw [mul_one, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
    simpa [Complex.arg_ofReal_of_nonneg ha] using Complex.norm_cpow_le (a : ℂ) (t * Complex.I / 2)
  let d := finrank ℝ E
  have : NeZero d := ⟨(finrank_pos (R := ℝ) (M := E)).ne'⟩
  have hp' : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top ht).mpr hp
  obtain ⟨hβ, -, hH, -⟩ := cubeBound_and_fourierMultiplierBound_hilbert_of_beta_ne_top hp.le ht hX
  let H := fourierMultiplierNorm p (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X)
  let B := UMD.beta ℂ X p
  let K : ℝ≥0 := (2 ^ d * (2 ^ d - 1) : ℕ) * (81 * H.toNNReal ^ d * B.toNNReal * B.toNNReal)
  refine ⟨K * (1 + d) ^ d, fun a ha t ↦ ?_⟩
  have hm := mihlinBound_add_norm_sq_cpow_mul_I (ι := Fin d) X ha hp'.le t
  have hX' : UMD.beta ℝ X (.ofReal p.toReal) ≠ ∞ := by rwa [ENNReal.ofReal_toReal ht]
  have hb := hm.fourierMultiplierNorm_le hp' hX' hX'
  simp only [Fintype.card_fin, ENNReal.ofReal_toReal ht, min_self] at hb
  have hmul : FourierMultiplierBound p (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ((a + ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ (t * Complex.I / 2) • ContinuousLinearMap.id ℂ X)
      (K * (‖t‖₊ + d) ^ d) := by
    rw [fourierMultiplierBound_iff_norm_le]
    refine hb.trans_eq ?_
    simp only [K, H, B, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_natCast,
      ENNReal.coe_ofNat, ENNReal.coe_toNNReal hH, ENNReal.coe_toNNReal hβ]
    ring
  have h := hmul.comp_linearIsometryEquiv (stdOrthonormalBasis ℝ E).repr
  simp only [Function.comp_def, LinearIsometryEquiv.norm_map] at h
  apply h.mono
  rw [mul_assoc K, ← mul_pow]
  gcongr K * ?_ ^ d
  rw [add_mul, one_mul]
  exact add_le_add (le_add_of_nonneg_left zero_le_one)
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))

end TauCeti
