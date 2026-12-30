/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Mihlin.Isotropic
public import TauCeti.Analysis.Fourier.Multiplier.RealSchwartz.Tensor
public import TauCeti.Analysis.Normed.Module.UMD.Complexification
import TauCeti.Analysis.Normed.Module.UMD.ScalarField

/-!
# Scalar Mihlin multipliers on real UMD spaces

A conjugate-symmetric scalar symbol with Mihlin bound `B` acts on real Bochner spaces
with norm at most `81 * 8^d * h^d * β^2 * B`. Here `β` is the real-sign UMD constant
of the original space. The Hilbert norm `h` is written as the multiplier norm on its
Gaussian complexification, identified with the real principal-value norm by
`fourierMultiplierNorm_hilbert_gaussianComplexification_eq_iInf`.

The sharper shape count in `MihlinBound.fourierMultiplierNorm_le` absorbs both factors
of `π / 2` from the comparison with complex phases. This step works for arbitrary
operator-valued symbols between complex spaces. Only the restriction to real inputs
requires a scalar symbol and conjugate symmetry.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 2.1, 4.2 and Theorem 5.5.10.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal FourierTransform SchwartzMap

namespace TauCeti.MihlinBound

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] {p : ℝ} {B : ℝ≥0}

private theorem mihlin_shape_factor_le (n : ℕ) :
    (↑(2 ^ n * (2 ^ n - 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.pi / 2) ^ 2 ≤ 8 ^ n := by
  have hπ : ENNReal.ofReal (Real.pi / 2) ≤ 2 := by
    simpa using ENNReal.ofReal_le_ofReal Real.pi_div_two_le_two
  have h : 4 * (2 ^ n - 1 : ℕ) ≤ (2 ^ n) ^ 2 := by
    simpa only [mul_one, Nat.sub_add_cancel (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ)))] using
      four_mul_le_sq_add (2 ^ n - 1 : ℕ) 1
  have hc : (2 ^ n * (2 ^ n - 1) : ℕ) * 2 ^ 2 ≤ 8 ^ n := by
    calc
      _ = 2 ^ n * (4 * (2 ^ n - 1)) := by ring
      _ ≤ 2 ^ n * (2 ^ n) ^ 2 := Nat.mul_le_mul_left _ h
      _ = 8 ^ n := by
        rw [← pow_mul, mul_comm n, pow_mul, ← mul_pow]
        norm_num
  exact (mul_le_mul_right (pow_le_pow_left₀ (by positivity) hπ 2) _).trans (by exact_mod_cast hc)

/-- The isotropic multiplier norm estimate with real-sign UMD constants on the two
underlying real spaces. The dimension factor includes the cost of both scalar-field
comparisons. -/
theorem fourierMultiplierNorm_le_beta_real
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {m : EuclideanSpace ℝ d → X →L[ℂ] Y} (hm : MihlinBound p m B) (hp : 1 < p)
    (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞) (hY : UMD.beta ℝ Y (.ofReal p) ≠ ∞) :
    fourierMultiplierNorm (.ofReal p) m ≤
      81 * 8 ^ Fintype.card d * (min
        (fourierMultiplierNorm (.ofReal p)
          (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X))
        (fourierMultiplierNorm (.ofReal p)
          (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y))) ^ Fintype.card d *
        UMD.beta ℝ X (.ofReal p) * UMD.beta ℝ Y (.ofReal p) * B := by
  have hp1 := ENNReal.one_le_ofReal.mpr hp.le
  refine (hm.fourierMultiplierNorm_le hp hX hY).trans ?_
  have h (a b c u v : ℝ≥0∞) (ha : a ≤ ENNReal.ofReal (Real.pi / 2) * u)
      (hb : b ≤ ENNReal.ofReal (Real.pi / 2) * v) (n : ℕ) :
      ↑(2 ^ n * (2 ^ n - 1) : ℕ) * (81 * (B : ℝ≥0∞) * c * a * b) ≤
        81 * 8 ^ n * c * u * v * B := by
    calc
      _ ≤ ↑(2 ^ n * (2 ^ n - 1) : ℕ) * (81 * (B : ℝ≥0∞) * c *
          (ENNReal.ofReal (Real.pi / 2) * u) * (ENNReal.ofReal (Real.pi / 2) * v)) := by gcongr
      _ = 81 * (↑(2 ^ n * (2 ^ n - 1) : ℕ) * ENNReal.ofReal (Real.pi / 2) ^ 2) *
          c * u * v * B := by ring
      _ ≤ _ := by gcongr; exact mihlin_shape_factor_le n
  exact h _ _ _ _ _ (UMD.beta_complex_le_pi_div_two_mul_real hp1)
    (UMD.beta_complex_le_pi_div_two_mul_real hp1) _

/-- **Real scalar Mihlin theorem.** A conjugate-symmetric scalar symbol of Mihlin
bound `B` defines a unique bounded real multiplier on scalar Schwartz tensors. Its norm
is controlled by the Hilbert norm and the square of the intrinsic real-sign constant.
The scalar Mihlin bound may be tested at any positive exponent. -/
theorem existsUnique_real_schwartz_smul
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Fact (1 ≤ ENNReal.ofReal p)] {q : ℝ} {m : EuclideanSpace ℝ d → ℂ}
    (hm : MihlinBound q (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ ℂ) B) (hq : 0 < q)
    (hp : 1 < p) (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞)
    (hs : ∀ᵐ ξ ∂volume, m (-ξ) = star (m ξ)) :
    letI : Fact (ENNReal.ofReal p ≠ ∞) := ⟨ENNReal.ofReal_ne_top⟩
    let H := fourierMultiplierNorm (.ofReal p) (fun ξ ↦ rieszSymbol (1 : ℝ) ξ •
      ContinuousLinearMap.id ℂ (GaussianComplexification (.ofReal p) X))
    ∃! T : Lp X (.ofReal p) (volume : Measure (EuclideanSpace ℝ d)) →L[ℝ]
        Lp X (.ofReal p) (volume : Measure (EuclideanSpace ℝ d)),
      ‖T‖ₑ ≤ 81 * 8 ^ Fintype.card d * H ^ Fintype.card d * UMD.beta ℝ X (.ofReal p) ^ 2 * B ∧
      ∀ (φ : 𝓢(EuclideanSpace ℝ d, ℝ)) (u : X),
        (T ((φ.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ u)).toLp (.ofReal p) volume) :
          EuclideanSpace ℝ d → X) =ᵐ[volume]
          fun x ↦ (𝓕⁻ (fun ξ ↦ m ξ * 𝓕 (fun y ↦ (φ y : ℂ)) ξ) x).re • u := by
  have : Fact (ENNReal.ofReal p ≠ ∞) := ⟨ENNReal.ofReal_ne_top⟩
  have hG : UMD.beta ℝ (GaussianComplexification (.ofReal p) X) (.ofReal p) ≠ ∞ := by
    rwa [UMD.beta_gaussianComplexification]
  have h := hm.smul_id (Y := GaussianComplexification (.ofReal p) X) hq hp.le
  have hfin := h.fourierMultiplierNorm_ne_top hp hG hG
  obtain ⟨T, hT, hu⟩ := existsUnique_real_schwartz_smul_of_fourierMultiplierNorm_ne_top hfin hs
  refine ⟨T, ⟨?_, hT⟩, fun S hS ↦ hu S hS.2⟩
  rw [T.enorm_eq_fourierMultiplierNorm_of_real_schwartz_smul hfin hs hT]
  simpa only [min_self, UMD.beta_gaussianComplexification, sq, mul_assoc] using
    h.fourierMultiplierNorm_le_beta_real hp hG hG

end TauCeti.MihlinBound
