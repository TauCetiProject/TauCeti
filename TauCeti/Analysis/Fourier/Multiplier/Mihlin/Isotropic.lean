/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Mihlin
public import TauCeti.Analysis.Fourier.Multiplier.Norm
public import TauCeti.Analysis.Fourier.RieszTransform.Basic
public import TauCeti.Analysis.Normed.Module.UMD.Steinhaus.Cube
import TauCeti.Analysis.Fourier.Haar.Coordinate
import TauCeti.Analysis.Fourier.Haar.Synthesis
import TauCeti.Analysis.Fourier.Haar.UMDBound
import TauCeti.Analysis.Fourier.Multiplier.Whitney
import TauCeti.Analysis.Normed.Module.UMD.Duality
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Comparison
import TauCeti.Analysis.Normed.Module.UMD.ScalarField
import TauCeti.MeasureTheory.Measure.Haar.Basic

/-!
# The isotropic operator-valued Mihlin multiplier theorem

A symbol satisfying `TauCeti.MihlinBound` between complex UMD spaces gives a bounded
Fourier multiplier. Jumps across dyadic Whitney cube faces are allowed. The bound uses
the smaller of the two line Hilbert transform norms and the complex UMD constants of
the two spaces, all at the original exponent.

The more precise `TauCeti.MihlinBound.fourierMultiplierBound_of_steinhausCubeUpperBound`
uses only upper phase estimates on the input space and the dual output space, and a
Hilbert bound on either space. On each shape we use the same separated coordinate at
all scales. The coordinate estimates of `TauCeti.Analysis.Fourier.Haar.Coordinate`
supply the two inputs to `TauCeti.MihlinBound.eLpNorm_sum_fourierInv_dyadicWhitney_le`.
The reciprocal filters cost a factor of nine on each side. Summing the resulting bounds
with `TauCeti.IsFourierSymbol.fourierMultiplierBound_of_dyadicWhitney_sums` costs exactly
the number of shapes. In dimension one the numerical factor is thus `2 * 81 = 162`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorems 5.3.18 and 5.5.10.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal FourierTransform

namespace TauCeti.MihlinBound

variable {d X Y : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {m : EuclideanSpace ℝ d → X →L[ℂ] Y} {p q : ℝ} {A B C D : ℝ≥0}

/-- **Isotropic Mihlin estimate with one-sided constants.** An upper Steinhaus cube
bound on the input at `p` and on the dual output at the conjugate exponent suffices,
given a line Hilbert multiplier bound on either fibre. -/
theorem fourierMultiplierBound_of_steinhausCubeUpperBound
    (hm : MihlinBound p m B) (hpq : p.HolderConjugate q)
    (hH : FourierMultiplierBound (.ofReal p)
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ∨
      FourierMultiplierBound (.ofReal p)
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hA : UMD.SteinhausCubeUpperBound X p (.ofReal p) A)
    (hD : UMD.SteinhausCubeUpperBound (StrongDual ℂ Y) q (.ofReal q) D) :
    FourierMultiplierBound (.ofReal p) m
      ((2 ^ Fintype.card d * (2 ^ Fintype.card d - 1) : ℕ) *
        (81 * B * C ^ Fintype.card d * A * D)) := by
  let ν := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)
  apply hm.isFourierSymbol.fourierMultiplierBound_of_dyadicWhitney_sums
    (ENNReal.one_le_ofReal.mpr hpq.lt.le)
  intro s hs K g hg hgp
  obtain ⟨j, hj⟩ := mem_dyadicWhitneyShapes.mp hs
  have hε := independentPhases_pi (ι := ↥K) ν
  have hk : Function.Injective (fun i : ↥K ↦ (i : ℤ)) := Subtype.val_injective
  rw [← Finset.sum_coe_sort]
  exact hm.eLpNorm_sum_fourierInv_dyadicWhitney_le (ν := ν) hpq hH hj _ hg hgp
    (hA.eLpNorm_sum_phase_smul_fourierInv_haarStep_le hpq.lt.le hε j hk hg hgp)
    (fun _ hv _ hvq ↦ hD.eLpNorm_sum_phase_smul_fourierInv_haarStep_le
      hpq.symm.lt.le hε j hk hv hvq)

/-- **Isotropic Mihlin multiplier theorem.** For complex UMD spaces at `1 < p < ∞`,
the multiplier norm is bounded by the Mihlin bound times the complex UMD constants,
the smaller line Hilbert norm to the power of the dimension, and
`81 * 2^d * (2^d - 1)`. The UMD hypotheses use real signs. -/
theorem fourierMultiplierNorm_le (hm : MihlinBound p m B) (hp : 1 < p)
    (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞) (hY : UMD.beta ℝ Y (.ofReal p) ≠ ∞) :
    fourierMultiplierNorm (.ofReal p) m ≤
      (2 ^ Fintype.card d * (2 ^ Fintype.card d - 1) : ℕ) *
        (81 * (B : ℝ≥0∞) * (min
          (fourierMultiplierNorm (.ofReal p)
            (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X))
          (fourierMultiplierNorm (.ofReal p)
            (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y))) ^ Fintype.card d *
          UMD.beta ℂ X (.ofReal p) * UMD.beta ℂ Y (.ofReal p)) := by
  have hp1 := ENNReal.one_le_ofReal.mpr hp.le
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp1⟩
  have hpq := Real.HolderConjugate.conjExponent hp
  have : (ENNReal.ofReal (Real.conjExponent p)).HolderConjugate (.ofReal p) :=
    hpq.symm.ennrealOfReal
  have hβX := (UMD.beta_complex_ne_top_iff_real hp1).mpr hX
  have hβY := (UMD.beta_complex_ne_top_iff_real hp1).mpr hY
  have hA := UMD.cubeBound_beta_toNNReal hβX
  have hD := (UMD.cubeBound_dual_iff (q := .ofReal (Real.conjExponent p))).mpr
    (UMD.cubeBound_beta_toNNReal hβY)
  let H := min (fourierMultiplierNorm (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X))
    (fourierMultiplierNorm (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y))
  have hr := hA.randomBound hp1 ENNReal.ofReal_ne_top
  have hfin : H ≠ ∞ := ne_top_of_le_ne_top
    ((fourierMultiplierBound_hilbert_two_mul_of_randomBound
      (hr false) (hr true) ENNReal.ofReal_ne_top).norm_le.trans_lt ENNReal.coe_lt_top).ne
    (min_le_left _ _)
  have hH : FourierMultiplierBound (.ofReal p)
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) H.toNNReal ∨
      FourierMultiplierBound (.ofReal p)
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) H.toNNReal := by
    rw [fourierMultiplierBound_iff_norm_le, fourierMultiplierBound_iff_norm_le,
      ← min_le_iff, ENNReal.coe_toNNReal hfin]
  simpa only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_natCast, ENNReal.coe_ofNat,
    ENNReal.coe_toNNReal hfin, ENNReal.coe_toNNReal hβX, ENNReal.coe_toNNReal hβY] using
    (hm.fourierMultiplierBound_of_steinhausCubeUpperBound hpq hH
      hA.steinhausCubeUpperBound hD.steinhausCubeUpperBound).norm_le

/-- The isotropic multiplier norm estimate with real-sign UMD constants on the two
underlying real spaces. The dimension factor includes the cost of both scalar-field
comparisons. -/
theorem fourierMultiplierNorm_le_beta_real
    (hm : MihlinBound p m B) (hp : 1 < p)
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
      _ ≤ _ := by gcongr; exact n.dyadicWhitneyShapeCount_mul_pi_div_two_sq_le
  exact h _ _ _ _ _ (UMD.beta_complex_le_pi_div_two_mul_real hp1)
    (UMD.beta_complex_le_pi_div_two_mul_real hp1) _

omit [Nonempty d] in
/-- A symbol with a Mihlin bound between complex UMD spaces, `1 < p < ∞`, is a bounded
Fourier multiplier: its multiplier norm is finite. The UMD hypotheses use real signs.
In dimension zero the symbol is constant. -/
theorem fourierMultiplierNorm_ne_top (hm : MihlinBound p m B) (hp : 1 < p)
    (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞) (hY : UMD.beta ℝ Y (.ofReal p) ≠ ∞) :
    fourierMultiplierNorm (.ofReal p) m ≠ ∞ := by
  rcases isEmpty_or_nonempty d with hd | hd
  · rw [show m = fun _ ↦ m 0 from funext fun ξ ↦ congrArg m (Subsingleton.elim ξ 0)]
    exact fourierMultiplierNorm_ne_top_iff.mpr ⟨_, (m 0).fourierMultiplierBound_const⟩
  have hp1 := ENNReal.one_le_ofReal.mpr hp.le
  obtain ⟨hβX, -, hHX, -⟩ :=
    cubeBound_and_fourierMultiplierBound_hilbert_of_beta_ne_top hp1 ENNReal.ofReal_ne_top hX
  obtain ⟨hβY, -⟩ :=
    cubeBound_and_fourierMultiplierBound_hilbert_of_beta_ne_top hp1 ENNReal.ofReal_ne_top hY
  have hH : min (fourierMultiplierNorm (.ofReal p)
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X))
      (fourierMultiplierNorm (.ofReal p)
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y)) ≠ ∞ :=
    ((min_le_left _ _).trans_lt hHX.lt_top).ne
  exact ne_top_of_le_ne_top (by finiteness) (hm.fourierMultiplierNorm_le hp hX hY)

end TauCeti.MihlinBound
