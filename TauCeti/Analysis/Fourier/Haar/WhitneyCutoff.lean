/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Mihlin
public import TauCeti.Analysis.Fourier.Multiplier.Mihlin.Localized

/-!
# Removing Haar factors on Whitney cubes

Fix a Whitney shape and a coordinate in which its cubes are separated from zero. The
reciprocal Haar profile in that coordinate has Mihlin bound nine. Multiplying an
operator-valued Mihlin symbol by its `(a + 1)`-st power, then localizing, removes one Haar
factor from each input and leaves `a` reciprocal factors on the output.

The resulting randomized estimate costs `9 ^ (a + 1) B C ^ d`, where `B` is the Mihlin
bound and `C` is a line Hilbert bound on either fibre. The Hilbert constant occurs to the
dimension-th power independently of `a`. Only the Haar-filtered inverse transforms need
belong to `Lᵖ`; the frequency data before filtering need not even be integrable.

This comparison is used with coordinate Haar-convolution estimates to bound the localized
outputs by a single input, including the reciprocal power needed for frequency duality.
The dyadic scales may repeat, and the coordinate cuts and jumps between cubes allowed by
the Mihlin class are retained.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, proof of Theorem 5.5.10.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {d ι X Y : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {ν : Measure Circle} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
  {p : ℝ≥0∞} {B C : ℝ≥0}

/-- On the dilates of one Whitney shape, removing one coordinate Haar factor from the
inputs leaves `a` reciprocal factors on the localized Mihlin outputs, at cost
`9 ^ (a + 1) B C ^ d`. Either fibre's line Hilbert bound suffices. Only the filtered
frequency data must be integrable and have inverse transforms in `Lᵖ`. -/
theorem MihlinBound.randomized_whitney_cutoff_inv_fourier_shiftCorrelation_haarStep_pow_le
    {m : EuclideanSpace ℝ d → X →L[ℂ] Y} (hm : MihlinBound p.toReal m B)
    (hH : FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ∨
      FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (a : ℕ)
    {s : d → Fin 4} {j : d} (hj : s j = 0 ∨ s j = 3) (k : ι → ℤ)
    (g : ι → EuclideanSpace ℝ d → X)
    (hg : ∀ i, Integrable (fun ξ ↦
      𝓕 (fun y ↦ ((shiftCorrelation (E := ℝ) haarStep y : ℝ) : ℂ))
        (ξ j / 2 ^ k i / 2) • g i ξ))
    (hgp : ∀ i, MemLp (𝓕⁻ fun ξ ↦
      𝓕 (fun y ↦ ((shiftCorrelation (E := ℝ) haarStep y : ℝ) : ℂ))
        (ξ j / 2 ^ k i / 2) • g i ξ) p volume) :
    eLpNorm (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ ((WithLp.ofLp ⁻¹' dyadicCube (k i) (dyadicWhitneyPosition s)).indicator
        (fun η ↦ (𝓕 (fun y ↦ ((shiftCorrelation (E := ℝ) haarStep y : ℝ) : ℂ))
          (η j / 2 ^ k i / 2))⁻¹ ^ a • m η) ξ) (g i ξ)) z.1) p
      (volume.prod (Measure.pi fun _ : ι ↦ ν)) ≤
      (9 ^ (a + 1) * B * C ^ Fintype.card d : ℝ≥0) * eLpNorm
        (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
          𝓕⁻ (fun ξ ↦ 𝓕 (fun y ↦ ((shiftCorrelation (E := ℝ) haarStep y : ℝ) : ℂ))
            (ξ j / 2 ^ k i / 2) • g i ξ) z.1) p
        (volume.prod (Measure.pi fun _ : ι ↦ ν)) := by
  let φ : ℝ → ℂ := 𝓕 (fun y ↦ ((shiftCorrelation (E := ℝ) haarStep y : ℝ) : ℂ))
  let q := dyadicWhitneyProfile s j (fun t ↦ (φ (|t| / 2))⁻¹)
  have hs : s ∈ dyadicWhitneyShapes := mem_dyadicWhitneyShapes.mpr ⟨j, hj⟩
  have hpR : 1 ≤ p.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).mpr hp
  have hq : MihlinBound p.toReal (fun ξ ↦ q ξ • ContinuousLinearMap.id ℂ Y) 9 :=
    mihlinBound_dyadicWhitneyProfile_inv_fourier_shiftCorrelation_haarStep hpR hj
  have heq (i : ι) (ξ : EuclideanSpace ℝ d) :
      ((WithLp.ofLp ⁻¹' dyadicCube (k i) (dyadicWhitneyPosition s)).indicator
        (fun η ↦ q η ^ (a + 1) • m η) ξ) (φ (ξ j / 2 ^ k i / 2) • g i ξ) =
      ((WithLp.ofLp ⁻¹' dyadicCube (k i) (dyadicWhitneyPosition s)).indicator
        (fun η ↦ (φ (η j / 2 ^ k i / 2))⁻¹ ^ a • m η) ξ) (g i ξ) := by
    by_cases hξ : WithLp.ofLp ξ ∈ dyadicCube (k i) (dyadicWhitneyPosition s)
    · have hcancel : q ξ * φ (ξ j / 2 ^ k i / 2) = 1 :=
        dyadicWhitneyProfile_inv_fourier_shiftCorrelation_haarStep_mul hj hξ
      have hval : q ξ = (φ (ξ j / 2 ^ k i / 2))⁻¹ := eq_inv_of_mul_eq_one_left hcancel
      simp only [indicator, mem_preimage, hξ, ↓reduceIte, FunLike.coe_smul, Pi.smul_apply, map_smul,
        pow_succ, smul_smul]
      rw [mul_comm (φ (ξ j / 2 ^ k i / 2)), mul_assoc, hcancel, mul_one, hval]
    · simp [hξ]
  have hb := (hm.pow_smul hpR hq (a + 1)).randomized_whitney_cutoff_le
    (ν := ν) hH hp hp_top s hs k (fun i ξ ↦ φ (ξ j / 2 ^ k i / 2) • g i ξ) hg hgp
  simpa only [heq, mul_left_comm (C ^ Fintype.card d) (9 ^ (a + 1)), mul_assoc,
    mul_comm (C ^ Fintype.card d) B] using hb

end TauCeti
