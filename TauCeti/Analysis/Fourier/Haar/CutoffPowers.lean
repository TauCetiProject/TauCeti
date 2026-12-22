/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Mihlin
public import TauCeti.Analysis.Fourier.Multiplier.Mihlin.Line

/-!
# Removing Haar factors from localized line Mihlin symbols

Write `φ` for the Fourier transform of the even Haar correlation. On the positive reference
band `(1, 2)`, `φ(t / 2)` never vanishes. For a line Mihlin symbol `m` with bound `B`, its
dyadic copies times `φ(t / 2)⁻ᵃ` satisfy a randomized estimate in terms of the inputs with
one Haar factor applied. The cost is `9 ^ (a + 1) B C`, where `C` is a line Hilbert bound on
either fibre. The dyadic scales may repeat, and each summand may have an independent affine
change of frequency, including a negative slope.

Only the Haar-filtered inverse transforms need belong to `Lᵖ`. This is the form needed to
apply a randomized Haar-convolution estimate before removing its frequency cutoff, including
the additional inverse power used in duality arguments. Derivative cuts and jumps at dyadic
endpoints allowed by the Mihlin class are retained.

The symbol estimate uses the reciprocal Whitney profile from
`TauCeti.Analysis.Fourier.Haar.Mihlin`; localization uses
`TauCeti.MihlinBound.randomized_line_cutoff_le`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, proofs of Theorems 5.3.18 and 5.5.10.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

private theorem inv_haar_profile_pow_smul_cancel
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {t : ℝ} (ht : t ∈ Ioo (1 : ℝ) 2) (k : ℤ) (a : ℕ) (y : Y) :
    (dyadicWhitneyProfile (fun _ : Fin 1 ↦ 3) 0 (fun u ↦
      (𝓕 (fun z ↦ ((shiftCorrelation (E := ℝ) haarStep z : ℝ) : ℂ)) (|u| / 2))⁻¹)
        ((2 : ℝ) ^ k • EuclideanSpace.single (0 : Fin 1) t)) ^ (a + 1) •
      (𝓕 (fun z ↦ ((shiftCorrelation (E := ℝ) haarStep z : ℝ) : ℂ)) (t / 2) • y) =
    (𝓕 (fun z ↦ ((shiftCorrelation (E := ℝ) haarStep z : ℝ) : ℂ)) (t / 2))⁻¹ ^ a • y := by
  have hmem : WithLp.ofLp ((2 : ℝ) ^ k • EuclideanSpace.single (0 : Fin 1) t) ∈
      dyadicCube k (dyadicWhitneyPosition (fun _ : Fin 1 ↦ 3)) := by
    rw [mem_dyadicCube_whitneyPosition]
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    norm_num
    constructor <;> nlinarith [zpow_pos (two_pos : (0 : ℝ) < 2) k, ht.1, ht.2]
  rw [dyadicWhitneyProfile_of_mem (by simp) hmem]
  have heval : (EuclideanSpace.single (0 : Fin 1) t) 0 = t := by simp
  simp only [PiLp.smul_apply, heval, smul_eq_mul,
    mul_div_cancel_left₀ t (zpow_ne_zero _ two_ne_zero), abs_of_pos (zero_lt_one.trans ht.1)]
  have hband : t / 2 ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hne : 𝓕 (fun z ↦ ((shiftCorrelation (E := ℝ) haarStep z : ℝ) : ℂ)) (t / 2) ≠ 0 :=
    norm_pos_iff.mp ((by positivity : 0 < 4 / Real.pi ^ 2).trans_le
      (le_norm_fourier_shiftCorrelation_haarStep hband))
  rw [pow_succ, smul_smul, mul_assoc, inv_mul_cancel₀ hne, mul_one]

variable {ι X Y : Type*} [Fintype ι]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {ν : Measure Circle} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
  {p : ℝ≥0∞} {B C : ℝ≥0}

/-- A localized line Mihlin symbol with `a` inverse Haar factors is bounded by the inputs
with one Haar factor applied, at cost `9 ^ (a + 1) B C`. Only these filtered inputs need
belong to `Lᵖ`. Either fibre's Hilbert bound suffices, and the dyadic scales and affine
frequency changes may vary independently between summands. -/
theorem MihlinBound.randomized_line_haar_cutoff_pow_le
    {m : EuclideanSpace ℝ (Fin 1) → X →L[ℂ] Y} (hm : MihlinBound p.toReal m B)
    (hH : FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ∨
      FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (a : ℕ)
    (k : ι → ℤ) (c d : ι → ℝ) (hc : ∀ i, c i ≠ 0)
    (g : ι → ℝ → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ fun ξ ↦
      𝓕 (fun z ↦ ((shiftCorrelation (E := ℝ) haarStep z : ℝ) : ℂ))
        ((c i * ξ + d i) / 2) • g i ξ) p volume) :
    eLpNorm (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ ((Ioo (1 : ℝ) 2).indicator (fun t ↦
        (𝓕 (fun y ↦ ((shiftCorrelation (E := ℝ) haarStep y : ℝ) : ℂ)) (t / 2))⁻¹ ^ a •
          m ((2 : ℝ) ^ k i • EuclideanSpace.single (0 : Fin 1) t))
        (c i * ξ + d i)) (g i ξ)) z.1) p
      (volume.prod (Measure.pi fun _ : ι ↦ ν)) ≤
      (9 ^ (a + 1) * B * C : ℝ≥0) * eLpNorm
        (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
          𝓕⁻ (fun ξ ↦ 𝓕 (fun y ↦ ((shiftCorrelation (E := ℝ) haarStep y : ℝ) : ℂ))
            ((c i * ξ + d i) / 2) • g i ξ) z.1) p
        (volume.prod (Measure.pi fun _ : ι ↦ ν)) := by
  let φ : ℝ → ℂ := 𝓕 (fun z ↦ ((shiftCorrelation (E := ℝ) haarStep z : ℝ) : ℂ))
  let q := dyadicWhitneyProfile (fun _ : Fin 1 ↦ 3) 0 (fun t ↦ (φ (|t| / 2))⁻¹)
  have hpR : 1 ≤ p.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).mpr hp
  have hq : MihlinBound p.toReal (fun ξ ↦ q ξ • ContinuousLinearMap.id ℂ Y) 9 :=
    mihlinBound_dyadicWhitneyProfile_inv_fourier_shiftCorrelation_haarStep hpR (Or.inr rfl)
  have hpow := hm.smul_pow hpR hq (a + 1)
  have hint : Integrable (fun z ↦ ((shiftCorrelation (E := ℝ) haarStep z : ℝ) : ℂ)) :=
    (integrable_shiftCorrelation integrable_haarStep).ofReal
  have hgφ (i : ι) : Integrable (fun ξ ↦ φ ((c i * ξ + d i) / 2) • g i ξ) :=
    (hg i).bdd_smul (∫ z, ‖((shiftCorrelation (E := ℝ) haarStep z : ℝ) : ℂ)‖)
      ((hint.continuous_fourier.comp (by fun_prop)).aestronglyMeasurable)
      (.of_forall fun ξ ↦ Real.norm_fourier_le_integral_norm _ _)
  have heq (i : ι) (ξ : ℝ) :
      ((Ioo (1 : ℝ) 2).indicator (fun t ↦
        q ((2 : ℝ) ^ k i • EuclideanSpace.single (0 : Fin 1) t) ^ (a + 1) •
          m ((2 : ℝ) ^ k i • EuclideanSpace.single (0 : Fin 1) t)) (c i * ξ + d i))
        (φ ((c i * ξ + d i) / 2) • g i ξ) =
      ((Ioo (1 : ℝ) 2).indicator (fun t ↦ (φ (t / 2))⁻¹ ^ a •
        m ((2 : ℝ) ^ k i • EuclideanSpace.single (0 : Fin 1) t)) (c i * ξ + d i))
        (g i ξ) := by
    by_cases ht : c i * ξ + d i ∈ Ioo (1 : ℝ) 2
    · simp only [indicator_of_mem ht, FunLike.coe_smul, Pi.smul_apply, map_smul]
      rw [smul_comm (φ ((c i * ξ + d i) / 2))]
      exact inv_haar_profile_pow_smul_cancel ht (k i) a
        (m ((2 : ℝ) ^ k i • EuclideanSpace.single (0 : Fin 1) (c i * ξ + d i)) (g i ξ))
    · simp [ht]
  simpa only [heq] using hpow.randomized_line_cutoff_le (ν := ν) hH hp hp_top k c d hc
    (fun i ξ ↦ φ ((c i * ξ + d i) / 2) • g i ξ) hgφ hgp

end TauCeti
