/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszDerivative.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Decay
import TauCeti.Analysis.Distribution.SchwartzSpace.Dyadic.Piece
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.RieszDerivative.FrequencyCutoff
import TauCeti.Analysis.Fourier.Termwise
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.SpecificLimits.DyadicSum

/-!
# Pointwise decay of Riesz derivatives of Schwartz functions

Let `E` be a real inner product space of finite dimension `d`. The Riesz derivative `D^s f` of a
Schwartz function `f`, the Fourier multiplier with symbol `(2π‖ξ‖)^s`, is in general not a Schwartz
function, because its symbol is not smooth at the origin. For `s > -d` it still decays like the
convolution kernel of the operator, which is homogeneous of degree `-d - s`:

`‖D^s f x‖ ≤ C (1 + ‖x‖) ^ (-(d + s))`

(`SchwartzMap.exists_norm_rieszDeriv_le`). For `s < 0` this is the decay at infinity of the Riesz
potential of order `-s` of `f`. For `s > 0` it makes `D^s f` integrable, so for `s ≥ 0` the Fourier
transform of `D^s f` is `(2π‖ξ‖)^s 𝓕 f ξ` (`SchwartzMap.integrable_rieszDeriv`,
`SchwartzMap.fourier_rieszDeriv`).

## The argument

Assume that `F` is complete. Otherwise every Bochner integral in `F` is zero by convention, so
`D^s f = 0` at every order and the bound is trivial. For `s = 0` the operator is then the identity,
and the bound is the decay of `f` itself. Let `s ≠ 0`. A cutoff `χ` splits the symbol. The high
frequencies `(1 - χ) (2π‖ξ‖)^s` multiply Schwartz space into itself. Away from `ξ = 0`, the low
frequencies are a sum over `n ∈ ℕ` of the dilates `2^(-ns) k(2^n ξ)` of one Schwartz function `k`
supported in an annulus, so their contribution is the sum of the convolutions of `f` with
`2^(-n(d + s)) (𝓕⁻ k)(2^(-n) x)`. The `n`-th convolution is at most a constant times
`2^(-n(d + s)) (1 + 2^(-n) ‖x‖) ^ (-m)` for every `m`
(`SchwartzMap.exists_norm_fourierInv_dyadicPiece_smul_le`). For `m > d + s` and `x ≠ 0` these bounds
sum to at most `C ‖x‖ ^ (-(d + s))`. Near `x = 0`, where this is useless, `D^s f` is bounded by the
`L¹` norm of `(2π‖ξ‖)^s 𝓕 f`.

## References

* N. S. Landkof, *Foundations of Modern Potential Theory*, Chapter I, §3, (1.3.16) and Lemma 1.1,
  p. 74, for smooth functions of compact support and `s > 0`.
-/

public section

open FourierTransform MeasureTheory Module
open scoped SchwartzMap ContDiff

namespace SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The low frequencies of the Riesz derivative of order `s ≠ 0` decay like `‖x‖ ^ (-(d + s))`. -/
private theorem exists_norm_fourierInv_lowFreq_le (χ : ContDiffBump (0 : E))
    (f : 𝓢(E, F)) {s : ℝ} (hs : -(finrank ℝ E : ℝ) < s) (hs₀ : s ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, x ≠ 0 →
      ‖𝓕⁻ (fun ξ ↦ (χ ξ * (2 * Real.pi * ‖ξ‖) ^ s) • 𝓕 f ξ) x‖ ≤
        C * ‖x‖ ^ (-(finrank ℝ E + s)) := by
  have ha : 0 < finrank ℝ E + s := by linarith
  let k := χ.littlewoodPaleyPiece (TauCeti.contDiffOn_ofReal_two_pi_mul_norm_rpow s) 0
  let G : ℕ → E → F := fun n ξ ↦ 𝓕 (dyadicPiece s k n : E → ℂ) ξ • 𝓕 f ξ
  obtain ⟨m, hm⟩ := exists_nat_gt ((finrank ℝ E : ℝ) + s)
  obtain ⟨A, hA₀, hA⟩ := exists_norm_fourierInv_dyadicPiece_smul_le s k f m
  obtain ⟨B, hB₀, hB⟩ := TauCeti.exists_tsum_zpow_rpow_mul_one_add_rpow_neg_le ha hm
  -- The dyadic pieces of the transform sum to its low-frequency part, also in `L¹`.
  have hGsum (ξ : E) : ∑' n, G n ξ = (χ ξ * (2 * Real.pi * ‖ξ‖) ^ s) • 𝓕 f ξ := by
    have h := (TauCeti.RieszCutoff.hasSum_annulus hs₀ χ ξ).smul_const (𝓕 f ξ)
    simpa only [G, fourier_dyadicPiece, Complex.coe_smul] using h.tsum_eq
  obtain ⟨hGi, hGs⟩ := summable_integral_norm_fourier_dyadicPiece_smul k f hs
  refine ⟨A * B, by positivity, fun x hx ↦ ?_⟩
  have hx₀ : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hsum : HasSum (fun n ↦ 𝓕⁻ (G n) x)
      (𝓕⁻ (fun ξ ↦ (χ ξ * (2 * Real.pi * ‖ξ‖) ^ s) • 𝓕 f ξ) x) := by
    simp only [Real.fourierInv_eq_fourier_neg, ← hGsum]
    exact TauCeti.hasSum_fourier_of_summable_integral_norm hGi hGs (-x)
  -- The bounds of the pieces are the terms of negative index of a two-sided dyadic series.
  obtain ⟨hBs, hBle⟩ := hB ‖x‖ hx₀
  have hinj : Function.Injective fun n : ℕ ↦ -(n : ℤ) := neg_injective.comp Nat.cast_injective
  have hterm (n : ℕ) : ‖𝓕⁻ (G n) x‖ ≤ A * (((2 : ℝ) ^ (-(n : ℤ))) ^ (finrank ℝ E + s) *
      (1 + 2 ^ (-(n : ℤ)) * ‖x‖) ^ (-(m : ℝ))) := by
    simpa only [zpow_neg, zpow_natCast] using hA n x
  refine (hsum.norm_le_of_bounded ((hBs.comp_injective hinj).mul_left A).hasSum hterm).trans ?_
  rw [tsum_mul_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((tsum_comp_le_tsum_of_inj hBs (fun _ ↦ by positivity) hinj).trans hBle) hA₀

/-- **Pointwise decay of the Riesz derivative.** In dimension `d`, the Riesz derivative of order
`s > -d` of a Schwartz function is bounded by a multiple of `(1 + ‖x‖) ^ (-(d + s))`. -/
theorem exists_norm_rieszDeriv_le (f : 𝓢(E, F)) {s : ℝ} (hs : -(finrank ℝ E : ℝ) < s) :
    ∃ C : ℝ, ∀ x : E, ‖f.rieszDeriv s x‖ ≤ C * (1 + ‖x‖) ^ (-(finrank ℝ E + s)) := by
  by_cases hF : CompleteSpace F
  swap
  · exact ⟨0, fun x ↦ by simp [rieszDeriv_apply, Real.fourierInv_eq,
      integral_of_not_completeSpace hF]⟩
  rcases eq_or_ne s 0 with rfl | hs₀
  · simpa only [rieszDeriv_zero] using f.exists_norm_le_mul_one_add_norm_rpow _
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨g, hg⟩ := TauCeti.RieszCutoff.exists_schwartz_highFreq s χ (𝓕 f)
  obtain ⟨A, hA₀, hA⟩ := exists_norm_fourierInv_lowFreq_le χ f hs hs₀
  obtain ⟨B, hB⟩ := (𝓕⁻ g).exists_norm_le_mul_one_add_norm_rpow (-(finrank ℝ E + s))
  set M := ∫ ξ, ‖(2 * Real.pi * ‖ξ‖) ^ s • 𝓕 f ξ‖
  have hm := f.integrable_rieszDeriv_symbol_smul_fourier hs
  -- Split the symbol into its low and high frequencies.
  have hsplit (x : E) : f.rieszDeriv s x =
      𝓕⁻ (fun ξ ↦ (χ ξ * (2 * Real.pi * ‖ξ‖) ^ s) • 𝓕 f ξ) x + (𝓕⁻ g) x := by
    have he : (fun ξ ↦ (χ ξ * (2 * Real.pi * ‖ξ‖) ^ s) • 𝓕 f ξ) =
        (fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ s • 𝓕 f ξ) - g := by
      funext ξ
      rw [Pi.sub_apply, hg, ← sub_smul]
      ring_nf
    rw [he, hm.fourierInv_sub g.integrable, fourierInv_coe, Pi.sub_apply, sub_add_cancel,
      rieszDeriv_apply]
  -- Near the origin the Riesz derivative is bounded by the `L¹` norm of its transform.
  have hM (x : E) : ‖f.rieszDeriv s x‖ ≤ M := by
    rw [rieszDeriv_apply, Real.fourierInv_eq_fourier_neg]
    exact Real.norm_fourier_le_integral_norm _ _
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hB₀ : 0 ≤ B := by simpa using (norm_nonneg _).trans (hB 0)
  refine ⟨(M + A) * 2 ^ (finrank ℝ E + s) + B, fun x ↦ ?_⟩
  refine Real.le_mul_one_add_rpow_neg (by linarith) hA₀ hB₀ hM₀ (norm_nonneg x) (hM x) fun hx ↦ ?_
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add (hA x (norm_ne_zero_iff.1 hx)) (hB x))

/-- The Riesz derivative of nonnegative order of a Schwartz function is integrable. -/
theorem integrable_rieszDeriv (f : 𝓢(E, F)) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (f.rieszDeriv s) := by
  rcases hs.eq_or_lt with rfl | hs
  · by_cases hF : CompleteSpace F
    · simpa only [rieszDeriv_zero] using f.integrable
    · refine (integrable_zero E F volume).congr (.of_forall fun x ↦ ?_)
      simp [rieszDeriv_apply, Real.fourierInv_eq, integral_of_not_completeSpace hF]
  obtain ⟨C, hC⟩ := f.exists_norm_rieszDeriv_le (s := s)
    (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])
  exact ((integrable_one_add_norm (by linarith)).const_mul C).mono'
    (f.uniformContinuous_rieszDeriv s).continuous.aestronglyMeasurable (.of_forall hC)

/-- For `s ≥ 0`, the Fourier transform of the Riesz derivative of order `s` of a Schwartz function
`f` is the weighted transform `(2π‖ξ‖)^s • 𝓕 f ξ` that defines it. -/
theorem fourier_rieszDeriv (f : 𝓢(E, F)) {s : ℝ} (hs : 0 ≤ s) :
    𝓕 (f.rieszDeriv s) = fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ s • 𝓕 f ξ := by
  by_cases hF : CompleteSpace F
  swap
  · funext ξ
    simp [fourier_coe, Real.fourier_eq, integral_of_not_completeSpace hF]
  rcases hs.eq_or_lt with rfl | hs₀
  · simp only [rieszDeriv_zero, Real.rpow_zero, one_smul, fourier_coe]
  have hc : Continuous fun ξ : E ↦ (2 * Real.pi * ‖ξ‖) ^ s • 𝓕 f ξ :=
    (Continuous.rpow_const (by fun_prop) fun _ ↦ .inr hs).smul (𝓕 f).continuous
  have hi := f.integrable_rieszDeriv_symbol_smul_fourier (s := s)
    (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])
  have he : f.rieszDeriv s = 𝓕⁻ fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ s • 𝓕 f ξ :=
    funext (f.rieszDeriv_apply s)
  have h := f.integrable_rieszDeriv hs
  rw [he] at h ⊢
  refine hc.fourier_fourierInv_eq hi ?_
  simpa only [Real.fourierInv_eq_fourier_neg, neg_neg] using h.comp_neg

end SchwartzMap
