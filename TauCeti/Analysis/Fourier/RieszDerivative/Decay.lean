/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszDerivative.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Decay
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Convolution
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

(`SchwartzMap.exists_norm_rieszDeriv_le`). For `s > 0` this makes `D^s f` integrable, and for
`s < 0` it is the decay at infinity of the Riesz potential of order `-s` of `f`.

## The argument

A cutoff `χ` splits the symbol. The high frequencies `(1 - χ) (2π‖ξ‖)^s` multiply Schwartz space
into itself. The low frequencies are a sum over `n ∈ ℕ` of the dilates `2^(-ns) k(2^n ξ)` of one
Schwartz function `k` supported in an annulus, so their contribution is the sum of the convolutions
of `f` with `2^(-n(d + s)) (𝓕⁻ k)(2^(-n) x)`. The `n`-th convolution is at most a constant times
`2^(-n(d + s)) (1 + 2^(-n) ‖x‖) ^ (-m)` for every `m`, and for `m > d + s` these bounds sum to a
multiple of `‖x‖ ^ (-(d + s))`.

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

/-- The kernel of the `n`-th dyadic piece is an amplitude times a dilate of one Schwartz
function. -/
private theorem norm_dyadicPiece_apply (s : ℝ) (k : 𝓢(E, ℂ)) (n : ℕ) (y : E) :
    ‖dyadicPiece s k n y‖ =
      (((2 : ℝ) ^ n)⁻¹) ^ (finrank ℝ E + s) * ‖𝓕⁻ k (((2 : ℝ) ^ n)⁻¹ • y)‖ := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [dyadicPiece_def, smul_apply, fourierInv_coe, coe_dilate, TauCeti.fourierInv_comp_smul,
    norm_smul, norm_smul, fourierInv_coe, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs,
    abs_of_pos (pow_pos h2 _), abs_of_pos (Real.rpow_pos_of_pos h2 _), ← mul_assoc,
    Real.inv_rpow h2.le, Real.rpow_add h2, Real.rpow_natCast, Real.rpow_neg h2.le, mul_inv,
    mul_comm ((2 ^ n : ℝ) ^ s)⁻¹]

/-- The kernel of the `n`-th dyadic piece has size `2^(-n(d + s))` and decays to any order beyond
the scale `2^n`, uniformly in `n` and, up to a polynomial factor, under translation. -/
private theorem exists_norm_dyadicPiece_apply_le (s : ℝ) (k : 𝓢(E, ℂ)) (m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (x y : E),
      ‖dyadicPiece s k n y‖ ≤ A * ((((2 : ℝ) ^ n)⁻¹) ^ (finrank ℝ E + s) *
        (1 + ((2 : ℝ) ^ n)⁻¹ * ‖x‖) ^ (-(m : ℝ))) * (1 + ‖x - y‖) ^ m := by
  obtain ⟨A, hA₀, hA⟩ := (𝓕⁻ k).exists_norm_le_mul_one_add_norm_pow_inv (E' := E) m
  refine ⟨A, hA₀, fun n x y ↦ ?_⟩
  set ε : ℝ := ((2 : ℝ) ^ n)⁻¹
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have hy : 1 + ‖ε • x‖ ≤ (1 + ‖x - y‖) * (1 + ‖ε • y‖) := by
    calc 1 + ‖ε • x‖ = 1 + ‖ε • (x - y) + ε • y‖ := by rw [← smul_add, sub_add_cancel]
      _ ≤ (1 + ‖ε • (x - y)‖) * (1 + ‖ε • y‖) := TauCeti.one_add_norm_add_le _ _
      _ ≤ _ := by
        gcongr
        rw [norm_smul, Real.norm_of_nonneg hε.le]
        exact mul_le_of_le_one_left (norm_nonneg _) hε1
  have hx : ((1 + ‖ε • x‖) ^ m)⁻¹ = (1 + ε * ‖x‖) ^ (-(m : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, norm_smul, Real.norm_of_nonneg hε.le]
  have hk := hA _ _ _ hy
  rw [hx] at hk
  rw [norm_dyadicPiece_apply]
  calc _ ≤ ε ^ (finrank ℝ E + s) *
        (A * (1 + ‖x - y‖) ^ m * (1 + ε * ‖x‖) ^ (-(m : ℝ))) := by gcongr
    _ = _ := by ring

/-- The contribution of the `n`-th dyadic piece of the symbol: it has size `2^(-n(d + s))` and
decays to any order beyond the scale `2^n`. -/
private theorem exists_norm_fourierInv_dyadicPiece_smul_le [CompleteSpace F] (s : ℝ)
    (k : 𝓢(E, ℂ)) (f : 𝓢(E, F)) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : E),
      ‖𝓕⁻ (fun ξ ↦ 𝓕 (dyadicPiece s k n : E → ℂ) ξ • 𝓕 f ξ) x‖ ≤
        C * ((((2 : ℝ) ^ n)⁻¹) ^ (finrank ℝ E + s) *
          (1 + ((2 : ℝ) ^ n)⁻¹ * ‖x‖) ^ (-(m : ℝ))) := by
  obtain ⟨A, hA₀, hA⟩ := exists_norm_dyadicPiece_apply_le s k m
  have hw : Integrable fun z ↦ (1 + ‖z‖) ^ m * ‖f z‖ := by
    refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (.of_forall fun z ↦ by positivity)).2 ?_⟩
    exact (f.lintegral_one_add_norm_pow_mul_norm_le (𝕜 := ℝ) m).trans_lt ENNReal.ofReal_lt_top
  refine ⟨A * ∫ z, (1 + ‖z‖) ^ m * ‖f z‖, by positivity, fun n x ↦ ?_⟩
  set D : ℝ := (((2 : ℝ) ^ n)⁻¹) ^ (finrank ℝ E + s) * (1 + ((2 : ℝ) ^ n)⁻¹ * ‖x‖) ^ (-(m : ℝ))
  -- The inverse transform of the product is the convolution of `f` with the kernel of the piece.
  have hconv := Real.convolution_fourierInv_eq (.lsmul ℂ ℂ)
    (dyadicPiece s k n).integrable (𝓕 f : 𝓢(E, F)).integrable x
  simp only [ContinuousLinearMap.lsmul_apply] at hconv
  rw [← hconv, ← fourierInv_coe, fourierInv_fourier_eq, convolution_def]
  calc _ ≤ ∫ y, A * D * ((1 + ‖x - y‖) ^ m * ‖f (x - y)‖) := by
        refine norm_integral_le_of_norm_le ((hw.comp_sub_left x).const_mul _)
          (.of_forall fun y ↦ ?_)
        rw [ContinuousLinearMap.lsmul_apply, norm_smul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hA n x y) (norm_nonneg _)
    _ = _ := by
        rw [integral_const_mul,
          integral_sub_left_eq_self (fun z ↦ (1 + ‖z‖) ^ m * ‖f z‖) volume x]
        ring

/-- The dyadic pieces of the low frequencies of `𝓕 f` are integrable, with summable `L¹` norms. -/
private theorem summable_integral_norm_fourier_dyadicPiece_smul (k : 𝓢(E, ℂ)) (f : 𝓢(E, F))
    {s : ℝ} (hs : -(finrank ℝ E : ℝ) < s) :
    (∀ n, Integrable fun ξ ↦ 𝓕 (dyadicPiece s k n : E → ℂ) ξ • 𝓕 f ξ) ∧
      Summable fun n ↦ ∫ ξ, ‖𝓕 (dyadicPiece s k n : E → ℂ) ξ • 𝓕 f ξ‖ := by
  have hi (n : ℕ) : Integrable fun ξ ↦ 𝓕 (dyadicPiece s k n : E → ℂ) ξ • 𝓕 f ξ := by
    simp only [← fourier_coe]
    exact (𝓕 (dyadicPiece s k n) : 𝓢(E, ℂ)).integrable.smul_bdd
      (SchwartzMap.seminorm ℝ 0 0 (𝓕 f)) (𝓕 f).continuous.aestronglyMeasurable
      (.of_forall fun ξ ↦ (𝓕 f).norm_le_seminorm ℝ ξ)
  refine ⟨hi, ?_⟩
  have hgeom : Summable fun n : ℕ ↦ ((2 : ℝ) ^ (-(finrank ℝ E + s))) ^ n :=
    summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  refine .of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (hgeom.mul_right ((∫ ξ, ‖k ξ‖) * SchwartzMap.seminorm ℝ 0 0 (𝓕 f)))
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hk : Integrable fun ξ ↦ ‖k ((2 : ℝ) ^ n • ξ)‖ := (k.integrable.comp_smul h2.ne').norm
  calc ∫ ξ, ‖𝓕 (dyadicPiece s k n : E → ℂ) ξ • 𝓕 f ξ‖
      ≤ ∫ ξ, ((2 : ℝ) ^ n) ^ (-s) * SchwartzMap.seminorm ℝ 0 0 (𝓕 f) *
          ‖k ((2 : ℝ) ^ n • ξ)‖ := by
        refine integral_mono (hi n).norm (hk.const_mul _) fun ξ ↦ ?_
        simp only [fourier_dyadicPiece, norm_smul,
          Real.norm_of_nonneg (Real.rpow_nonneg h2.le (-s))]
        rw [mul_right_comm]
        gcongr
        exact (𝓕 f).norm_le_seminorm ℝ ξ
    _ = _ := by
        rw [integral_const_mul, Measure.integral_comp_smul volume (fun ξ ↦ ‖k ξ‖),
          Real.rpow_pow_comm zero_le_two, neg_add, Real.rpow_add h2,
          Real.rpow_neg h2.le (finrank ℝ E), Real.rpow_natCast, abs_of_pos (by positivity),
          smul_eq_mul]
        ring

/-- The low frequencies of the Riesz derivative of order `s ≠ 0` decay like `‖x‖ ^ (-(d + s))`. -/
private theorem exists_norm_fourierInv_lowFreq_le [CompleteSpace F] (χ : ContDiffBump (0 : E))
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

/-- A quantity bounded by `M`, and off `t = 0` by `A t ^ (-a) + B (1 + t) ^ (-a)`, is at most a
multiple of `(1 + t) ^ (-a)`. -/
private theorem le_mul_one_add_rpow_neg {a A B M t u : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (ht : 0 ≤ t) (hu : u ≤ M)
    (hu' : t ≠ 0 → u ≤ A * t ^ (-a) + B * (1 + t) ^ (-a)) :
    u ≤ ((M + A) * 2 ^ a + B) * (1 + t) ^ (-a) := by
  have h2 : (2 : ℝ) ^ a * (1 + t) ^ (-a) = ((1 + t) / 2) ^ (-a) := by
    rw [Real.div_rpow (by positivity) zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
      mul_comm]
  rw [add_mul, mul_assoc, h2]
  rcases le_total t 1 with h1 | h1
  · have hle : 1 ≤ ((1 + t) / 2) ^ (-a) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity) (by linarith) (by linarith)
    calc u ≤ (M + A) * 1 := by linarith
      _ ≤ (M + A) * ((1 + t) / 2) ^ (-a) := by gcongr
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hle : t ^ (-a) ≤ ((1 + t) / 2) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    refine (hu' (by linarith)).trans (add_le_add_left ?_ _)
    calc A * t ^ (-a) ≤ A * ((1 + t) / 2) ^ (-a) := by gcongr
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hM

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
  refine le_mul_one_add_rpow_neg (by linarith) hA₀ hB₀ hM₀ (norm_nonneg x) (hM x) fun hx ↦ ?_
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add (hA x (norm_ne_zero_iff.1 hx)) (hB x))

end SchwartzMap
