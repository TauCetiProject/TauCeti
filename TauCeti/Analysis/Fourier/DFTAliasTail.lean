/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DiffContOnCl
public import TauCeti.Analysis.Fourier.Aliasing
public import TauCeti.Analysis.Fourier.FourierCoeffOn
public import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Complex.Taylor.GeometricRemainder

/-!
# Certified alias bounds for the discrete Fourier transform

The normalized DFT of samples on a circle recovers a scaled Taylor coefficient up to a geometric
alias tail. For `H` holomorphic on `ball 0 ρ`, continuous on its closure and bounded by `M`
on `sphere 0 ρ`, and `0 ≤ r < ρ`, `norm_normalizedDFT_sub_taylorCoeff_le` bounds the difference
between the normalized negative-exponent DFT of `H (r * exp (2πi j/N))` and the scaled Taylor
coefficient `H⁽ᵏ⁾(0) / k! * rᵏ` by `M * (r/ρ)^(k+N) / (1 - (r/ρ)^N)`, for `k < N`.
-/

public section

namespace TauCeti

open Complex Metric Real
open scoped BigOperators

noncomputable section

private noncomputable def scaledCoeff (H : ℂ → ℂ) (r : ℝ) (n : ℕ) : ℂ :=
  (iteratedDeriv n H 0 / (n.factorial : ℂ)) * (r : ℂ) ^ n

private noncomputable def circleRestriction (H : ℂ → ℂ) (r : ℝ) (θ : ℝ) : ℂ :=
  H ((r : ℂ) * circleMap 0 1 θ)

private lemma hasSum_scaledCoeff (H : ℂ → ℂ) (ρ r : ℝ)
    (hH : DiffContOnCl ℂ H (ball (0 : ℂ) ρ)) (hr : 0 ≤ r) (hrρ : r < ρ)
    (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ z ^ n * scaledCoeff H r n) (H ((r : ℂ) * z)) := by
  have hrz : (r : ℂ) * z ∈ ball (0 : ℂ) ρ := by
    simpa only [smul_eq_mul] using TauCeti.smul_mem_ball_zero_of_norm_mul_le (c := (r : ℂ))
      (R := 1) (hr.trans_lt hrρ) (by simpa [abs_of_nonneg hr] using hrρ.le) hz
  have ht := Complex.hasSum_taylorSeries_on_ball hH.differentiableOn hrz
  refine ht.congr_fun fun n ↦ ?_
  simp only [scaledCoeff, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_pow]
  ring

/-- Rescaling by `r < ρ` maps the unit disc into the disc of radius `ρ`. -/
private lemma diffContOnCl_comp_ofReal_mul (H : ℂ → ℂ) (ρ r : ℝ)
    (hH : DiffContOnCl ℂ H (ball (0 : ℂ) ρ)) (hr : 0 ≤ r) (hrρ : r < ρ) :
    DiffContOnCl ℂ (fun z ↦ H ((r : ℂ) * z)) (ball (0 : ℂ) 1) := by
  simpa only [smul_eq_mul] using hH.comp_smul_ball (a := (r : ℂ)) (R := 1)
    (hr.trans_lt hrρ) (by simpa [abs_of_nonneg hr] using hrρ.le)

private lemma fourierCoeff_circleRestriction_nat (H : ℂ → ℂ) (ρ r : ℝ)
    (hH : DiffContOnCl ℂ H (ball (0 : ℂ) ρ)) (hr : 0 ≤ r) (hrρ : r < ρ)
    (n : ℕ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (circleRestriction H r) n = scaledCoeff H r n := by
  have hscaled := diffContOnCl_comp_ofReal_mul H ρ r hH hr hrρ
  exact hscaled.fourierCoeffOn_circleMap_eq_of_hasSum (hasSum_scaledCoeff H ρ r hH hr hrρ) n

private lemma fourierCoeff_circleRestriction_neg (H : ℂ → ℂ) (ρ r : ℝ)
    (hH : DiffContOnCl ℂ H (ball (0 : ℂ) ρ)) (hr : 0 ≤ r) (hrρ : r < ρ)
    {n : ℤ} (hn : n < 0) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (circleRestriction H r) n = 0 := by
  have hscaled := diffContOnCl_comp_ofReal_mul H ρ r hH hr hrρ
  have h := hscaled.fourierCoeff_comp_toCircle_eq_zero hn
  rw [TauCeti.fourierCoeff_comp_toCircle (fun w ↦ H ((r : ℂ) * w))] at h
  unfold circleRestriction
  exact h

private lemma norm_scaledCoeff_le (H : ℂ → ℂ) (ρ M r : ℝ)
    (hρ : 0 < ρ) (hH : DiffContOnCl ℂ H (ball (0 : ℂ) ρ))
    (hM : ∀ z ∈ sphere (0 : ℂ) ρ, ‖H z‖ ≤ M) (hr : 0 ≤ r) (n : ℕ) :
    ‖scaledCoeff H r n‖ ≤ M * (r / ρ) ^ n := by
  rw [show scaledCoeff H r n =
      ((n.factorial : ℂ)⁻¹ * (r : ℂ) ^ n) • iteratedDeriv n H 0 by
    simp only [scaledCoeff, smul_eq_mul]
    ring]
  simpa only [sub_zero, smul_smul] using
    hH.norm_taylorSeries_term_le hρ hM n (z := (r : ℂ))
      (by simp [abs_of_nonneg hr])

private lemma summable_circleRestriction (H : ℂ → ℂ) (ρ M r : ℝ)
    (hρ : 0 < ρ) (hH : DiffContOnCl ℂ H (ball (0 : ℂ) ρ))
    (hM : ∀ z ∈ sphere (0 : ℂ) ρ, ‖H z‖ ≤ M) (hr : 0 ≤ r) (hrρ : r < ρ) :
    Summable fun n : ℤ ↦
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos (circleRestriction H r) n‖ := by
  have hq0 : 0 ≤ r / ρ := div_nonneg hr hρ.le
  have hq1 : r / ρ < 1 := (div_lt_one hρ).2 hrρ
  have hs_nat : Summable fun n : ℕ ↦
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos (circleRestriction H r) n‖ := by
    apply ((summable_geometric_of_lt_one hq0 hq1).mul_left M).of_nonneg_of_le
    · exact fun _ ↦ norm_nonneg _
    · intro n
      rw [fourierCoeff_circleRestriction_nat H ρ r hH hr hrρ n]
      exact norm_scaledCoeff_le H ρ M r hρ hH hM hr n
  have hs_neg_tail : Summable fun n : ℕ ↦
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos (circleRestriction H r) (-((n : ℤ) + 1))‖ := by
    have hzero (n : ℕ) :
        ‖AddCircle.fourierCoeffOn Real.two_pi_pos
          (circleRestriction H r) (-((n : ℤ) + 1))‖ = 0 := by
      rw [fourierCoeff_circleRestriction_neg H ρ r hH hr hrρ (by omega), norm_zero]
    simpa only [hzero] using (summable_zero : Summable fun _ : ℕ ↦ (0 : ℝ))
  exact Summable.of_nat_of_neg_add_one hs_nat hs_neg_tail

private lemma continuousOn_circleRestriction (H : ℂ → ℂ) (ρ r : ℝ)
    (hH : DiffContOnCl ℂ H (ball (0 : ℂ) ρ)) (hr : 0 ≤ r) (hrρ : r < ρ) :
    ContinuousOn (circleRestriction H r) (Set.Icc 0 (2 * π)) := by
  have hscaled := diffContOnCl_comp_ofReal_mul H ρ r hH hr hrρ
  refine hscaled.continuousOn_ball.comp (by fun_prop) ?_
  intro θ _hθ
  simp only [mem_closedBall_zero_iff, norm_circleMap_zero, abs_one, le_refl]

private lemma sampleDFT_circleRestriction_eq (H : ℂ → ℂ) (r : ℝ)
    (N : ℕ) [NeZero N] (k : ℕ) :
    TauCeti.sampleDFT N (circleRestriction H r) k =
      (N : ℂ)⁻¹ * ZMod.dft (fun j : ZMod N ↦
        H ((r : ℂ) * Complex.exp
          (2 * (Real.pi : ℂ) * Complex.I * (j.val : ℂ) / (N : ℂ)))) (k : ZMod N) := by
  have hfun : (fun j : ZMod N ↦ circleRestriction H r (2 * π * j.val / N)) =
      (fun j : ZMod N ↦ H ((r : ℂ) * Complex.exp
        (2 * (Real.pi : ℂ) * Complex.I * (j.val : ℂ) / (N : ℂ)))) := by
    funext j
    simp only [circleRestriction, circleMap, zero_add]
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_natCast]
    apply congrArg (fun z : ℂ ↦ H ((r : ℂ) * Complex.exp z))
    ring
  rw [TauCeti.sampleDFT_def, hfun]
  simp only [Int.cast_natCast]

/-- If `H` is holomorphic on `ball 0 ρ`, continuous on its closure, and bounded by `M` on
`sphere 0 ρ`, then for `0 ≤ r < ρ` and `k < N` the normalized negative-exponent DFT of the
`N` samples `H (r * exp (2πi j/N))` differs from `H⁽ᵏ⁾(0) / k! * rᵏ` by at most
`M * (r/ρ)^(k+N) / (1 - (r/ρ)^N)`. -/
theorem norm_normalizedDFT_sub_taylorCoeff_le
    (H : ℂ → ℂ) (ρ M r : ℝ)
    (hH : DiffContOnCl ℂ H (ball (0 : ℂ) ρ))
    (hM : ∀ z ∈ sphere (0 : ℂ) ρ, ‖H z‖ ≤ M)
    (hr : 0 ≤ r) (hrρ : r < ρ) (N : ℕ) [NeZero N]
    (k : ℕ) (hk : k < N) :
    ‖(N : ℂ)⁻¹ * ZMod.dft (fun j : ZMod N ↦
        H ((r : ℂ) * Complex.exp
          (2 * (Real.pi : ℂ) * Complex.I * (j.val : ℂ) / (N : ℂ)))) (k : ZMod N) -
      (iteratedDeriv k H 0 / (k.factorial : ℂ)) * (r : ℂ) ^ k‖ ≤
      M * (r / ρ) ^ (k + N) / (1 - (r / ρ) ^ N) := by
  have hρ : 0 < ρ := hr.trans_lt hrρ
  have hs := summable_circleRestriction H ρ M r hρ hH hM hr hrρ
  have hf := continuousOn_circleRestriction H ρ r hH hr hrρ
  have halias := (TauCeti.hasSum_sampleDFT_and_norm_sub_le
    (N := N) (circleRestriction H r) hf hs (k : ℤ)).2
  rw [sampleDFT_circleRestriction_eq H r N k,
    fourierCoeff_circleRestriction_nat H ρ r hH hr hrρ k] at halias
  exact halias.trans (tsum_norm_alias_le_geometric
    (AddCircle.fourierCoeffOn Real.two_pi_pos (circleRestriction H r)) M (r / ρ)
    N k (div_nonneg hr hρ.le) ((div_lt_one hρ).2 hrρ) hk
    (fourierCoeff_circleRestriction_neg H ρ r hH hr hrρ)
    (fun n ↦ by
      rw [fourierCoeff_circleRestriction_nat H ρ r hH hr hrρ n]
      exact norm_scaledCoeff_le H ρ M r hρ hH hM hr n))

end

end TauCeti
