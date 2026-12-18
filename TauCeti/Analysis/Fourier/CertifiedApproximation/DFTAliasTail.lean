/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.TaylorSeries
public import TauCeti.Analysis.Fourier.Aliasing
public import TauCeti.Analysis.Fourier.FourierCoeffOn
public import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff
public import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Certified alias bounds for the discrete Fourier transform

The normalized DFT of samples on a circle recovers a scaled Taylor coefficient up to a geometric
alias tail. `norm_normalizedDFT_sub_taylorCoeff_le` gives the error bound for `k < N`.
-/

public section

namespace TauCetiRoadmap.CertifiedFourierApproximation

open Complex Metric Real
open scoped BigOperators

noncomputable section

private noncomputable def scaledCoeff (H : ℂ → ℂ) (r : ℝ) (n : ℕ) : ℂ :=
  (iteratedDeriv n H 0 / (n.factorial : ℂ)) * (r : ℂ) ^ n

private noncomputable def circleRestriction (H : ℂ → ℂ) (r : ℝ) (θ : ℝ) : ℂ :=
  H ((r : ℂ) * circleMap 0 1 θ)

private lemma scaled_diffContOnCl (H : ℂ → ℂ) (ρ r : ℝ)
    (hH : DiffContOnCl ℂ H (ball (0 : ℂ) ρ)) (hr : 0 < r) (hrρ : r < ρ) :
    DiffContOnCl ℂ (fun z : ℂ ↦ H ((r : ℂ) * z)) (ball 0 1) := by
  have hscale : DiffContOnCl ℂ (fun z : ℂ ↦ (r : ℂ) * z) (ball 0 1) :=
    ((differentiable_const (c := (r : ℂ))).mul differentiable_id).diffContOnCl
  apply hH.comp hscale
  intro z hz
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr]
  calc
    r * ‖z‖ < r * 1 := mul_lt_mul_of_pos_left hz hr
    _ = r := mul_one r
    _ < ρ := hrρ

private lemma hasSum_scaledCoeff (H : ℂ → ℂ) (ρ r : ℝ)
    (hH : DiffContOnCl ℂ H (ball (0 : ℂ) ρ)) (hr : 0 < r) (hrρ : r < ρ)
    (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ z ^ n * scaledCoeff H r n) (H ((r : ℂ) * z)) := by
  have hrz : (r : ℂ) * z ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr]
    calc
      r * ‖z‖ < r * 1 := mul_lt_mul_of_pos_left hz hr
      _ = r := mul_one r
      _ < ρ := hrρ
  have ht := Complex.hasSum_taylorSeries_on_ball hH.differentiableOn hrz
  refine ht.congr_fun fun n ↦ ?_
  simp only [scaledCoeff, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_pow]
  ring

private lemma fourierCoeff_circleRestriction_nat (H : ℂ → ℂ) (ρ r : ℝ)
    (hH : DiffContOnCl ℂ H (ball (0 : ℂ) ρ)) (hr : 0 < r) (hrρ : r < ρ)
    (n : ℕ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (circleRestriction H r) n = scaledCoeff H r n := by
  change AddCircle.fourierCoeffOn Real.two_pi_pos
    (fun θ ↦ H ((r : ℂ) * circleMap 0 1 θ)) n = scaledCoeff H r n
  exact (scaled_diffContOnCl H ρ r hH hr hrρ).fourierCoeffOn_circleMap_eq_of_hasSum
    (hasSum_scaledCoeff H ρ r hH hr hrρ) n

private lemma fourierCoeff_circleRestriction_neg (H : ℂ → ℂ) (ρ r : ℝ)
    (hH : DiffContOnCl ℂ H (ball (0 : ℂ) ρ)) (hr : 0 < r) (hrρ : r < ρ)
    {n : ℤ} (hn : n < 0) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (circleRestriction H r) n = 0 := by
  change AddCircle.fourierCoeffOn Real.two_pi_pos
    (fun θ ↦ H ((r : ℂ) * circleMap 0 1 θ)) n = 0
  have h := (scaled_diffContOnCl H ρ r hH hr hrρ).fourierCoeff_comp_toCircle_eq_zero hn
  rw [TauCeti.fourierCoeff_comp_toCircle (fun w ↦ H ((r : ℂ) * w))] at h
  simpa only [circleRestriction] using h

private lemma norm_scaledCoeff_le (H : ℂ → ℂ) (ρ M r : ℝ)
    (hρ : 0 < ρ) (hH : DiffContOnCl ℂ H (ball (0 : ℂ) ρ))
    (hM : ∀ z ∈ sphere (0 : ℂ) ρ, ‖H z‖ ≤ M) (hr : 0 < r) (n : ℕ) :
    ‖scaledCoeff H r n‖ ≤ M * (r / ρ) ^ n := by
  have hd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ hH hM
  have hfac : (0 : ℝ) < n.factorial := by positivity
  simp only [scaledCoeff, norm_mul, norm_div, Complex.norm_natCast, norm_pow, norm_real,
    Real.norm_eq_abs, abs_of_pos hr]
  calc
    ‖iteratedDeriv n H 0‖ / ↑n.factorial * r ^ n ≤
        (↑n.factorial * M / ρ ^ n) / ↑n.factorial * r ^ n := by gcongr
    _ = M * (r / ρ) ^ n := by
      rw [div_pow]
      field_simp [ne_of_gt hfac, ne_of_gt hρ]

private lemma summable_circleRestriction (H : ℂ → ℂ) (ρ M r : ℝ)
    (hρ : 0 < ρ) (hH : DiffContOnCl ℂ H (ball (0 : ℂ) ρ))
    (hM : ∀ z ∈ sphere (0 : ℂ) ρ, ‖H z‖ ≤ M) (hr : 0 < r) (hrρ : r < ρ) :
    Summable fun n : ℤ ↦
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos (circleRestriction H r) n‖ := by
  have hq0 : 0 ≤ r / ρ := div_nonneg hr.le hρ.le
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
  have hs_neg : Summable fun n : ℕ ↦
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos (circleRestriction H r) (-(n : ℤ))‖ := by
    apply (summable_nat_add_iff (f := fun n : ℕ ↦
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos (circleRestriction H r) (-(n : ℤ))‖) 1).1
    simpa only [Nat.cast_add, Nat.cast_one] using hs_neg_tail
  exact summable_int_iff_summable_nat_and_neg.2 ⟨hs_nat, hs_neg⟩

private lemma continuousOn_circleRestriction (H : ℂ → ℂ) (ρ r : ℝ)
    (hH : DiffContOnCl ℂ H (ball (0 : ℂ) ρ)) (hr : 0 < r) (hrρ : r < ρ) :
    ContinuousOn (circleRestriction H r) (Set.Icc 0 (2 * π)) := by
  refine (scaled_diffContOnCl H ρ r hH hr hrρ).continuousOn_ball.comp (by fun_prop) ?_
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
    norm_num
    apply congrArg (fun z : ℂ ↦ H ((r : ℂ) * Complex.exp z))
    simp only [ZMod.cast_eq_val, Complex.ofReal_natCast]
    ring
  rw [TauCeti.sampleDFT_def, hfun]
  simp only [Int.cast_natCast]

private lemma aliasError_le (f : ℝ → ℂ) (A : ℕ → ℂ) (M q : ℝ)
    (N k : ℕ) [NeZero N] (hM0 : 0 ≤ M) (hq0 : 0 ≤ q) (hq1 : q < 1) (hk : k < N)
    (hcoeff_nat : ∀ n : ℕ, AddCircle.fourierCoeffOn Real.two_pi_pos f n = A n)
    (hcoeff_neg : ∀ {n : ℤ}, n < 0 → AddCircle.fourierCoeffOn Real.two_pi_pos f n = 0)
    (hA_bound : ∀ n : ℕ, ‖A n‖ ≤ M * q ^ n) :
    (∑' l : ℤ, if l = 0 then 0 else
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos f ((k : ℤ) + l * N)‖) ≤
      M * q ^ (k + N) / (1 - q ^ N) := by
  let err : ℤ → ℝ := fun l ↦ if l = 0 then 0 else
    ‖AddCircle.fourierCoeffOn Real.two_pi_pos f ((k : ℤ) + l * N)‖
  let major : ℕ → ℝ := fun n ↦ M * q ^ (k + N) * (q ^ N) ^ n
  have hN0 : N ≠ 0 := NeZero.ne N
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
  have herr_neg (l : ℤ) (hl : l < 0) : err l = 0 := by
    simp only [err]
    split
    · rfl
    · rw [hcoeff_neg, norm_zero]
      have hl1 : l ≤ -1 := by omega
      have hmul : l * (N : ℤ) ≤ -1 * N :=
        mul_le_mul_of_nonneg_right hl1 (by exact_mod_cast hNpos.le)
      have _hkz : (k : ℤ) < N := by exact_mod_cast hk
      omega
  have hqN0 : 0 ≤ q ^ N := pow_nonneg hq0 N
  have hqN1 : q ^ N < 1 := pow_lt_one₀ hq0 hq1 hN0
  have hmajor : Summable major :=
    (summable_geometric_of_lt_one hqN0 hqN1).mul_left (M * q ^ (k + N))
  have herr_succ (n : ℕ) : err ((n + 1 : ℕ) : ℤ) ≤ major n := by
    simp only [err]
    split
    · simp only [major]; positivity
    · have hindex : (k : ℤ) + ((n + 1 : ℕ) : ℤ) * N = ((k + (n + 1) * N : ℕ) : ℤ) := by
        push_cast; ring
      rw [hindex, hcoeff_nat]
      refine (hA_bound (k + (n + 1) * N)).trans_eq ?_
      simp only [major]
      rw [show k + (n + 1) * N = (k + N) + N * n by ring, pow_add, pow_mul]
      ring
  have herr_tail : Summable fun n : ℕ ↦ err ((n + 1 : ℕ) : ℤ) :=
    hmajor.of_nonneg_of_le (fun _ ↦ by simp only [err]; positivity) herr_succ
  have herr_nat : Summable fun n : ℕ ↦ err (n : ℤ) := by
    apply (summable_nat_add_iff (f := fun n : ℕ ↦ err (n : ℤ)) 1).1
    simpa only [Nat.cast_add, Nat.cast_one] using herr_tail
  have herr_reindex : (∑' l : ℤ, err l) = ∑' n : ℕ, err (n : ℤ) := by
    exact ((TauCeti.hasSum_int_iff_natCast_sub (k := 0) (by simpa using herr_neg)).2
      (by simpa using herr_nat.hasSum)).tsum_eq
  change (∑' l : ℤ, err l) ≤ _
  rw [herr_reindex, tsum_eq_zero_add' herr_tail]
  simp only [Nat.cast_zero, show err 0 = 0 by simp [err], zero_add]
  calc
    (∑' n : ℕ, err ((n + 1 : ℕ) : ℤ)) ≤ ∑' n : ℕ, major n :=
      herr_tail.tsum_le_tsum herr_succ hmajor
    _ = M * q ^ (k + N) * ∑' n : ℕ, (q ^ N) ^ n := by
      simpa only [major] using
        (summable_geometric_of_lt_one hqN0 hqN1).tsum_mul_left (M * q ^ (k + N))
    _ = M * q ^ (k + N) / (1 - q ^ N) := by
      rw [tsum_geometric_of_lt_one hqN0 hqN1]
      field_simp

/-- Geometric alias remainder for the normalized negative-exponent native DFT. -/
theorem norm_normalizedDFT_sub_taylorCoeff_le
    (H : ℂ → ℂ) (ρ M r : ℝ)
    (hH : DiffContOnCl ℂ H (ball (0 : ℂ) ρ))
    (hM : ∀ z ∈ sphere (0 : ℂ) ρ, ‖H z‖ ≤ M)
    (hr : 0 < r) (hrρ : r < ρ) (N : ℕ) [NeZero N]
    (k : ℕ) (hk : k < N) :
    ‖(N : ℂ)⁻¹ * ZMod.dft (fun j : ZMod N ↦
        H ((r : ℂ) * Complex.exp
          (2 * (Real.pi : ℂ) * Complex.I * (j.val : ℂ) / (N : ℂ)))) (k : ZMod N) -
      (iteratedDeriv k H 0 / (k.factorial : ℂ)) * (r : ℂ) ^ k‖ ≤
      M * (r / ρ) ^ (k + N) / (1 - (r / ρ) ^ N) := by
  have hρ : 0 < ρ := hr.trans hrρ
  have hM0 : 0 ≤ M := by
    refine (norm_nonneg (H (ρ : ℂ))).trans (hM (ρ : ℂ) ?_)
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  have hs := summable_circleRestriction H ρ M r hρ hH hM hr hrρ
  have hf := continuousOn_circleRestriction H ρ r hH hr hrρ
  have halias := (TauCeti.hasSum_sampleDFT_and_norm_sub_le
    (N := N) (circleRestriction H r) hf hs (k : ℤ)).2
  rw [sampleDFT_circleRestriction_eq H r N k,
    fourierCoeff_circleRestriction_nat H ρ r hH hr hrρ k] at halias
  exact halias.trans (aliasError_le (circleRestriction H r) (scaledCoeff H r) M (r / ρ)
    N k hM0 (div_nonneg hr.le hρ.le) ((div_lt_one hρ).2 hrρ) hk
    (fourierCoeff_circleRestriction_nat H ρ r hH hr hrρ)
    (fourierCoeff_circleRestriction_neg H ρ r hH hr hrρ)
    (norm_scaledCoeff_le H ρ M r hρ hH hM hr))

end

end TauCetiRoadmap.CertifiedFourierApproximation
