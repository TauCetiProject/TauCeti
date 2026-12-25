/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.PeriodicSobolev
public import TauCeti.NumericalAnalysis.Spectral.TrigInterpolation.Band
import TauCeti.Algebra.Order.Ring.Int.Basic
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Normed.Lp.WeightedSum
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Truncation and interpolation error in the periodic Sobolev norms

For `u : ℝ → ℂ` with Fourier coefficients `cₖ(u)` on `[0, 2π]`, let `P_N u` be the truncated
Fourier series `TauCeti.fourierTrunc N u` and `I_N u` the trigonometric interpolant
`TauCeti.trigInterp N u` at the `2N` nodes `πj/N`, both on the band `-N ≤ k < N`. For
`l ≤ m` and `N ≥ 1` the errors in the periodic Sobolev norm `‖·‖_l`
(`TauCeti.fourierSobolevNorm`) are bounded by `C N^{l - m} |u|_m`, with the periodic Sobolev
seminorm `|u|_m` (`TauCeti.fourierSobolevSeminorm`):

* `‖u - P_N u‖_l ≤ 2 N^{l - m} |u|_m` for every `u`;
* for `m ≥ 1` there is `C`, depending only on `m`, with `‖u - I_N u‖_l ≤ C N^{l - m} |u|_m`
  for every `u` continuous on `[0, 2π]`.

The coefficients of `u - P_N u` are those of `u` off the band. The coefficients of `I_N u` are
the sums `∑ᵣ c_{k + 2Nr}(u)` of the aliases (`TauCeti.hasSum_trigInterpCoeff`), so those of
`u - I_N u` on the band are the sums over `r ≠ 0`. Every frequency off the band and every alias
`k + 2Nr`, `r ≠ 0`, of a frequency on the band has modulus at least `N`, and the Cauchy–Schwarz
inequality against `∑ᵣ |k + 2Nr|^{-2m}` bounds the aliases
(`TauCeti.exists_sq_tsum_ite_abs_ge_add_mul_le`). When `|u|_m` is finite and `m ≥ 1` the
coefficients of `u` are absolutely summable, which the aliasing formula needs; when `|u|_m` is
infinite the bounds are trivial.

## Main results

* `TauCeti.fourierSobolevNorm_sub_fourierTrunc_le`: the truncation error.
* `TauCeti.exists_fourierSobolevNorm_sub_trigInterp_le`: the interpolation error.
* `TauCeti.fourierSobolevNorm_trunc_add_interp_le`: both errors together.

## References

* C. Canuto, M. Y. Hussaini, A. Quarteroni and T. A. Zang, *Spectral Methods: Fundamentals in
  Single Domains*, Springer, 2006, §5.1, (5.1.10), p. 270, and (5.1.19), p. 272.
* J. Shen, T. Tang and L.-L. Wang, *Spectral Methods: Algorithms, Analysis and Applications*,
  Springer, 2011, Theorems 2.1 and 2.3, pp. 34 and 36.
-/

public section

open Complex Real Finset
open scoped ENNReal NNReal

namespace TauCeti

/-! ### Squared norms and weights -/

/-- A bound on the squared norm bounds the norm. -/
private theorem fourierSobolevNorm_le_of_tsum_le {l : ℕ} {v : ℝ → ℂ} {B : ℝ≥0∞}
    (h : ∑' k : ℤ, ENNReal.ofReal ((1 + |(k : ℝ)| ^ (2 * l)) *
      ‖AddCircle.fourierCoeffOn two_pi_pos v k‖ ^ 2) ≤ B ^ 2) :
    fourierSobolevNorm l v ≤ B :=
  (ENNReal.pow_le_pow_left_iff two_ne_zero).1
    (by rwa [fourierSobolevNorm_sq_eq_tsum_ofReal])

private theorem ofReal_inv_natCast_pow {N : ℕ} (hN : 0 < N) (j : ℕ) :
    ENNReal.ofReal (((N : ℝ)⁻¹) ^ j) = ((N : ℝ≥0∞)⁻¹) ^ j := by
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by exact_mod_cast hN),
    ENNReal.ofReal_natCast]

/-- The weight `|j|^{2m}` with a real exponent, as used by the alias bounds. -/
private theorem ofReal_abs_rpow_mul_eNorm_sq (m : ℕ) (j : ℤ) (z : ℂ) :
    ENNReal.ofReal (|(j : ℝ)| ^ (2 * (m : ℝ))) * ‖z‖ₑ ^ 2 =
      ENNReal.ofReal (|(j : ℝ)| ^ (2 * m) * ‖z‖ ^ 2) := by
  rw [show 2 * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Off the band, `1 + |k|^{2l} ≤ 2 (N^{l - m})² |k|^{2m}` for `l ≤ m`. -/
private theorem one_add_abs_pow_le_of_le_abs {l m N : ℕ} (hl : l ≤ m) (hN : 0 < N) {k : ℤ}
    (hk : (N : ℤ) ≤ |k|) :
    1 + |(k : ℝ)| ^ (2 * l) ≤ 2 * (((N : ℝ)⁻¹) ^ (m - l)) ^ 2 * |(k : ℝ)| ^ (2 * m) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hl
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNk : (N : ℝ) ≤ |(k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hk
  have h1 : 1 ≤ |(k : ℝ)| ^ (2 * l) := one_le_pow₀ (hN1.trans hNk)
  have h2 : 1 ≤ (((N : ℝ)⁻¹) ^ j) ^ 2 * |(k : ℝ)| ^ (2 * j) := by
    have hq : 1 ≤ |(k : ℝ)| / N := (one_le_div (by positivity)).2 hNk
    calc (1 : ℝ) ≤ ((|(k : ℝ)| / N) ^ j) ^ 2 := one_le_pow₀ (one_le_pow₀ hq)
      _ = _ := by rw [div_eq_mul_inv, mul_pow, mul_pow, ← pow_mul]; ring
  calc 1 + |(k : ℝ)| ^ (2 * l) ≤ 2 * |(k : ℝ)| ^ (2 * l) := by linarith
    _ ≤ 2 * |(k : ℝ)| ^ (2 * l) * ((((N : ℝ)⁻¹) ^ j) ^ 2 * |(k : ℝ)| ^ (2 * j)) :=
      le_mul_of_one_le_right (by positivity) h2
    _ = _ := by rw [Nat.add_sub_cancel_left, mul_add, pow_add]; ring

/-- On the band, `1 + |k|^{2l} ≤ 2 N^{2l}`. -/
private theorem one_add_abs_pow_le_of_abs_le {l N : ℕ} (hN : 0 < N) {k : ℤ} (hk : |k| ≤ N) :
    1 + |(k : ℝ)| ^ (2 * l) ≤ 2 * (N : ℝ) ^ (2 * l) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hkN : |(k : ℝ)| ≤ N := by rw [← Int.cast_abs]; exact_mod_cast hk
  have h1 := one_le_pow₀ (n := 2 * l) hN1
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hkN (2 * l)
  linarith

/-- Off the band, a term of `‖·‖_l²` is at most `(2 N^{l - m})²` times the term of `|·|_m²`. -/
private theorem ofReal_mul_sq_le_of_notMem_band {l m N : ℕ} (hl : l ≤ m) (hN : 0 < N) {k : ℤ}
    (hk : k ∉ band N) (z : ℂ) :
    ENNReal.ofReal ((1 + |(k : ℝ)| ^ (2 * l)) * ‖z‖ ^ 2) ≤
      ENNReal.ofReal (2 * ((N : ℝ)⁻¹) ^ (m - l)) ^ 2 *
        ENNReal.ofReal (|(k : ℝ)| ^ (2 * m) * ‖z‖ ^ 2) := by
  set q : ℝ := ((N : ℝ)⁻¹) ^ (m - l)
  have hw := one_add_abs_pow_le_of_le_abs hl hN (le_abs_of_notMem_band hk)
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1 + |(k : ℝ)| ^ (2 * l)) * ‖z‖ ^ 2
      ≤ 2 * q ^ 2 * |(k : ℝ)| ^ (2 * m) * ‖z‖ ^ 2 := by gcongr
    _ ≤ (2 * q) ^ 2 * (|(k : ℝ)| ^ (2 * m) * ‖z‖ ^ 2) := by
      have : 0 ≤ q ^ 2 * |(k : ℝ)| ^ (2 * m) * ‖z‖ ^ 2 := by positivity
      nlinarith

/-- `N^{2l} N^{-2m} = (N^{l - m})²` for `l ≤ m` and `N ≠ 0`. -/
private theorem natCast_pow_mul_rpow_neg {l m N : ℕ} (hl : l ≤ m) (hN : 0 < N) :
    (N : ℝ) ^ (2 * l) * (N : ℝ) ^ (-(2 * (m : ℝ))) = (((N : ℝ)⁻¹) ^ (m - l)) ^ 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hl
  have : (N : ℝ) ≠ 0 := by positivity
  rw [Real.rpow_neg (Nat.cast_nonneg _),
    show 2 * ((l + j : ℕ) : ℝ) = ((2 * (l + j) : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
    Nat.add_sub_cancel_left, inv_pow, inv_pow]
  field_simp
  ring

/-! ### The truncation error -/

private theorem fourierCoeffOn_sub_fourierTrunc (N : ℕ) (u : ℝ → ℂ) (k : ℤ) :
    AddCircle.fourierCoeffOn two_pi_pos (u - fourierTrunc N u) k =
      if k ∈ band N then 0 else AddCircle.fourierCoeffOn two_pi_pos u k := by
  have hP := (continuous_fourierTrunc N u).intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * π)
  by_cases hu : IntervalIntegrable u MeasureTheory.volume 0 (2 * π)
  · rw [Pi.sub_def, fourierCoeffOn_sub two_pi_pos hu hP, fourierCoeffOn_fourierTrunc]
    split_ifs <;> simp
  -- Without integrability both sides vanish.
  have huP : ¬IntervalIntegrable (u - fourierTrunc N u) MeasureTheory.volume 0 (2 * π) :=
    fun h ↦ hu (by simpa using h.add hP)
  simp [fourierCoeffOn_eq_zero_of_not_intervalIntegrable two_pi_pos hu,
    fourierCoeffOn_eq_zero_of_not_intervalIntegrable two_pi_pos huP]

/-- **Truncation error.** For `l ≤ m` and `N ≥ 1`, the truncated Fourier series `P_N u` on the
band `-N ≤ k < N` satisfies `‖u - P_N u‖_l ≤ 2 N^{l - m} |u|_m`. -/
theorem fourierSobolevNorm_sub_fourierTrunc_le {l m : ℕ} (hl : l ≤ m) {N : ℕ} (hN : 0 < N)
    (u : ℝ → ℂ) :
    fourierSobolevNorm l (u - fourierTrunc N u) ≤
      2 * ((N : ℝ≥0∞)⁻¹) ^ (m - l) * fourierSobolevSeminorm m u := by
  rw [← ofReal_inv_natCast_pow hN, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
  refine fourierSobolevNorm_le_of_tsum_le ?_
  rw [mul_pow, fourierSobolevSeminorm_sq_eq_tsum_ofReal, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k ↦ ?_
  rw [fourierCoeffOn_sub_fourierTrunc]
  split_ifs with hk
  · simp
  -- Off the band the error is the coefficient itself, at a frequency of modulus at least `N`.
  exact ofReal_mul_sq_le_of_notMem_band hl hN hk _

/-! ### The interpolation error -/

private theorem fourierCoeffOn_sub_trigInterp (N : ℕ) {u : ℝ → ℂ}
    (hu : IntervalIntegrable u MeasureTheory.volume 0 (2 * π)) (k : ℤ) :
    AddCircle.fourierCoeffOn two_pi_pos (u - trigInterp N u) k =
      AddCircle.fourierCoeffOn two_pi_pos u k -
        if k ∈ band N then trigInterpCoeff N u k else 0 := by
  rw [trigInterp_def, Pi.sub_def, fourierCoeffOn_sub two_pi_pos hu
    ((continuous_bandTrigPoly N _).intervalIntegrable _ _), fourierCoeffOn_bandTrigPoly]

/-- On the band, the coefficient error of the interpolant is bounded by the aliases
`k + 2Nr`, all of modulus at least `N`. -/
private theorem eNorm_fourierCoeffOn_sub_trigInterpCoeff_le {N : ℕ} [NeZero N] {u : ℝ → ℂ}
    (hu : ContinuousOn u (Set.Icc 0 (2 * π)))
    (hs : Summable fun n ↦ ‖AddCircle.fourierCoeffOn two_pi_pos u n‖) {k : ℤ}
    (hk : k ∈ band N) :
    ‖AddCircle.fourierCoeffOn two_pi_pos u k - trigInterpCoeff N u k‖ₑ ≤
      ∑' r : ℤ, if (N : ℤ) ≤ |k + r * (2 * N)| then
        ‖AddCircle.fourierCoeffOn two_pi_pos u (k + r * (2 * N))‖ₑ else 0 := by
  set c := AddCircle.fourierCoeffOn two_pi_pos u
  have hsum := (hasSum_trigInterpCoeff (N := N) hu hs k).sub (hasSum_ite_eq (0 : ℤ) (c k))
  push_cast at hsum
  rw [← eNorm_neg, neg_sub, ← hsum.tsum_eq]
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun r ↦ ?_)
  by_cases hr : r = 0
  · simp [hr, c]
  have hrN : (N : ℤ) ≤ |k + r * (2 * N)| := calc
    (N : ℤ) = N * 1 := (mul_one _).symm
    _ ≤ N * |r| := mul_le_mul_of_nonneg_left (Int.one_le_abs hr) (Int.natCast_nonneg N)
    _ ≤ _ := Int.mul_abs_le_abs_add_mul_two_mul (abs_le_of_mem_band hk) r
  simp [hr, hrN, c]

/-- For `m ≥ 1` there is `C` such that, summed over the band, the squared alias sums are at most
`2 C N^{-2m}` times `∑ⱼ |j|^{2m} |cⱼ|²`. -/
private theorem exists_sum_band_sq_tsum_le {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ c : ℤ → ℂ,
      ∑ k ∈ band N, (∑' r : ℤ, if (N : ℤ) ≤ |k + r * (2 * N)| then
          ‖c (k + r * (2 * N))‖ₑ else 0) ^ 2 ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-(2 * (m : ℝ)))) *
          (2 * ∑' j : ℤ, ENNReal.ofReal (|(j : ℝ)| ^ (2 * m) * ‖c j‖ ^ 2)) := by
  have hm' : (1 / 2 : ℝ) < m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  obtain ⟨C, hC, hbound⟩ := exists_sq_tsum_ite_abs_ge_add_mul_le hm'
  refine ⟨C, hC, fun {N} hN c ↦ ?_⟩
  have : NeZero (2 * N) := ⟨by omega⟩
  refine (sum_le_sum fun k _ ↦ hbound (fun j ↦ ‖c j‖ₑ) hN k).trans ?_
  rw [← mul_sum]
  gcongr
  -- Every integer lies in at most two of the residue classes of `[-N, N]` modulo `2N`.
  have hcount := sum_Icc_tsum_add_mul_le
    (fun j ↦ ENNReal.ofReal (|(j : ℝ)| ^ (2 * (m : ℝ))) * ‖c j‖ₑ ^ 2) (-(N : ℤ)) (2 * N)
  have hsub : band N ⊆ Icc (-(N : ℤ)) (-(N : ℤ) + ((2 * N : ℕ) : ℤ)) := fun k hk ↦ by
    rw [mem_band] at hk
    rw [mem_Icc]
    push_cast
    omega
  simp only [ofReal_abs_rpow_mul_eNorm_sq] at hcount ⊢
  push_cast at hcount hsub ⊢
  exact (sum_le_sum_of_subset hsub).trans hcount

/-- A term of `‖u - I_N u‖_l²`: off the band it is bounded like a truncation term; on the band
by `2 N^{2l}` times the squared alias sum. -/
private theorem ofReal_mul_sq_fourierCoeffOn_sub_trigInterp_le {l m N : ℕ} (hl : l ≤ m)
    (hN : 0 < N) {u : ℝ → ℂ} (hu : ContinuousOn u (Set.Icc 0 (2 * π)))
    (hs : Summable fun n ↦ ‖AddCircle.fourierCoeffOn two_pi_pos u n‖) (k : ℤ) :
    ENNReal.ofReal ((1 + |(k : ℝ)| ^ (2 * l)) *
        ‖AddCircle.fourierCoeffOn two_pi_pos (u - trigInterp N u) k‖ ^ 2) ≤
      ENNReal.ofReal (2 * ((N : ℝ)⁻¹) ^ (m - l)) ^ 2 *
          ENNReal.ofReal (|(k : ℝ)| ^ (2 * m) * ‖AddCircle.fourierCoeffOn two_pi_pos u k‖ ^ 2) +
        if k ∈ band N then ENNReal.ofReal (2 * (N : ℝ) ^ (2 * l)) *
          (∑' r : ℤ, if (N : ℤ) ≤ |k + r * (2 * N)| then
            ‖AddCircle.fourierCoeffOn two_pi_pos u (k + r * (2 * N))‖ₑ else 0) ^ 2
        else 0 := by
  have : NeZero N := ⟨hN.ne'⟩
  rw [fourierCoeffOn_sub_trigInterp N (hu.intervalIntegrable_of_Icc two_pi_pos.le)]
  split_ifs with hk
  -- On the band the error is a sum of aliases.
  · refine le_add_left ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    gcongr
    · exact one_add_abs_pow_le_of_abs_le hN (abs_le_of_mem_band hk)
    · exact eNorm_fourierCoeffOn_sub_trigInterpCoeff_le hu hs hk
  -- Off the band the error is a coefficient of `u`.
  · rw [sub_zero]
    exact le_add_right (ofReal_mul_sq_le_of_notMem_band hl hN hk _)

/-- For `m ≥ 1` there is `C` such that the squared interpolation error is at most
`4 (1 + C) (N^{l - m})² |u|_m²` when the coefficients of `u` are absolutely summable. -/
private theorem exists_tsum_ofReal_fourierCoeffOn_sub_trigInterp_le {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l ≤ m, ∀ N : ℕ, 0 < N → ∀ u : ℝ → ℂ,
      ContinuousOn u (Set.Icc 0 (2 * π)) →
      Summable (fun n ↦ ‖AddCircle.fourierCoeffOn two_pi_pos u n‖) →
      ∑' k : ℤ, ENNReal.ofReal ((1 + |(k : ℝ)| ^ (2 * l)) *
          ‖AddCircle.fourierCoeffOn two_pi_pos (u - trigInterp N u) k‖ ^ 2) ≤
        ENNReal.ofReal (4 * (1 + C) * (((N : ℝ)⁻¹) ^ (m - l)) ^ 2) *
          ∑' k : ℤ, ENNReal.ofReal (|(k : ℝ)| ^ (2 * m) *
            ‖AddCircle.fourierCoeffOn two_pi_pos u k‖ ^ 2) := by
  obtain ⟨C, hC, hband⟩ := exists_sum_band_sq_tsum_le hm
  refine ⟨C, hC, fun l hl N hN u hu hs ↦ ?_⟩
  set c := AddCircle.fourierCoeffOn two_pi_pos u
  set q : ℝ := ((N : ℝ)⁻¹) ^ (m - l)
  set S := ∑' k : ℤ, ENNReal.ofReal (|(k : ℝ)| ^ (2 * m) * ‖c k‖ ^ 2)
  set A := ENNReal.ofReal (2 * (N : ℝ) ^ (2 * l))
  set D := ENNReal.ofReal (C * (N : ℝ) ^ (-(2 * (m : ℝ))))
  set R : ℤ → ℝ≥0∞ := fun k ↦ ∑' r : ℤ, if (N : ℤ) ≤ |k + r * (2 * N)| then
    ‖c (k + r * (2 * N))‖ₑ else 0
  have hsplit : ∑' k : ℤ, (if k ∈ band N then A * R k ^ 2 else 0) =
      ∑ k ∈ band N, A * R k ^ 2 := by
    rw [tsum_eq_sum fun k hk ↦ ite_eq_right hk]
    exact sum_congr rfl fun k hk ↦ ite_eq_left hk
  have hAD : A * (D * (2 * S)) =
      ENNReal.ofReal (2 * (N : ℝ) ^ (2 * l) * (C * (N : ℝ) ^ (-(2 * (m : ℝ)))) * 2) * S := by
    rw [ENNReal.ofReal_mul (p := 2 * (N : ℝ) ^ (2 * l) * (C * (N : ℝ) ^ (-(2 * (m : ℝ)))))
      (by positivity), ENNReal.ofReal_mul (p := 2 * (N : ℝ) ^ (2 * l)) (by positivity),
      ENNReal.ofReal_ofNat]
    ring
  calc _ ≤ _ := tsum_le_tsum (ofReal_mul_sq_fourierCoeffOn_sub_trigInterp_le hl hN hu hs)
    _ = ENNReal.ofReal (2 * q) ^ 2 * S + A * ∑ k ∈ band N, R k ^ 2 := by
      rw [tsum_add, ENNReal.tsum_mul_left, hsplit, mul_sum]
    _ ≤ ENNReal.ofReal (2 * q) ^ 2 * S + A * (D * (2 * S)) := by
      gcongr
      exact hband hN c
    _ = _ := by
      rw [hAD, ← ENNReal.ofReal_pow (by positivity), ← add_mul,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      -- `N^{2l} N^{-2m} = q²`.
      congr 2
      rw [mul_comm C, ← mul_assoc, mul_assoc 2, natCast_pow_mul_rpow_neg hl hN]
      ring

/-- **Interpolation error.** For `m ≥ 1` there is a constant `C`, depending only on `m`, such that
for `l ≤ m`, `N ≥ 1` and `u` continuous on `[0, 2π]`, the trigonometric interpolant `I_N u` at
the `2N` nodes `πj/N` satisfies `‖u - I_N u‖_l ≤ C N^{l - m} |u|_m`. -/
theorem exists_fourierSobolevNorm_sub_trigInterp_le {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : ℝ≥0, ∀ l ≤ m, ∀ N : ℕ, 0 < N → ∀ u : ℝ → ℂ, ContinuousOn u (Set.Icc 0 (2 * π)) →
      fourierSobolevNorm l (u - trigInterp N u) ≤
        C * ((N : ℝ≥0∞)⁻¹) ^ (m - l) * fourierSobolevSeminorm m u := by
  have hm' : (1 / 2 : ℝ) < m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  obtain ⟨C, hC, hbound⟩ := exists_tsum_ofReal_fourierCoeffOn_sub_trigInterp_le hm
  refine ⟨(2 * (1 + C)).toNNReal, fun l hl N hN u hu ↦ ?_⟩
  set c := AddCircle.fourierCoeffOn two_pi_pos u
  set q : ℝ := ((N : ℝ)⁻¹) ^ (m - l)
  rw [ENNReal.ofNNReal_toNNReal, ← ofReal_inv_natCast_pow hN,
    ← ENNReal.ofReal_mul (by positivity)]
  by_cases hS : fourierSobolevSeminorm m u = ∞
  · rw [hS, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  -- A finite seminorm of order `m ≥ 1` makes the coefficients absolutely summable.
  have hs : Summable fun n ↦ ‖c n‖ := by
    refine NNReal.summable_coe.2 (summable_of_tsum_abs_int_rpow_mul_sq_ne_top
      (fun k ↦ ‖c k‖₊) hm' ?_)
    convert ENNReal.pow_ne_top (n := 2) hS using 1
    rw [fourierSobolevSeminorm_sq_eq_tsum_ofReal]
    exact tsum_congr fun k ↦ ofReal_abs_rpow_mul_eNorm_sq m k (c k)
  refine fourierSobolevNorm_le_of_tsum_le ((hbound l hl N hN u hu hs).trans ?_)
  rw [mul_pow, fourierSobolevSeminorm_sq_eq_tsum_ofReal, ← ENNReal.ofReal_pow (by positivity)]
  gcongr
  have : 0 ≤ C * q ^ 2 := by positivity
  nlinarith [sq_nonneg q]

/-- **Truncation and interpolation error.** For `1 ≤ m` and `l ≤ m` there is a constant `C` such
that, for every `N ≥ 1` and every `u` continuous on `[0, 2π]`, the truncated Fourier series
`P_N u` and the trigonometric interpolant `I_N u` on the band `-N ≤ k < N` satisfy
`‖u - P_N u‖_l + ‖u - I_N u‖_l ≤ C N^{l - m} |u|_m`. -/
theorem fourierSobolevNorm_trunc_add_interp_le (m l : ℕ) (hm : 1 ≤ m) (hl : l ≤ m) :
    ∃ C : ℝ≥0, ∀ N : ℕ, 0 < N → ∀ u : ℝ → ℂ, ContinuousOn u (Set.Icc 0 (2 * π)) →
      fourierSobolevNorm l (u - fourierTrunc N u) + fourierSobolevNorm l (u - trigInterp N u) ≤
        C * ((N : ℝ≥0∞)⁻¹) ^ (m - l) * fourierSobolevSeminorm m u := by
  obtain ⟨C, hC⟩ := exists_fourierSobolevNorm_sub_trigInterp_le hm
  refine ⟨2 + C, fun N hN u hu ↦ ?_⟩
  rw [ENNReal.coe_add, ENNReal.coe_ofNat, add_mul, add_mul]
  exact add_le_add
    (fourierSobolevNorm_sub_fourierTrunc_le hl hN u)
    (hC l hl N hN u hu)

end TauCeti
