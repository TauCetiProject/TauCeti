/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Monomial
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.AddCircle.Convolution
import TauCeti.Analysis.Normed.Group.AddCircle
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Trigonometric.SineRatio
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# The normalized Fejér kernel on the circle

The Fejér kernel of order `N` on `AddCircle T` is the squared norm of the sum of the first
`N` Fourier monomials, divided by `N`. It is nonnegative and has integral one for normalized
Haar measure when `N > 0`. Its Fourier coefficients are the triangular weights
`(N - |k|) / N`, truncated to zero outside `|k| < N`.

For finite samples, `half_natCast_le_fejerKernel_of_mul_norm_le` bounds the kernel below near
zero using a minimal representative and `Real.sqrt_two_div_two_mul_abs_mul_abs_sin_le`.
The lemma `Finset.sum_fejerKernel_le_card_add` bounds its sum by the zero mode and the norms
of the positive modes of Mathlib's Fourier monomials.
Together these estimates give `Finset.card_filter_norm_lt_le_sum_norm_fourier`, which bounds
the number of sample points near zero on the unit circle.

The normalization uses `AddCircle.haarAddCircle`, of total mass one, and the Fourier
monomials of Mathlib. This is the positive kernel underlying Cesàro means of Fourier sums.

## Fejér means

The Fejér mean `fejerMean N f` of a function `f` with values in a real normed space is its
convolution with the Fejér kernel of order `N`. Since the kernel is a nonnegative trigonometric
polynomial, Fejér means are continuous for integrable `f` (`continuous_fejerMean`) and
nonnegative for almost everywhere nonnegative real `f` (`fejerMean_nonneg`). For complex Banach
space valued `f`, `fourierCoeff_fejerMean` multiplies the Fourier coefficients by those of the
kernel, which lie in `[0, 1]`, vanish for `|n| ≥ N` and tend to one. Consequently Fejér means
do not increase any nonnegatively weighted quadratic Fourier energy
(`tsum_mul_norm_fourierCoeff_fejerMean_sq_le`), their energies converge to that of `f`
(`tendsto_tsum_mul_norm_fourierCoeff_fejerMean_sq`), and by Parseval's identity they converge
to `f` in `L²` (`MeasureTheory.MemLp.tendsto_eLpNorm_fejerMean_sub`, and
`MeasureTheory.MemLp.tendsto_eLpNorm_fejerMean_sub_real` for real functions). Together these
approximate a nonnegative square integrable function in `L²` by continuous nonnegative functions
with finitely many nonzero Fourier coefficients and controlled energy, as in Weissler's proof of
the logarithmic Sobolev inequality on the circle.

The development is motivated by the real periodic Fejér kernel and convergence formalization
in the [PrimeNumberTheoremAnd formalization][PNTFejer], by Aristotle (Harmonic) and
Dr. Gotthelf. That source uses half the usual real kernel with weight
`1 / π`;
here the kernel is normalized against probability Haar measure for every positive period.

[PNTFejer]:
https://github.com/TauCetiProject/PrimeNumberTheoremAnd/blob/dc6e36e/PrimeNumberTheoremAnd/Unused/Fejer_I_know_this_is_dirty_but_it_typechecks.lean

## References

* F. B. Weissler, *Logarithmic Sobolev inequalities and hypercontractive estimates on the
  circle*, J. Funct. Anal. 37 (1980), 218–234.
* Y. Katznelson, *An Introduction to Harmonic Analysis*, third edition, Cambridge University
  Press (2004), Chapter I, §2.
-/

public section

open MeasureTheory AddCircle Filter
open scoped BigOperators ComplexConjugate Topology Convolution

namespace TauCeti

variable {T : ℝ}

/-- The Fejér kernel of order `N` on the circle. Order zero is the zero kernel. -/
noncomputable def fejerKernel (N : ℕ) (x : AddCircle T) : ℝ :=
  (N : ℝ)⁻¹ * ‖∑ j ∈ Finset.range N, AddCircle.fourier (j : ℤ) x‖ ^ 2

/-- The Fejér kernel is the normalized squared norm of the first `N` Fourier monomials. -/
theorem fejerKernel_def (N : ℕ) (x : AddCircle T) :
    fejerKernel N x = (N : ℝ)⁻¹ * ‖∑ j ∈ Finset.range N, AddCircle.fourier (j : ℤ) x‖ ^ 2 := by
  rfl

/-- The Fejér kernel is nonnegative. -/
theorem fejerKernel_nonneg (N : ℕ) (x : AddCircle T) : 0 ≤ fejerKernel N x := by
  unfold fejerKernel
  positivity

/-- Each Fejér kernel is continuous on the circle. -/
theorem continuous_fejerKernel (N : ℕ) : Continuous (fejerKernel (T := T) N) := by
  unfold fejerKernel
  fun_prop

/-- Order zero is the zero kernel. -/
@[simp]
theorem fejerKernel_zero : fejerKernel (T := T) 0 = 0 := by
  ext x
  simp [fejerKernel]

/-- Order one is the constant kernel one. -/
@[simp]
theorem fejerKernel_one : fejerKernel (T := T) 1 = 1 := by
  ext x
  simp [fejerKernel]

/-- At the identity of the circle the Fejér kernel has value `N`. -/
@[simp]
theorem fejerKernel_apply_zero (N : ℕ) : fejerKernel N (0 : AddCircle T) = N := by
  by_cases hN : N = 0
  · simp [hN]
  · simp [fejerKernel, pow_two, hN]

/-- Multiplying the Fejér kernel by `‖fourier 1 x - 1‖²` gives
`N⁻¹ * ‖fourier N x - 1‖²`, by the geometric-sum identity. -/
theorem fejerKernel_mul_norm_sq (N : ℕ) (x : AddCircle T) :
    fejerKernel N x * ‖AddCircle.fourier 1 x - 1‖ ^ 2 =
      (N : ℝ)⁻¹ * ‖AddCircle.fourier (N : ℤ) x - 1‖ ^ 2 := by
  have hg := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (geom_sum_mul (AddCircle.fourier 1 x) N)
  simp only [norm_mul, mul_pow] at hg
  simp only [fejerKernel_def, ← fourier_one_pow_apply]
  rw [mul_assoc, hg]

/-- Away from zeros of `sin (π * t / T)`, `(M : ℝ) * fejerKernel M (t : AddCircle T)` equals
`(sin (π * M * t / T) / sin (π * t / T)) ^ 2`. -/
theorem natCast_mul_fejerKernel_coe (M : ℕ) {t : ℝ} (ht : Real.sin (Real.pi * t / T) ≠ 0) :
    (M : ℝ) * fejerKernel M (t : AddCircle T) =
      (Real.sin (Real.pi * (M : ℝ) * t / T) / Real.sin (Real.pi * t / T)) ^ 2 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have hnorm (m : ℤ) :
      ‖AddCircle.fourier (T := T) m (t : AddCircle T) - 1‖ =
        2 * |Real.sin (Real.pi * (m : ℝ) * t / T)| := by
    have hexp : AddCircle.fourier (T := T) m (t : AddCircle T) =
        Complex.exp (Complex.I * ((2 * (Real.pi * (m : ℝ) * t / T) : ℝ) : ℂ)) := by
      rw [AddCircle.fourier_coe_apply]
      congr 1; push_cast; ring
    rw [hexp, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
      mul_div_cancel_left₀ _ two_ne_zero, abs_mul, abs_two]
  have hmul := fejerKernel_mul_norm_sq (T := T) M (t : AddCircle T)
  have h1 := hnorm 1
  have hMnorm := hnorm M
  simp only [Int.cast_one, mul_one, Int.cast_natCast] at h1 hMnorm
  rw [h1, hMnorm, mul_pow, mul_pow, sq_abs, sq_abs] at hmul
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hmul' : (M : ℝ) * fejerKernel M (t : AddCircle T) * (4 * Real.sin (Real.pi * t / T) ^ 2) =
      4 * Real.sin (Real.pi * (M : ℝ) * t / T) ^ 2 := by
    calc
      (M : ℝ) * fejerKernel M (t : AddCircle T) * (4 * Real.sin (Real.pi * t / T) ^ 2)
          = (M : ℝ) *
              (fejerKernel M (t : AddCircle T) * (2 ^ 2 * Real.sin (Real.pi * t / T) ^ 2)) := by
            ring
      _ = (M : ℝ) * ((M : ℝ)⁻¹ * (2 ^ 2 * Real.sin (Real.pi * (M : ℝ) * t / T) ^ 2)) := by
            rw [hmul]
      _ = 4 * Real.sin (Real.pi * (M : ℝ) * t / T) ^ 2 := by
            rw [← mul_assoc, mul_inv_cancel₀ hMne]; ring
  rw [div_pow, eq_div_iff (sq_pos_of_ne_zero ht).ne']
  linarith

/-- Away from the identity, the Fejér kernels satisfy a bound of order `1 / N`. -/
theorem fejerKernel_le (N : ℕ) (x : AddCircle T) (hx : AddCircle.fourier 1 x ≠ 1) :
    fejerKernel N x ≤ (4 / N : ℝ) / ‖AddCircle.fourier 1 x - 1‖ ^ 2 := by
  have hd : 0 < ‖AddCircle.fourier 1 x - 1‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr hx))
  have hb : ‖AddCircle.fourier (N : ℤ) x - 1‖ ≤ 2 := by
    simpa only [norm_fourier_apply, norm_one, one_add_one_eq_two] using
      norm_sub_le (AddCircle.fourier (N : ℤ) x) (1 : ℂ)
  rw [le_div_iff₀ hd, fejerKernel_mul_norm_sq]
  have hsq : ‖AddCircle.fourier (N : ℤ) x - 1‖ ^ 2 ≤ 4 := by
    nlinarith [norm_nonneg (AddCircle.fourier (N : ℤ) x - 1)]
  calc
    _ ≤ (N : ℝ)⁻¹ * 4 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by ring

/-- Expanding the square gives a finite Fourier polynomial for the Fejér kernel. -/
theorem ofReal_fejerKernel (N : ℕ) (x : AddCircle T) :
    (fejerKernel N x : ℂ) =
      (N : ℂ)⁻¹ * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        AddCircle.fourier ((i : ℤ) - j) x := by
  simp only [fejerKernel, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_pow]
  rw [← Complex.mul_conj']
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum, ← AddCircle.fourier_neg, sub_eq_add_neg,
    ← AddCircle.fourier_add]
  rw [Finset.sum_comm]

/-- For `M ≤ K`, the triangular Fourier polynomial over `[-K, K]` equals `M` times the
Fejér kernel `fejerKernel M x`. -/
theorem sum_Icc_max_sub_abs_mul_fourier {M K : ℕ} (hMK : M ≤ K) (x : AddCircle T) :
    ∑ n ∈ Finset.Icc (-(K : ℤ)) K,
        ((max (0 : ℝ) ((M : ℝ) - |(n : ℝ)|) : ℝ) : ℂ) * AddCircle.fourier n x =
      (M : ℂ) * (fejerKernel M x : ℂ) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [fejerKernel_zero]
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hexp :
      (M : ℂ) * (fejerKernel M x : ℂ) =
        ∑ p ∈ Finset.range M ×ˢ Finset.range M, AddCircle.fourier ((p.1 : ℤ) - p.2) x := by
    rw [ofReal_fejerKernel, ← mul_assoc, mul_inv_cancel₀ hMne, one_mul, Finset.sum_product]
  have hmem : ∀ p ∈ Finset.range M ×ˢ Finset.range M,
      ((p.1 : ℤ) - p.2) ∈ Finset.Icc (-(K : ℤ)) K := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hi, hj⟩
    rw [Finset.mem_range] at hi hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [hexp, ← sum_card_filter_nsmul_eq_sum_comp (t := Finset.Icc (-(K : ℤ)) K) hmem
      (fun n ↦ AddCircle.fourier n x)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hcount :
      ((Finset.range M ×ˢ Finset.range M).filter fun p ↦ (p.1 : ℤ) - p.2 = n).card =
        M - n.natAbs := by
    rw [Finset.card_filter, Finset.sum_product, Finset.sum_range_sum_range_ite_int_sub_eq_nsmul,
      smul_eq_mul, mul_one]
  rw [hcount, nsmul_eq_mul]
  congr 1
  have habs : (n.natAbs : ℝ) = |(n : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hcast : ((M - n.natAbs : ℕ) : ℝ) = max (0 : ℝ) ((M : ℝ) - |(n : ℝ)|) := by
    rw [← habs]
    by_cases hn : n.natAbs ≤ M
    · rw [Nat.cast_sub hn, max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr hn))]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hn), Nat.cast_zero,
        max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge hn)))]
  exact_mod_cast hcast.symm

/-- For positive order `N`, the Fejér kernel is at least half its peak within distance
`|T| / (4 * N)` of zero on `AddCircle T`. At order zero both sides vanish. -/
theorem half_natCast_le_fejerKernel_of_mul_norm_le {N : ℕ} {x : AddCircle T}
    (hx : (N : ℝ) * ‖x‖ ≤ |T| / 4) : (N : ℝ) / 2 ≤ fejerKernel N x := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN' : 0 < (N : ℝ) := Nat.cast_pos'.mpr hN
  obtain ⟨t, ht, hnorm⟩ := x.exists_coe_eq_and_abs_eq_norm
  by_cases ht0 : t = 0
  · rw [← ht, ht0, AddCircle.coe_zero, fejerKernel_apply_zero]
    linarith
  have hsmall : (N : ℝ) * |t| ≤ |T| / 4 := by simpa only [hnorm] using hx
  have hT : 0 < |T| := by
    have hpos := mul_pos hN' (abs_pos.mpr ht0)
    linarith
  let u := Real.pi * t / T
  have hangle : (N : ℝ) * |u| ≤ Real.pi / 4 := by
    -- Clear the period denominator to use the radius bound on the real representative.
    dsimp only [u]
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, ← mul_div_assoc, div_le_iff₀ hT, mul_left_comm]
    linarith [mul_le_mul_of_nonneg_left hsmall Real.pi_pos.le]
  have hu : |u| ≤ Real.pi / 4 :=
    (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hN : (1 : ℝ) ≤ N)).trans hangle
  have hsin : 0 < |Real.sin u| := by
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_pos])]
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact abs_pos.mpr (div_ne_zero (mul_ne_zero Real.pi_pos.ne' ht0) (abs_pos.mp hT))
    · linarith [Real.pi_pos]
  have hratio : Real.sqrt 2 / 2 * (N : ℝ) ≤ |Real.sin ((N : ℝ) * u) / Real.sin u| := by
    rw [abs_div, le_div_iff₀ hsin]
    have h : |(N : ℝ) * u| ≤ Real.pi / 4 := by rwa [abs_mul, Nat.abs_cast]
    simpa only [Nat.abs_cast] using Real.sqrt_two_div_two_mul_abs_mul_abs_sin_le h
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt 2 / 2 * (N : ℝ)) hratio 2
  rw [mul_pow, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2), sq_abs] at hsq
  have hnum : Real.pi * (N : ℝ) * t / T = (N : ℝ) * u := by
    dsimp only [u]
    ring
  rw [← ht, ← mul_le_mul_iff_of_pos_left hN',
    natCast_mul_fejerKernel_coe N (abs_pos.mp hsin), hnum]
  linarith

/-- The sum of the Fejér kernel over a finite sample is bounded by its zero-frequency mass
plus twice the sum of the norms of its positive-frequency exponential sums. -/
theorem _root_.Finset.sum_fejerKernel_le_card_add {ι : Type*} (s : Finset ι)
    (x : ι → AddCircle T) (N : ℕ) :
    ∑ i ∈ s, fejerKernel N (x i) ≤
      (s.card : ℝ) + 2 * ∑ k ∈ Finset.Icc (1 : ℤ) N, ‖∑ i ∈ s, AddCircle.fourier k (x i)‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  let F : ℤ → ℂ := fun k ↦ ∑ i ∈ s, AddCircle.fourier k (x i)
  let w : ℤ → ℝ := fun k ↦ max 0 ((N : ℝ) - |(k : ℝ)|)
  let J := Finset.Icc (-(N : ℤ)) N
  have hN' : 0 < (N : ℝ) := Nat.cast_pos'.mpr hN
  have hexp : (∑ k ∈ J, (w k : ℂ) * F k) = ((N : ℝ) * ∑ i ∈ s, fejerKernel N (x i) : ℝ) := by
    push_cast
    simp only [F, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ sum_Icc_max_sub_abs_mul_fourier le_rfl (x i)
  have htriangle : (N : ℝ) * ∑ i ∈ s, fejerKernel N (x i) ≤ (N : ℝ) * ∑ k ∈ J, ‖F k‖ := by
    calc
      _ = ‖∑ k ∈ J, (w k : ℂ) * F k‖ := by
        rw [hexp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
        exact mul_nonneg hN'.le (Finset.sum_nonneg fun i _ ↦ fejerKernel_nonneg N (x i))
      _ ≤ _ := by
        rw [Finset.mul_sum]
        refine norm_sum_le_of_le J fun k _ ↦ ?_
        have hw0 : 0 ≤ w k := le_max_left _ _
        have hwN : w k ≤ N := max_le hN'.le (sub_le_self _ (abs_nonneg _))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0]
        gcongr
  have heven : Function.Even (fun k ↦ ‖F k‖) := by
    intro k
    simp only [F, AddCircle.fourier_neg, ← map_sum, Complex.norm_conj]
  have hzero : ‖F 0‖ = (s.card : ℝ) := by
    simp only [F, AddCircle.fourier_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
        Complex.norm_natCast]
  have hsplit : ∑ k ∈ J, ‖F k‖ = (s.card : ℝ) + 2 * ∑ k ∈ Finset.Icc (1 : ℤ) N, ‖F k‖ := by
    have hpos : ∑ k ∈ Finset.Icc (1 : ℤ) N, ‖F k‖ =
        ∑ k ∈ Finset.range N, ‖F (1 + (k : ℤ))‖ := by
      rw [← Finset.Ico_add_one_right_eq_Icc, add_comm (N : ℤ),
        Finset.sum_Ico_int_add_eq_sum_range]
    rw [hpos, Finset.sum_Icc_of_even_eq_range heven, Finset.sum_range_succ', two_nsmul]
    simp only [Nat.cast_zero, Nat.cast_succ, add_comm (1 : ℤ), hzero]
    ring
  rw [← hsplit]
  exact (mul_le_mul_iff_of_pos_left hN').mp htriangle

/-- For a finite sample on the unit circle, the number of points at distance less than `δ`
from zero is bounded by `2 / H` times the sample size plus `4 / H` times the sum of the
norms of the Fourier modes from `1` to `H`, provided `H > 0` and `(H - 1) * δ ≤ 1 / 8`. -/
theorem _root_.Finset.card_filter_norm_lt_le_sum_norm_fourier {ι : Type*} (s : Finset ι)
    (x : ι → UnitAddCircle) (δ : ℝ) {H : ℕ} (hH : 0 < H)
    (hδ : ((H : ℝ) - 1) * δ ≤ 1 / 8) :
    ((s.filter fun i ↦ ‖x i‖ < δ).card : ℝ) ≤
      2 / (H : ℝ) * s.card + 4 / (H : ℝ) *
        ∑ k ∈ Finset.Icc (1 : ℤ) H, ‖∑ i ∈ s, AddCircle.fourier k (x i)‖ := by
  have hH' : 0 < (H : ℝ) := Nat.cast_pos'.mpr hH
  have hkernel (i : ι) (hi : ‖x i‖ < δ) : (H : ℝ) / 2 ≤ fejerKernel H (x i) := by
    by_cases hOne : H = 1
    · subst H
      norm_num only [Nat.cast_one, fejerKernel_one, Pi.one_apply, one_div,
        inv_le_one₀, one_le_two]
    have hTwo : (2 : ℝ) ≤ H := by
      norm_cast
      omega
    apply half_natCast_le_fejerKernel_of_mul_norm_le
    have hδ₀ : 0 ≤ δ := (norm_nonneg _).trans hi.le
    rw [abs_one]
    calc
      _ ≤ (H : ℝ) * δ := by gcongr
      _ ≤ (2 * ((H : ℝ) - 1)) * δ :=
        mul_le_mul_of_nonneg_right (by linarith) hδ₀
      _ ≤ _ := by linarith
  have hcount : ((s.filter fun i ↦ ‖x i‖ < δ).card : ℝ) * ((H : ℝ) / 2) ≤
      ∑ i ∈ s, fejerKernel H (x i) := by
    rw [← nsmul_eq_mul]
    exact (Finset.card_nsmul_le_sum _ _ _ fun i hi ↦ hkernel i (Finset.mem_filter.mp hi).2).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦
        fejerKernel_nonneg H (x i))
  have hbound := hcount.trans (s.sum_fejerKernel_le_card_add x H)
  apply (mul_le_mul_iff_of_pos_right hH').mp
  field_simp
  linarith

variable [Fact (0 < T)]

/-- The Fourier coefficients of the Fejér kernel are the triangular weights. Natural
subtraction makes the coefficient zero when the frequency has magnitude at least `N`. -/
theorem fourierCoeff_fejerKernel (N : ℕ) (k : ℤ) :
    AddCircle.fourierCoeff (fun x : AddCircle T ↦ (fejerKernel N x : ℂ)) k =
      ((N - k.natAbs : ℕ) : ℂ) / N := by
  have hpoly : (fun x : AddCircle T ↦ (fejerKernel N x : ℂ)) = fun x ↦
      (N : ℂ)⁻¹ * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        AddCircle.fourier ((i : ℤ) - j) x := funext (ofReal_fejerKernel N)
  rw [hpoly, AddCircle.fourierCoeff_const_mul]
  have hint (m : ℤ) : Integrable (AddCircle.fourier (T := T) m) haarAddCircle :=
    (AddCircle.fourier m).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hcalc : AddCircle.fourierCoeff (fun x : AddCircle T ↦
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, AddCircle.fourier ((i : ℤ) - j) x) k =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        if (i : ℤ) - j = k then (1 : ℂ) else 0 := by
    have hs : (fun x : AddCircle T ↦
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, AddCircle.fourier ((i : ℤ) - j) x) =
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          (AddCircle.fourier ((i : ℤ) - j) : AddCircle T → ℂ) := by
      ext x
      simp only [Finset.sum_apply]
    rw [hs, AddCircle.fourierCoeff_sum _ _ (fun i _ ↦
      integrable_finsetSum' _ (fun j _ ↦ hint _))]
    simp only [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [AddCircle.fourierCoeff_sum _ _ (fun j _ ↦ hint _)]
    simp only [Finset.sum_apply, AddCircle.fourierCoeff_fourier, Pi.single_apply, eq_comm]
  rw [hcalc, Finset.sum_range_sum_range_ite_int_sub_eq_nsmul, nsmul_eq_mul, mul_one]
  ring

/-- A positive-order Fejér kernel has mass one for normalized Haar measure. -/
theorem integral_fejerKernel (N : ℕ) (hN : 0 < N) :
    ∫ x : AddCircle T, fejerKernel N x ∂haarAddCircle = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one, ← integral_complex_ofReal]
  have h := fourierCoeff_fejerKernel (T := T) N 0
  rw [fourierCoeff_zero_eq_integral] at h
  simpa [Nat.ne_of_gt hN] using h

/-- The Fourier coefficients of the Fejér kernel vanish at frequencies of magnitude at least `N`. -/
theorem fourierCoeff_fejerKernel_eq_zero {N : ℕ} {k : ℤ} (hk : N ≤ k.natAbs) :
    AddCircle.fourierCoeff (fun x : AddCircle T ↦ (fejerKernel N x : ℂ)) k = 0 := by
  rw [fourierCoeff_fejerKernel, Nat.sub_eq_zero_of_le hk, Nat.cast_zero, zero_div]

/-- Every Fourier coefficient of the Fejér kernel has norm at most one. -/
theorem norm_fourierCoeff_fejerKernel_le_one (N : ℕ) (k : ℤ) :
    ‖AddCircle.fourierCoeff (fun x : AddCircle T ↦ (fejerKernel N x : ℂ)) k‖ ≤ 1 := by
  rw [fourierCoeff_fejerKernel, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  exact div_le_one_of_le₀ (Nat.cast_le.2 (Nat.sub_le _ _)) (Nat.cast_nonneg _)

/-- Each Fourier coefficient of the Fejér kernel tends to one as the order tends to infinity. -/
theorem tendsto_fourierCoeff_fejerKernel (k : ℤ) :
    Tendsto (fun N ↦ AddCircle.fourierCoeff (fun x : AddCircle T ↦ (fejerKernel N x : ℂ)) k)
      atTop (𝓝 1) := by
  simpa only [fourierCoeff_fejerKernel, Complex.cpow_one] using
    Complex.tendsto_natCast_sub_div_natCast_cpow 1 k.natAbs

section Mean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **Fejér mean** of order `N` of a function `f` on the circle is its convolution
`x ↦ ∫ t, fejerKernel N t • f (x - t)` with the Fejér kernel, for normalized Haar measure.
For an integrable `f` with values in a complex Banach space, its Fourier coefficients are
those of `f` multiplied by the triangular weights `(N - |n|) / N`, truncated to zero
outside `|n| < N` (`fourierCoeff_fejerMean`). Order zero gives the zero function. -/
noncomputable def fejerMean (N : ℕ) (f : AddCircle T → E) : AddCircle T → E :=
  fejerKernel N ⋆[ContinuousLinearMap.lsmul ℝ ℝ, haarAddCircle] f

/-- The Fejér mean as an integral against the Fejér kernel. -/
theorem fejerMean_apply (N : ℕ) (f : AddCircle T → E) (x : AddCircle T) :
    fejerMean N f x = ∫ t, fejerKernel N t • f (x - t) ∂haarAddCircle :=
  convolution_lsmul

/-- The Fejér mean of order zero vanishes. -/
@[simp]
theorem fejerMean_zero (f : AddCircle T → E) : fejerMean 0 f = 0 := by
  ext x
  simp [fejerMean_apply, fejerKernel_zero]

/-- Fejér means only depend on the almost everywhere class of the function. -/
theorem fejerMean_congr_ae (N : ℕ) {f g : AddCircle T → E} (h : f =ᵐ[haarAddCircle] g) :
    fejerMean N f = fejerMean N g :=
  convolution_congr _ (Filter.EventuallyEq.refl _ _) h

/-- The Fejér mean of an integrable function is continuous. -/
theorem continuous_fejerMean (N : ℕ) {f : AddCircle T → E} (hf : Integrable f haarAddCircle) :
    Continuous (fejerMean N f) :=
  (HasCompactSupport.of_compactSpace _).continuous_convolution_left _ (continuous_fejerKernel N)
    hf.locallyIntegrable

/-- **Positivity of Fejér means**: the Fejér mean of an almost everywhere nonnegative real
function is nonnegative at every point. -/
theorem fejerMean_nonneg (N : ℕ) {f : AddCircle T → ℝ} (hf : 0 ≤ᵐ[haarAddCircle] f)
    (x : AddCircle T) : 0 ≤ fejerMean N f x := by
  rw [fejerMean_apply]
  refine integral_nonneg_of_ae ?_
  filter_upwards [(haarAddCircle.measurePreserving_sub_left x).quasiMeasurePreserving.ae hf]
    with t ht
  exact smul_nonneg (fejerKernel_nonneg N t) ht

/-- The Fejér mean of a real function, viewed as a complex function, is the Fejér mean of its
complexification. -/
theorem ofReal_fejerMean (N : ℕ) (f : AddCircle T → ℝ) (x : AddCircle T) :
    ((fejerMean N f x : ℝ) : ℂ) = fejerMean N (fun y ↦ (f y : ℂ)) x := by
  rw [fejerMean_apply, fejerMean_apply, ← integral_complex_ofReal]
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **Fourier coefficients of Fejér means**: for integrable `f`, the `n`-th Fourier coefficient
of `fejerMean N f` is that of `f` multiplied by the `n`-th Fourier coefficient of the Fejér
kernel. -/
theorem fourierCoeff_fejerMean (N : ℕ) {f : AddCircle T → F} (hf : Integrable f haarAddCircle)
    (n : ℤ) :
    AddCircle.fourierCoeff (fejerMean N f) n =
      AddCircle.fourierCoeff (fun x : AddCircle T ↦ (fejerKernel N x : ℂ)) n •
        AddCircle.fourierCoeff f n := by
  have hK : Integrable (fun x : AddCircle T ↦ (fejerKernel N x : ℂ)) haarAddCircle :=
    (Complex.continuous_ofReal.comp (continuous_fejerKernel N)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hconv : fejerMean N f =
      (fun x : AddCircle T ↦ (fejerKernel N x : ℂ)) ⋆[ContinuousLinearMap.lsmul ℂ ℂ,
        haarAddCircle] f := by
    ext x
    simp only [fejerMean_apply, convolution_lsmul, Complex.coe_smul]
  rw [hconv, hK.fourierCoeff_convolution hf, ContinuousLinearMap.lsmul_apply]

/-- The Fourier coefficients of a Fejér mean of an integrable function are bounded in norm by
those of the function. -/
theorem norm_fourierCoeff_fejerMean_le (N : ℕ) {f : AddCircle T → F}
    (hf : Integrable f haarAddCircle) (n : ℤ) :
    ‖AddCircle.fourierCoeff (fejerMean N f) n‖ ≤ ‖AddCircle.fourierCoeff f n‖ := by
  rw [fourierCoeff_fejerMean N hf, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_fourierCoeff_fejerKernel_le_one N n)

/-- Each Fourier coefficient of the Fejér means of an integrable function converges to the
corresponding coefficient of the function. -/
theorem tendsto_fourierCoeff_fejerMean {f : AddCircle T → F} (hf : Integrable f haarAddCircle)
    (n : ℤ) :
    Tendsto (fun N ↦ AddCircle.fourierCoeff (fejerMean N f) n) atTop
      (𝓝 (AddCircle.fourierCoeff f n)) := by
  simpa only [fourierCoeff_fejerMean _ hf, one_smul] using
    (tendsto_fourierCoeff_fejerKernel n).smul_const (AddCircle.fourierCoeff f n)

/-- **Fejér means do not increase weighted Fourier energies**: for integrable `f` and
nonnegative weights `c` with `∑ₙ cₙ ‖f̂ n‖²` summable, the corresponding energy of every Fejér
mean of `f` is at most that of `f`. -/
theorem tsum_mul_norm_fourierCoeff_fejerMean_sq_le (N : ℕ) {f : AddCircle T → F}
    (hf : Integrable f haarAddCircle) {c : ℤ → ℝ} (hc : ∀ n, 0 ≤ c n)
    (hs : Summable fun n ↦ c n * ‖AddCircle.fourierCoeff f n‖ ^ 2) :
    ∑' n, c n * ‖AddCircle.fourierCoeff (fejerMean N f) n‖ ^ 2 ≤
      ∑' n, c n * ‖AddCircle.fourierCoeff f n‖ ^ 2 := by
  have hle (n : ℤ) : c n * ‖AddCircle.fourierCoeff (fejerMean N f) n‖ ^ 2 ≤
      c n * ‖AddCircle.fourierCoeff f n‖ ^ 2 :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_fourierCoeff_fejerMean_le N hf n) 2) (hc n)
  exact (hs.of_nonneg_of_le (fun n ↦ mul_nonneg (hc n) (by positivity)) hle).tsum_le_tsum hle hs

/-- **Convergence of weighted Fourier energies**: for integrable `f` and nonnegative weights `c`
with `∑ₙ cₙ ‖f̂ n‖²` summable, the corresponding energies of the Fejér means `fejerMean N f`
converge to the energy of `f` as `N → ∞`. -/
theorem tendsto_tsum_mul_norm_fourierCoeff_fejerMean_sq {f : AddCircle T → F}
    (hf : Integrable f haarAddCircle) {c : ℤ → ℝ} (hc : ∀ n, 0 ≤ c n)
    (hs : Summable fun n ↦ c n * ‖AddCircle.fourierCoeff f n‖ ^ 2) :
    Tendsto (fun N ↦ ∑' n, c n * ‖AddCircle.fourierCoeff (fejerMean N f) n‖ ^ 2) atTop
      (𝓝 (∑' n, c n * ‖AddCircle.fourierCoeff f n‖ ^ 2)) := by
  refine tendsto_tsum_of_dominated_convergence hs
    (fun n ↦ (((tendsto_fourierCoeff_fejerMean hf n).norm).pow 2).const_mul (c n))
    (Eventually.of_forall fun N n ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hc n) (by positivity))]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_fourierCoeff_fejerMean_le N hf n) 2) (hc n)

/-- **`L²` convergence of Fejér means**: the Fejér means of a square integrable complex
function on the circle converge to it in `L²`. -/
theorem _root_.MeasureTheory.MemLp.tendsto_eLpNorm_fejerMean_sub {f : AddCircle T → ℂ}
    (hf : MemLp f 2 haarAddCircle) :
    Tendsto (fun N ↦ eLpNorm (fejerMean N f - f) 2 haarAddCircle) atTop (𝓝 0) := by
  have hfi : Integrable f haarAddCircle := hf.integrable one_le_two
  have hcoeff : MemLp (AddCircle.fourierCoeff f) 2 Measure.count :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <| by
      rw [hf.eLpNorm_fourierCoeff_two_eq]
      exact hf.eLpNorm_lt_top
  have heq (N : ℕ) : eLpNorm (fejerMean N f - f) 2 haarAddCircle =
      eLpNorm ((fun n ↦ AddCircle.fourierCoeff (fun x : AddCircle T ↦ (fejerKernel N x : ℂ)) n •
        AddCircle.fourierCoeff f n) - AddCircle.fourierCoeff f) 2 Measure.count := by
    have hN : MemLp (fejerMean N f) 2 haarAddCircle :=
      (continuous_fejerMean N hfi).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← (hN.sub hf).eLpNorm_fourierCoeff_two_eq]
    congr 1
    ext n
    rw [Pi.sub_def (fejerMean N f), fourierCoeff_sub (hN.integrable one_le_two) hfi,
      fourierCoeff_fejerMean N hfi, Pi.sub_apply]
  simp only [heq]
  exact tendsto_eLpNorm_smul_sub_of_ae_tendsto_one (C := 1) (by norm_num) hcoeff
    (Eventually.of_forall fun _ ↦ AEStronglyMeasurable.of_discrete)
    (Eventually.of_forall fun N ↦ ae_of_all _ (norm_fourierCoeff_fejerKernel_le_one N))
    (ae_of_all _ tendsto_fourierCoeff_fejerKernel)

/-- **`L²` convergence of Fejér means** of a square integrable real function on the circle. -/
theorem _root_.MeasureTheory.MemLp.tendsto_eLpNorm_fejerMean_sub_real {f : AddCircle T → ℝ}
    (hf : MemLp f 2 haarAddCircle) :
    Tendsto (fun N ↦ eLpNorm (fejerMean N f - f) 2 haarAddCircle) atTop (𝓝 0) := by
  have hc : MemLp (fun x ↦ (f x : ℂ)) 2 haarAddCircle := hf.ofReal
  have hfi : Integrable f haarAddCircle := hf.integrable one_le_two
  refine hc.tendsto_eLpNorm_fejerMean_sub.congr fun N ↦ eLpNorm_congr_norm_ae
    ((continuous_fejerMean N (hc.integrable one_le_two)).aestronglyMeasurable.sub
      hc.aestronglyMeasurable)
    ((continuous_fejerMean N hfi).aestronglyMeasurable.sub hf.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [Pi.sub_apply, Pi.sub_apply, ← ofReal_fejerMean, ← Complex.ofReal_sub, Complex.norm_real]

end Mean

end TauCeti
