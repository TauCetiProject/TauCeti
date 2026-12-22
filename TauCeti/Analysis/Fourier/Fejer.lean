/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Monomial
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Normed.Group.AddCircle
import TauCeti.Analysis.SpecialFunctions.Trigonometric.SineRatio

/-!
# Fejér kernels and positive Fourier approximation on the circle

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

The Fejér means `fejerMean` are finite Fourier polynomials given by convolution with this
kernel. They preserve almost everywhere nonnegativity and converge in `L²`. Their triangular
Fourier multipliers decrease every summable nonnegative weighted quadratic Fourier energy,
and the approximating energies converge to that of the input. The weight `|n|` gives the
energy of the Poisson generator, allowing positive polynomial approximation in its energy domain.

The approximation and energy estimates are used in F. B. Weissler, *Logarithmic Sobolev
inequalities and hypercontractive estimates on the circle*, J. Funct. Anal. **37** (1980),
218–234.

The development is motivated by the real periodic Fejér kernel and convergence formalization
in the [PrimeNumberTheoremAnd formalization][PNTFejer], by Aristotle (Harmonic) and
Dr. Gotthelf. That source uses half the usual real kernel with weight
`1 / π`;
here the kernel is normalized against probability Haar measure for every positive period.

[PNTFejer]:
https://github.com/TauCetiProject/PrimeNumberTheoremAnd/blob/dc6e36e/PrimeNumberTheoremAnd/Unused/Fejer_I_know_this_is_dirty_but_it_typechecks.lean
-/

public section

open MeasureTheory AddCircle
open scoped BigOperators ComplexConjugate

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

omit [Fact (0 < T)] in
/-- The Fejér kernel is the finite Fourier sum of its triangular coefficients. -/
theorem ofReal_fejerKernel_eq_sum_fourier (N : ℕ) (x : AddCircle T) :
    (fejerKernel N x : ℂ) = ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      AddCircle.fourier k x * (((N - k.natAbs : ℕ) : ℂ) / N) := by
  symm
  by_cases hN : N = 0
  · subst N
    simp
  have hw (k : ℤ) : ((N - k.natAbs : ℕ) : ℝ) = max 0 ((N : ℝ) - |(k : ℝ)|) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    by_cases hk : k.natAbs ≤ N
    · rw [Nat.cast_sub hk, max_eq_right (sub_nonneg.mpr (by exact_mod_cast hk))]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hk), Nat.cast_zero,
        max_eq_left (sub_nonpos.mpr (by exact_mod_cast le_of_not_ge hk))]
  have h := sum_Icc_max_sub_abs_mul_fourier (M := N) (K := N) le_rfl x
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN : (N : ℂ) ≠ 0)
  rw [← h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← hw]
  push_cast
  field_simp

end TauCeti

public noncomputable section

open MeasureTheory AddCircle Filter
open scoped Topology ComplexOrder

namespace TauCeti

variable {T : ℝ} [Fact (0 < T)]

/-- The Fejér mean of order `N`, with triangular Fourier weights. Order zero is zero. -/
def fejerMean (N : ℕ) (f : AddCircle T → ℂ) : AddCircle T → ℂ :=
  fun x ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
    AddCircle.fourier k x * (((N - k.natAbs : ℕ) : ℂ) / N * AddCircle.fourierCoeff f k)

/-- The Fejér mean is its finite Fourier polynomial. -/
theorem fejerMean_def (N : ℕ) (f : AddCircle T → ℂ) :
    fejerMean N f = fun x ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      AddCircle.fourier k x * (((N - k.natAbs : ℕ) : ℂ) / N * AddCircle.fourierCoeff f k) := (rfl)

/-- Every Fejér mean is continuous, even if the input is not integrable. -/
@[fun_prop]
theorem continuous_fejerMean (N : ℕ) (f : AddCircle T → ℂ) : Continuous (fejerMean N f) := by
  unfold fejerMean
  fun_prop

/-- The zeroth-order Fejér mean vanishes. -/
@[simp]
theorem fejerMean_zero_order (f : AddCircle T → ℂ) : fejerMean 0 f = 0 := by
  ext x
  simp [fejerMean_def]

/-- The Fejér mean of zero vanishes. -/
@[simp]
theorem fejerMean_zero (N : ℕ) : fejerMean (T := T) N 0 = 0 := by
  ext x
  simp [fejerMean_def, AddCircle.fourierCoeff]

/-- Fejér means depend only on the almost everywhere class of the input. -/
theorem fejerMean_congr_ae (N : ℕ) {f g : AddCircle T → ℂ} (h : f =ᵐ[haarAddCircle] g) :
    fejerMean N f = fejerMean N g := by
  simp only [fejerMean_def, AddCircle.fourierCoeff_congr_ae h]

/-- Fejér means commute with scalar multiplication. -/
theorem fejerMean_smul (N : ℕ) (c : ℂ) (f : AddCircle T → ℂ) :
    fejerMean N (c • f) = c • fejerMean N f := by
  ext x
  simp only [fejerMean_def, AddCircle.fourierCoeff_const_smul, smul_eq_mul, Pi.smul_apply,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Fejér means are additive on integrable inputs. -/
theorem fejerMean_add (N : ℕ) {f g : AddCircle T → ℂ}
    (hf : Integrable f haarAddCircle) (hg : Integrable g haarAddCircle) :
    fejerMean N (f + g) = fejerMean N f + fejerMean N g := by
  ext x
  simp only [fejerMean_def, AddCircle.fourierCoeff_add hf hg, Pi.add_apply,
    mul_add, Finset.sum_add_distrib]

/-- The Fourier multiplier of the Fejér mean is the truncated triangular weight. -/
@[simp]
theorem fourierCoeff_fejerMean (N : ℕ) (f : AddCircle T → ℂ) (k : ℤ) :
    AddCircle.fourierCoeff (fejerMean N f) k =
      ((N - k.natAbs : ℕ) : ℂ) / N * AddCircle.fourierCoeff f k := by
  have h := congrFun (fourierCoeff_sum_fourier_smul (T := T)
    (Finset.Icc (-(N : ℤ)) N)
    (fun k ↦ ((N - k.natAbs : ℕ) : ℂ) / N * AddCircle.fourierCoeff f k)) k
  simp only [smul_eq_mul] at h
  rw [fejerMean_def, h]
  by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) N
  · exact Set.indicator_of_mem hk _
  · have hNk : N ≤ k.natAbs := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hk
      omega
    rw [Set.indicator_of_notMem hk]
    simp [Nat.sub_eq_zero_of_le hNk]

/-- Fejér means are convolutions with the nonnegative normalized Fejér kernels. -/
theorem fejerMean_eq_integral (N : ℕ) {f : AddCircle T → ℂ}
    (hf : Integrable f haarAddCircle) (x : AddCircle T) :
    fejerMean N f x = ∫ t : AddCircle T, (fejerKernel N t : ℂ) * f (x - t) ∂haarAddCircle := by
  simp_rw [ofReal_fejerKernel_eq_sum_fourier N, Finset.sum_mul]
  rw [integral_finsetSum]
  · unfold fejerMean
    apply Finset.sum_congr rfl
    intro k _
    simp_rw [mul_right_comm (AddCircle.fourier k _) _ (f _)]
    rw [integral_mul_const]
    simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using
      congrArg (fun z : ℂ ↦ z * (((N - k.natAbs : ℕ) : ℂ) / N))
        (integral_fourier_smul_sub_eq k f x).symm
  · intro k _
    exact (((hf.comp_sub_left x).bdd_mul (AddCircle.fourier k).continuous.aestronglyMeasurable
      (.of_forall fun t ↦ (norm_fourier_apply k t).le)).mul_const
        (((N - k.natAbs : ℕ) : ℂ) / N)).congr
        (.of_forall fun t ↦ by ring)

/-- Every positive-order Fejér mean fixes constant functions. -/
@[simp]
theorem fejerMean_const {N : ℕ} (hN : 0 < N) (c : ℂ) :
    fejerMean (T := T) N (fun _ ↦ c) = fun _ ↦ c := by
  ext x
  rw [fejerMean_eq_integral N (integrable_const c)]
  rw [integral_mul_const, integral_complex_ofReal, integral_fejerKernel N hN]
  simp

/-- Fejér means preserve almost everywhere nonnegativity, giving pointwise nonnegative
trigonometric polynomials. Here nonnegativity of a complex number includes reality. -/
theorem fejerMean_nonneg (N : ℕ) {f : AddCircle T → ℂ}
    (hpos : ∀ᵐ x ∂haarAddCircle, 0 ≤ f x) (x : AddCircle T) : 0 ≤ fejerMean N f x := by
  by_cases hf : Integrable f haarAddCircle
  · rw [fejerMean_eq_integral N hf]
    apply integral_nonneg_of_ae
    filter_upwards [(haarAddCircle.measurePreserving_sub_left x).quasiMeasurePreserving.ae hpos]
      with t ht
    exact mul_nonneg (Complex.zero_le_real.2 (fejerKernel_nonneg N t)) ht
  simp [fejerMean_def, fourierCoeff_eq_zero_of_not_integrable hf]

private theorem triangular_weight_bounds (N : ℕ) (k : ℤ) :
    ‖((N - k.natAbs : ℕ) : ℂ) / N‖ ≤ 1 ∧
      ‖((N - k.natAbs : ℕ) : ℂ) / N - 1‖ ≤ 1 := by
  have h0 : 0 ≤ ((N - k.natAbs : ℕ) : ℝ) / N := by positivity
  have h1 : ((N - k.natAbs : ℕ) : ℝ) / N ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le N k.natAbs) (by positivity)
  have hc : ((N - k.natAbs : ℕ) : ℂ) / N =
      ((((N - k.natAbs : ℕ) : ℝ) / N : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact ⟨h1, abs_le.2 ⟨by linarith, by linarith⟩⟩

private theorem tendsto_triangular_weight (k : ℤ) :
    Tendsto (fun N : ℕ ↦ ((N - k.natAbs : ℕ) : ℂ) / N) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := (1 : ℂ))).sub
    (tendsto_const_div_atTop_nhds_zero_nat (k.natAbs : ℂ))
  simp only [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop k.natAbs, eventually_ge_atTop 1] with N hN hpos
  rw [Nat.cast_sub hN, sub_div, div_self (by exact_mod_cast (by omega : N ≠ 0))]

/-- Each Fourier coefficient decreases in modulus under a Fejér mean. -/
theorem norm_fourierCoeff_fejerMean_le (N : ℕ) (f : AddCircle T → ℂ) (k : ℤ) :
    ‖AddCircle.fourierCoeff (fejerMean N f) k‖ ≤ ‖AddCircle.fourierCoeff f k‖ := by
  rw [fourierCoeff_fejerMean, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (triangular_weight_bounds N k).1

/-- Fejér means do not increase any summable nonnegative weighted quadratic Fourier energy.
Taking `w k = |k|` gives the energy of the Poisson generator. -/
theorem tsum_weight_mul_sq_norm_fourierCoeff_fejerMean_le (N : ℕ) (f : AddCircle T → ℂ)
    {w : ℤ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hs : Summable fun k ↦ w k * ‖AddCircle.fourierCoeff f k‖ ^ 2) :
    ∑' k, w k * ‖AddCircle.fourierCoeff (fejerMean N f) k‖ ^ 2 ≤
      ∑' k, w k * ‖AddCircle.fourierCoeff f k‖ ^ 2 := by
  have hle (k : ℤ) : w k * ‖AddCircle.fourierCoeff (fejerMean N f) k‖ ^ 2 ≤
      w k * ‖AddCircle.fourierCoeff f k‖ ^ 2 :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_fourierCoeff_fejerMean_le N f k) 2) (hw k)
  exact (hs.of_nonneg_of_le (fun k ↦ mul_nonneg (hw k) (sq_nonneg _)) hle).tsum_le_tsum hle hs

/-- Fejér approximation also converges in every finite nonnegative weighted quadratic
Fourier energy. -/
theorem tendsto_tsum_weight_mul_sq_norm_fourierCoeff_fejerMean (f : AddCircle T → ℂ)
    {w : ℤ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hs : Summable fun k ↦ w k * ‖AddCircle.fourierCoeff f k‖ ^ 2) :
    Tendsto (fun N ↦ ∑' k, w k * ‖AddCircle.fourierCoeff (fejerMean N f) k‖ ^ 2)
      atTop (𝓝 (∑' k, w k * ‖AddCircle.fourierCoeff f k‖ ^ 2)) := by
  apply tendsto_tsum_of_dominated_convergence hs
  · intro k
    simp only [fourierCoeff_fejerMean]
    simpa using tendsto_const_nhds.mul
      (((tendsto_triangular_weight k).mul_const (AddCircle.fourierCoeff f k)).norm.pow 2)
  · apply Eventually.of_forall
    intro N k
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw k) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_fourierCoeff_fejerMean_le N f k) 2) (hw k)

/-- Fejér means converge in `L²` to every square-integrable function on the circle. -/
theorem tendsto_eLpNorm_fejerMean_sub {f : AddCircle T → ℂ}
    (hf : MemLp f 2 haarAddCircle) :
    Tendsto (fun N ↦ eLpNorm (fun x ↦ fejerMean N f x - f x) 2 haarAddCircle)
      atTop (𝓝 0) := by
  have hmem (N : ℕ) : MemLp (fun x ↦ fejerMean N f x - f x) 2 haarAddCircle :=
    ((continuous_fejerMean N f).memLp_of_hasCompactSupport (.of_compactSpace _)).sub hf
  have hcoeff (N : ℕ) (k : ℤ) :
      AddCircle.fourierCoeff (fun x ↦ fejerMean N f x - f x) k =
        (((N - k.natAbs : ℕ) : ℂ) / N - 1) * AddCircle.fourierCoeff f k := by
    rw [fourierCoeff_sub
      ((continuous_fejerMean N f).integrable_of_hasCompactSupport (.of_compactSpace _))
      (hf.integrable (by norm_num)), fourierCoeff_fejerMean]
    ring
  have hs : Summable fun k ↦ ‖AddCircle.fourierCoeff f k‖ ^ 2 := by
    simpa only [AddCircle.fourierCoeff_congr_ae hf.coeFn_toLp] using
      (AddCircle.hasSum_sq_fourierCoeff (hf.toLp f)).summable
  have hlim : Tendsto (fun N ↦ ∑' k,
      ‖AddCircle.fourierCoeff (fun x ↦ fejerMean N f x - f x) k‖ ^ 2) atTop (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hs
      (g := fun _ ↦ (0 : ℝ)) (fun k ↦ by
        simp only [hcoeff]
        simpa using (((tendsto_triangular_weight k).sub_const 1).mul_const
          (AddCircle.fourierCoeff f k)).norm.pow 2)
      (.of_forall fun N k ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hcoeff, norm_mul]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_of_le_one_left (norm_nonneg _) (triangular_weight_bounds N k).2) 2)
  have hparseval (N : ℕ) : ∑' k,
      ‖AddCircle.fourierCoeff (fun x ↦ fejerMean N f x - f x) k‖ ^ 2 =
        ∫ x, ‖fejerMean N f x - f x‖ ^ 2 ∂haarAddCircle := by
    have h := (AddCircle.hasSum_sq_fourierCoeff ((hmem N).toLp _)).tsum_eq
    rw [AddCircle.fourierCoeff_congr_ae (hmem N).coeFn_toLp] at h
    exact h.trans (integral_congr_ae ((hmem N).coeFn_toLp.mono fun x hx ↦ by
      simpa only using congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hx))
  simp_rw [hparseval] at hlim
  have ht : Tendsto (fun N ↦ ENNReal.ofReal
      (Real.sqrt (∫ x, ‖fejerMean N f x - f x‖ ^ 2 ∂haarAddCircle))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, ENNReal.ofReal_zero] using
      ((ENNReal.continuous_ofReal.comp Real.continuous_sqrt).tendsto 0).comp hlim
  exact ht.congr (fun N ↦ (hmem N).eLpNorm_two_eq_ofReal_sqrt_integral.symm)

end TauCeti
