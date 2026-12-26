/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.Analysis.Wavelet.Multiresolution
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.MeasureTheory.Integral.VanishingMoments

/-!
# Support and vanishing moments of the wavelet of a finite mask

A finite mask `h` and a function `φ ∈ L²(ℝ)` give the wavelet `ψ = ∑ₙ (−1)ⁿ h_{1−n} φ(2 · − n)`,
written in the atoms of `φ` as `ψ = ∑ₙ ((−1)ⁿ h_{1−n} / √2) φ_{1,n}`. If `φ` has compact support,
so has `ψ`. If the symbol `∑ₙ h_n zⁿ` is divisible by `(1 + z)^N`, then `∫ x^q ψ(x) dx = 0` for all
`q < N`: divisibility means that `∑ₙ (−1)ⁿ h_n nˡ = 0` for `l < N`, and the `q`-th moment of
`φ(2 · − n)` is a polynomial of degree at most `q` in `n`.

No refinement equation for `φ` and no normalization of its integral is needed. The Daubechies
wavelet of order `N` is the case of a mask of `2N` entries and a scaling function supported in `[0,
2N − 1]`; it is supported in `[1 − N, N]` and has `N` vanishing moments. Vanishing moments make the
wavelet coefficients of smooth functions small.

## Main results

* `TauCeti.ae_waveletAtom_eq_zero_of_notMem_Icc`: the support of an atom.
* `TauCeti.ae_tsum_neg_one_zpow_smul_waveletAtom_eq_zero`: the support of `ψ`.
* `TauCeti.integral_pow_mul_sum_smul_waveletAtom_eq_zero`: vanishing moments of a finite combination
  of atoms of one level, from the discrete moments of its coefficients.
* `TauCeti.integral_pow_mul_tsum_neg_one_zpow_smul_waveletAtom_eq_zero`: the vanishing moments of
  `ψ`.

## References

* A. Cohen, *Numerical Analysis of Wavelet Methods*, Studies in Mathematics and its Applications
  32, North-Holland, 2003, §2.8, (2.8.19).
-/

public section

open MeasureTheory Polynomial Set

namespace TauCeti

/-- A finite combination of atoms of level `j` is almost everywhere
`2^{j/2} ∑ᵢ cᵢ φ(2^j · − kᵢ)`. -/
theorem coeFn_sum_smul_waveletAtom {ι : Type*} (s : Finset ι) (c : ι → ℝ) (j : ℤ) (k : ι → ℤ)
    (φ : L2R) :
    (∑ i ∈ s, c i • waveletAtom j (k i) φ : L2R) =ᵐ[volume]
      fun x ↦ (2 : ℝ) ^ ((j : ℝ) / 2) * ∑ i ∈ s, c i * φ (2 ^ j * x - k i) := by
  have h : ∀ᵐ x : ℝ, ∀ i ∈ s, (c i • waveletAtom j (k i) φ : L2R) x =
      c i * ((2 : ℝ) ^ ((j : ℝ) / 2) * φ (2 ^ j * x - k i)) := by
    refine (ae_ball_iff s.countable_toSet).2 fun i _ ↦ ?_
    filter_upwards [Lp.coeFn_smul (c i) (waveletAtom j (k i) φ), coeFn_waveletAtom j (k i) φ]
      with x h₁ h₂
    rw [h₁, Pi.smul_apply, h₂, smul_eq_mul]
  filter_upwards [Lp.coeFn_finsetSum s fun i ↦ c i • waveletAtom j (k i) φ, h] with x h₁ h₂
  rw [h₁, Finset.sum_apply, Finset.sum_congr rfl h₂, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

/-- If `φ` vanishes almost everywhere outside `[A, B]`, then the atom `φ_{j,k}` vanishes almost
everywhere outside `[2^{−j} (A + k), 2^{−j} (B + k)]`. -/
theorem ae_waveletAtom_eq_zero_of_notMem_Icc {φ : L2R} {A B : ℝ}
    (hφ : ∀ᵐ y : ℝ, y ∉ Icc A B → φ y = 0) (j k : ℤ) :
    ∀ᵐ x : ℝ, x ∉ Icc ((A + k) / 2 ^ j) ((B + k) / 2 ^ j) → waveletAtom j k φ x = 0 := by
  have hu : φ =ᵐ[volume] (Icc A B).indicator φ := by
    filter_upwards [hφ] with y hy
    by_cases h : y ∈ Icc A B
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hy h]
  filter_upwards [coeFn_waveletAtom_of_ae_eq j k hu] with x hx hxn
  have h2 : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
  rw [hx, indicator_of_notMem, mul_zero]
  refine fun hmem ↦ hxn ?_
  rw [mem_Icc, div_le_iff₀' h2, le_div_iff₀' h2]
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- For a mask `h` with finitely many nonzero entries, the series
`ψ = ∑ₙ (−1)ⁿ h_{1−n} φ(2 · − n)` is a finite sum over the entries of `h`. -/
theorem tsum_neg_one_zpow_smul_waveletAtom_eq_sum {h : ℤ → ℝ} {s : Finset ℤ}
    (hh : ∀ n, h n ≠ 0 → n ∈ s) (φ : L2R) :
    ∑' n : ℤ, ((-1 : ℝ) ^ n * h (1 - n) / √2) • waveletAtom 1 n φ =
      ∑ n ∈ s, ((-1 : ℝ) ^ (1 - n) * h n / √2) • waveletAtom 1 (1 - n) φ := by
  rw [← (Equiv.subLeft (1 : ℤ)).tsum_eq, tsum_eq_sum (s := s)]
  · simp only [Equiv.subLeft_apply, sub_sub_cancel]
  · intro n hn
    simp only [Equiv.subLeft_apply, sub_sub_cancel]
    rw [not_imp_comm.1 (hh n) hn, mul_zero, zero_div, zero_smul]

/-- **Support of the wavelet of a finite mask.** If `φ` vanishes almost everywhere outside `[A, B]`
and the mask `h` is supported in `[a, b]`, then `ψ = ∑ₙ (−1)ⁿ h_{1−n} φ(2 · − n)` vanishes almost
everywhere outside `[(A + 1 − b) / 2, (B + 1 − a) / 2]`. For a mask of `2N` entries, `a = 0` and
`b = 2N − 1`, and `[A, B] = [0, 2N − 1]`, this is the interval `[1 − N, N]`. -/
theorem ae_tsum_neg_one_zpow_smul_waveletAtom_eq_zero {φ : L2R} {A B : ℝ}
    (hφ : ∀ᵐ y : ℝ, y ∉ Icc A B → φ y = 0) {h : ℤ → ℝ} {a b : ℤ}
    (hh : ∀ n, h n ≠ 0 → a ≤ n ∧ n ≤ b) :
    ∀ᵐ x : ℝ, x ∉ Icc ((A + 1 - b) / 2) ((B + 1 - a) / 2) →
      (∑' n : ℤ, ((-1 : ℝ) ^ n * h (1 - n) / √2) • waveletAtom 1 n φ : L2R) x = 0 := by
  rw [tsum_neg_one_zpow_smul_waveletAtom_eq_sum fun n hn ↦ Finset.mem_Icc.2 (hh n hn)]
  have h1 : ∀ᵐ x : ℝ, ∀ n ∈ Finset.Icc a b, x ∉ Icc ((A + 1 - b) / 2) ((B + 1 - a) / 2) →
      (((-1 : ℝ) ^ (1 - n) * h n / √2) • waveletAtom 1 (1 - n) φ : L2R) x = 0 := by
    refine (ae_ball_iff (Finset.countable_toSet _)).2 fun n hn ↦ ?_
    filter_upwards [Lp.coeFn_smul ((-1 : ℝ) ^ (1 - n) * h n / √2) (waveletAtom 1 (1 - n) φ),
      ae_waveletAtom_eq_zero_of_notMem_Icc hφ 1 (1 - n)] with x hx₁ hx₂ hx
    rw [hx₁, Pi.smul_apply, hx₂, smul_zero]
    refine fun hmem ↦ hx (Icc_subset_Icc ?_ ?_ hmem)
    all_goals
      have ha : (a : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.1 hn).1
      have hb : (n : ℝ) ≤ b := by exact_mod_cast (Finset.mem_Icc.1 hn).2
      push_cast
      rw [zpow_one]
      linarith
  filter_upwards [Lp.coeFn_finsetSum (Finset.Icc a b) fun n ↦
    ((-1 : ℝ) ^ (1 - n) * h n / √2) • waveletAtom 1 (1 - n) φ, h1] with x hx₁ hx₂ hx
  rw [hx₁, Finset.sum_apply]
  exact Finset.sum_eq_zero fun n hn ↦ hx₂ n hn hx

/-- If the shifts `kᵢ` and the coefficients `cᵢ` satisfy `∑ᵢ cᵢ kᵢˡ = 0` for all `l ≤ q`, then the
`q`-th moment of the combination `∑ᵢ cᵢ φ_{j,kᵢ}` of atoms of level `j` is zero. -/
theorem integral_pow_mul_sum_smul_waveletAtom_eq_zero {ι : Type*} {s : Finset ι} {c : ι → ℝ}
    {k : ι → ℤ} {φ : L2R} {q : ℕ} (hφ : ∀ l ≤ q, Integrable fun x : ℝ ↦ x ^ l * φ x)
    (hc : ∀ l ≤ q, ∑ i ∈ s, c i * (k i : ℝ) ^ l = 0) (j : ℤ) :
    ∫ x : ℝ, x ^ q * (∑ i ∈ s, c i • waveletAtom j (k i) φ : L2R) x = 0 := by
  have h := integral_pow_smul_sum_smul_comp_mul_sub_eq_zero (φ := φ) hφ hc (2 ^ j)
  calc ∫ x : ℝ, x ^ q * (∑ i ∈ s, c i • waveletAtom j (k i) φ : L2R) x
      = ∫ x : ℝ, (2 : ℝ) ^ ((j : ℝ) / 2) * (x ^ q • ∑ i ∈ s, c i • φ (2 ^ j * x - k i)) := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_sum_smul_waveletAtom s c j k φ] with x hx
        simp only [hx, smul_eq_mul]
        exact mul_left_comm _ _ _
    _ = 0 := by rw [integral_const_mul, h, mul_zero]

/-- The alternating sums `∑ₙ (−1)ⁿ h_n nˡ`, `l < N`, of a mask whose symbol is divisible by
`(X + 1)^N` are zero. -/
private theorem sum_mul_pow_mul_neg_one_pow_eq_zero {h : ℤ → ℝ} {M N l : ℕ}
    (hdvd : (X + 1) ^ N ∣ ∑ n ∈ Finset.range M, C (h n) * X ^ n) (hl : l < N) :
    ∑ n ∈ Finset.range M, h n * (n : ℝ) ^ l * (-1) ^ n = 0 := by
  have hX : (X - C (-1 : ℝ)) = X + 1 := by simp
  rw [← hX] at hdvd
  have hsum := sum_mul_pow_mul_pow_eq_zero_of_X_sub_C_pow_dvd hdvd hl
  have hcoeff (m : ℕ) : (∑ n ∈ Finset.range M, C (h n) * X ^ n).coeff m =
      if m ∈ Finset.range M then h m else 0 := by
    simp
  rw [Polynomial.sum_eq_of_subset _ (by simp) (s := Finset.range M)] at hsum
  · rw [← hsum]
    exact Finset.sum_congr rfl fun n hn ↦ by rw [hcoeff, ite_eq_left hn]
  · intro m hm
    by_contra hmM
    exact mem_support_iff.1 hm (by rw [hcoeff, ite_eq_right hmM])

/-- The moments `∑ₙ (−1)^{1−n} h_n (1 − n)ˡ`, `l < N`, of the coefficients of the wavelet of a mask
whose symbol is divisible by `(X + 1)^N` are zero. -/
private theorem sum_neg_one_zpow_mul_one_sub_pow_eq_zero {h : ℤ → ℝ} {M N l : ℕ}
    (hdvd : (X + 1) ^ N ∣ ∑ n ∈ Finset.range M, C (h n) * X ^ n) (hl : l < N) :
    ∑ n ∈ Finset.range M,
      (-1 : ℝ) ^ (1 - (n : ℤ)) * h n / √2 * ((1 - (n : ℤ) : ℤ) : ℝ) ^ l = 0 := by
  have hterm (n : ℕ) :
      (-1 : ℝ) ^ (1 - (n : ℤ)) * h n / √2 * ((1 - (n : ℤ) : ℤ) : ℝ) ^ l =
        ∑ i ∈ Finset.range (l + 1),
          (-(-1) ^ i * l.choose i / √2) * (h n * (n : ℝ) ^ i * (-1) ^ n) := by
    have hsign : (-1 : ℝ) ^ (1 - (n : ℤ)) = -(-1) ^ n := by
      rw [zpow_sub₀ (by norm_num), zpow_one, zpow_natCast]
      rcases neg_one_pow_eq_or ℝ n with hn | hn <;> rw [hn] <;> norm_num
    have hpow : ((1 - (n : ℤ) : ℤ) : ℝ) ^ l = (-(n : ℝ) + 1) ^ l := by
      push_cast
      ring
    rw [hsign, hpow, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [neg_pow (n : ℝ), one_pow]
    ring
  simp only [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [← Finset.mul_sum, sum_mul_pow_mul_neg_one_pow_eq_zero hdvd
    ((Finset.mem_range_succ_iff.1 hi).trans_lt hl), mul_zero]

/-- **Vanishing moments of the wavelet of a finite mask.** Let the mask `h` be supported in
`[0, M)` and let `(X + 1)^N` divide its symbol `∑ₙ h_n Xⁿ`. If the moments of `φ` of order at most
`q` exist and `q < N`, then the `q`-th moment of `ψ = ∑ₙ (−1)ⁿ h_{1−n} φ(2 · − n)` is zero. Neither
a refinement equation nor a normalization of `φ` is needed. -/
theorem integral_pow_mul_tsum_neg_one_zpow_smul_waveletAtom_eq_zero {h : ℤ → ℝ} {M N : ℕ}
    (hh : ∀ n, h n ≠ 0 → 0 ≤ n ∧ n < M)
    (hdvd : (X + 1) ^ N ∣ ∑ n ∈ Finset.range M, C (h n) * X ^ n) {φ : L2R} {q : ℕ} (hq : q < N)
    (hφ : ∀ l ≤ q, Integrable fun x : ℝ ↦ x ^ l * φ x) :
    ∫ x : ℝ, x ^ q *
      (∑' n : ℤ, ((-1 : ℝ) ^ n * h (1 - n) / √2) • waveletAtom 1 n φ : L2R) x = 0 := by
  have hs (n : ℤ) (hn : h n ≠ 0) : n ∈ (Finset.range M).map Nat.castEmbedding := by
    obtain ⟨h0, hM⟩ := hh n hn
    lift n to ℕ using h0
    exact Finset.mem_map_of_mem _ (Finset.mem_range.2 (by exact_mod_cast hM))
  rw [tsum_neg_one_zpow_smul_waveletAtom_eq_sum hs, Finset.sum_map]
  exact integral_pow_mul_sum_smul_waveletAtom_eq_zero hφ
    (fun l hl ↦ sum_neg_one_zpow_mul_one_sub_pow_eq_zero hdvd (hl.trans_lt hq)) 1

/-- For a mask `h` of order `N` supported in `[0, 2N − 1]` and any `φ ∈ L²(ℝ)` vanishing outside
`[0, 2N − 1]`, the wavelet `ψ` is supported in `[1 − N, N]` and has `N` vanishing moments. -/
example {N : ℕ} {h : ℤ → ℝ} (hh : ∀ n, h n ≠ 0 → 0 ≤ n ∧ n ≤ 2 * N - 1)
    (hdvd : (X + 1) ^ N ∣ ∑ n ∈ Finset.range (2 * N), C (h n) * X ^ n) {φ : L2R}
    (hφ : ∀ᵐ y : ℝ, y ∉ Icc (0 : ℝ) (2 * N - 1) → φ y = 0) :
    (∀ᵐ x : ℝ, x ∉ Icc (1 - (N : ℝ)) N →
      (∑' n : ℤ, ((-1 : ℝ) ^ n * h (1 - n) / √2) • waveletAtom 1 n φ : L2R) x = 0) ∧
    ∀ q < N, ∫ x : ℝ, x ^ q *
      (∑' n : ℤ, ((-1 : ℝ) ^ n * h (1 - n) / √2) • waveletAtom 1 n φ : L2R) x = 0 := by
  refine ⟨?_, fun q hq ↦ integral_pow_mul_tsum_neg_one_zpow_smul_waveletAtom_eq_zero
    (M := 2 * N) (fun n hn ↦ ?_) hdvd hq fun l _ ↦ ?_⟩
  · have hl : 1 - (N : ℝ) = (0 + 1 - (2 * N - 1 : ℤ)) / 2 := by push_cast; ring
    have hr : (N : ℝ) = (2 * N - 1 + 1 - (0 : ℤ)) / 2 := by push_cast; ring
    have hsupp := ae_tsum_neg_one_zpow_smul_waveletAtom_eq_zero hφ hh
    rwa [← hl, ← hr] at hsupp
  · have := hh n hn
    push_cast
    omega
  · refine (((integrableOn_Lp_of_measure_ne_top φ one_le_two isCompact_Icc.measure_lt_top.ne)
      |>.continuousOn_mul (continuous_pow l).continuousOn isCompact_Icc)
      |>.integrable_of_ae_notMem_eq_zero (s := Icc (0 : ℝ) (2 * N - 1)) ?_)
    filter_upwards [hφ] with x hx hxn
    rw [hx hxn, mul_zero]

end TauCeti
