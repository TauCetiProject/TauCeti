/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.Basic
public import TauCeti.RingTheory.Polynomial.Jacobi.Gegenbauer
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Contraction of Gegenbauer polynomials to Bessel functions

For `Re p > 0` and real `r ≠ 0`, the Gegenbauer polynomials at the angle `r / l`, normalized by
`l! / Γ(2p + l)`, tend to a Bessel function as the degree `l` grows:

`l! / Γ(2p + l) · C_l^{(p)}(cos (r / l)) → √π / ((2r)^{p - 1/2} Γ(p)) · J_{p - 1/2}(r)`,

with the principal branch of the complex power (Vilenkin–Klimyk, Vol. 2, §9.3.4 (3), p. 51,
with `(2r)` where the printed denominator has `(2p)`). At `p = 1/2` it is the Mehler–Heine limit
`P_l(cos (r / l)) → J₀(r)`. Since `C_l^{(p)}(1) = Γ(2p + l) / (l! Γ(2p))`, at `p = (n - 1)/2`
with `n ≥ 2` the polynomials normalized by their value at `1` tend to the zonal Bessel function:
`C_l^{(p)}(cos (r / l)) / C_l^{(p)}(1) → Ω_n(1, r)` for every real `r`, the contraction of the
zonal spherical functions of `SO(n + 1)` to those of the motion group `M(n)`.

## Main results

* `Polynomial.tendsto_gegenbauer_besselJ`: the contraction limit, for `Re p > 0` and `r ≠ 0`.
* `Polynomial.tendsto_gegenbauer_div_eval_one_besselZonal`: the normalized form
  `C_l^{(p)}(cos (r / l)) / C_l^{(p)}(1) → Ω_n(1, r)` at `p = (n - 1)/2`, `n ≥ 2`.

## Implementation notes

The expansion of `C_l^{(p)}` about `1` (`Polynomial.eval_one_add_gegenbauer`) at
`cos (r / l) = 1 - 2 sin² (r / (2l))`, multiplied by `l! / Γ(2p + l)`, is the finite sum
`∑_k (-1)ᵏ / (Γ(2p) k! (p + 1/2)_k) · l(l - 1)⋯(l - k + 1) (2p + l)_k sin^{2k} (r / (2l))`,
by `Γ(2p + l) = Γ(2p) (2p)_l` and `(2p)_{2k} = 4ᵏ (p)_k (p + 1/2)_k`. Its `k`-th term tends to
`(-1)ᵏ (r/2)^{2k} / (Γ(2p) k! (p + 1/2)_k)` and is bounded by
`(2 (‖2p‖ + 2) (r/2)²)ᵏ / (‖Γ(2p)‖ k!)` uniformly in `l ≥ 1`, so the sums converge by dominated
convergence (Tannery's theorem). For `r ≠ 0` the limit is the power series of `J_{p - 1/2}(r)`,
by Legendre's duplication formula. The expansion about `1` is used instead of the explicit sum in
powers of `2 cos (r / l)`, whose terms do not converge separately.

The statement follows the Gegenbauer limit in `SFVK/MotionGroups/Contraction.lean` of
B. Braams, `lean-SFVK` (<https://github.com/bjbraams/lean-SFVK>), stated there for the
ultraspherical polynomials of lean-DLMF; the proof is written for the Tau Ceti API, with AI
assistance (Claude).

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Volume 2, Kluwer, 1993, §9.3.4 (3), p. 51, with §9.3.3 (1)–(3), pp. 48–49.
* NIST *Digital Library of Mathematical Functions*, 18.11.5, <https://dlmf.nist.gov/18.11>.
-/

public section

open Filter Topology Finset
open scoped Nat Real

namespace Polynomial

/-- For `Re p > 0`, also `Re (2p) > 0`. -/
private theorem re_two_mul_pos {p : ℂ} (hp : 0 < p.re) : 0 < (2 * p).re := by
  simpa using mul_pos two_pos hp

/-- For `Re p > 0`, also `Re (p + 1/2) > 0`. -/
private theorem re_add_half_pos {p : ℂ} (hp : 0 < p.re) : 0 < (p + 1 / 2).re := by
  simpa using add_pos hp one_half_pos

/-- The `k`-th term of the contraction sum in degree `l`:
`(-1)ᵏ / (Γ(2p) k! (p + 1/2)_k) · l(l - 1)⋯(l - k + 1) (2p + l)_k sin^{2k} (r / (2l))`. -/
private noncomputable def contractionTerm (p : ℂ) (r : ℝ) (l k : ℕ) : ℂ :=
  (-1) ^ k / (Complex.Gamma (2 * p) * k ! * (ascPochhammer ℂ k).eval (p + 1 / 2)) *
    ((l.descFactorial k : ℂ) * (ascPochhammer ℂ k).eval (2 * p + l) *
      (Real.sin (r / l / 2) : ℂ) ^ (2 * k))

/-- The contraction terms of index `k > l` vanish with the falling factorial
`l(l - 1)⋯(l - k + 1)`. -/
private theorem contractionTerm_of_lt (p : ℂ) (r : ℝ) {l k : ℕ} (h : l < k) :
    contractionTerm p r l k = 0 := by
  simp [contractionTerm, Nat.descFactorial_eq_zero_iff_lt.2 h]

/-- The normalized Gegenbauer polynomial at `cos (r / l)` is the finite sum of the contraction
terms. -/
private theorem sum_contractionTerm {p : ℂ} (hp : 0 < p.re) (r : ℝ) (l : ℕ) :
    (l ! : ℂ) / Complex.Gamma (2 * p + l) * (gegenbauer p l).eval (Real.cos (r / l) : ℂ) =
      ∑ k ∈ range (l + 1), contractionTerm p r l k := by
  have h2p : 0 < (2 * p).re := re_two_mul_pos hp
  have hcos : (Real.cos (r / l) : ℂ) = 1 + -2 * (Real.sin (r / l / 2) : ℂ) ^ 2 := by
    have h := Real.cos_two_mul_eq_one_sub (r / l / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h
    rw [h]
    push_cast
    ring
  rw [hcos, eval_one_add_gegenbauer, mul_sum,
    Complex.Gamma_add_natCast_eq_ascPochhammer_eval_mul (Complex.ne_neg_natCast_of_re_pos h2p)]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkl : k ≤ l := Nat.lt_succ_iff.1 (mem_range.1 hk)
  have hG := Complex.Gamma_ne_zero_of_re_pos h2p
  have hA := TauCeti.ascPochhammer_eval_ne_zero (Complex.ne_neg_natCast_of_re_pos h2p) l
  have hP := TauCeti.ascPochhammer_eval_ne_zero (Complex.ne_neg_natCast_of_re_pos hp) k
  have hQ := TauCeti.ascPochhammer_eval_ne_zero
    (Complex.ne_neg_natCast_of_re_pos (re_add_half_pos hp)) k
  -- `(2p)_{2k} (2p + 2k)_{l-k} = (2p)_{l+k} = (2p)_l (2p + l)_k`, with the duplication formula
  have hPE : (ascPochhammer ℂ (l - k)).eval (2 * p + 2 * k) =
      (ascPochhammer ℂ l).eval (2 * p) * (ascPochhammer ℂ k).eval (2 * p + l) /
        (4 ^ k * (ascPochhammer ℂ k).eval p * (ascPochhammer ℂ k).eval (p + 1 / 2)) := by
    have h1 := TauCeti.ascPochhammer_add_eval (2 * p) (2 * k) (l - k)
    rw [show 2 * k + (l - k) = l + k by omega, TauCeti.ascPochhammer_add_eval] at h1
    push_cast at h1
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hP) hQ),
      ← TauCeti.ascPochhammer_eval_two_mul, h1]
    ring
  have hfact : (l ! : ℂ) = (l - k)! * l.descFactorial k := by
    exact_mod_cast (Nat.factorial_mul_descFactorial hkl).symm
  simp only [← eval_eq_smeval, Algebra.smul_def, eq_ratCast]
  have hk! : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have hlk! : ((l - k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (l - k).factorial_ne_zero
  rw [contractionTerm, hPE, hfact, show (4 : ℂ) = 2 * 2 by norm_num, mul_pow]
  push_cast
  rw [mul_pow, neg_pow (2 : ℂ) k, ← pow_mul]
  field_simp

/-- The limit of one contraction term: `(-1)ᵏ (r/2)^{2k} / (Γ(2p) k! (p + 1/2)_k)`. -/
private theorem tendsto_contractionTerm (p : ℂ) (r : ℝ) (k : ℕ) :
    Tendsto (fun l ↦ contractionTerm p r l k) atTop
      (𝓝 ((-1) ^ k / (Complex.Gamma (2 * p) * k ! * (ascPochhammer ℂ k).eval (p + 1 / 2)) *
        ((r / 2 : ℝ) : ℂ) ^ (2 * k))) := by
  have hsin : Tendsto (fun l : ℕ ↦ (l : ℝ) * Real.sin (r / l / 2)) atTop (𝓝 (r / 2)) := by
    simpa [nsmul_eq_mul, smul_eq_mul, div_right_comm r 2] using
      (Real.hasDerivAt_sin 0).tendsto_nsmul_sub_add_div (r / 2)
  have h := (((TauCeti.tendsto_ascPochhammer_eval_add_natCast_div_pow (-((k : ℂ) - 1)) k).mul
    (TauCeti.tendsto_ascPochhammer_eval_add_natCast_div_pow (2 * p) k)).mul
      (((Complex.continuous_ofReal.tendsto _).comp hsin).pow (2 * k))).const_mul
    ((-1) ^ k / (Complex.Gamma (2 * p) * k ! * (ascPochhammer ℂ k).eval (p + 1 / 2)))
  rw [one_mul, one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with l hl
  have : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl
  -- `l(l - 1)⋯(l - k + 1) = (l - k + 1)ₖ` and `sin^{2k} = (l sin)^{2k} / l^{2k}`
  have hD : (l.descFactorial k : ℂ) = (ascPochhammer ℂ k).eval (-((k : ℂ) - 1) + l) := by
    rw [← descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_ascPochhammer]
    ring_nf
  rw [contractionTerm, hD, Function.comp_apply, Complex.ofReal_mul, Complex.ofReal_natCast,
    mul_pow, pow_mul (l : ℂ) 2 k]
  field_simp
  ring

/-- A bound for one contraction term, uniform in the degree `l ≥ 1`. -/
private theorem norm_contractionTerm_le {p : ℂ} (hp : 0 < p.re) (r : ℝ) {l : ℕ} (hl : l ≠ 0)
    (k : ℕ) : ‖contractionTerm p r l k‖ ≤
      (2 * (‖2 * p‖ + 2) * (r / 2) ^ 2) ^ k / (‖Complex.Gamma (2 * p)‖ * k !) := by
  rcases lt_or_ge l k with hlk | hkl
  · rw [contractionTerm_of_lt p r hlk, norm_zero]
    positivity
  have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hl)
  have hG : 0 < ‖Complex.Gamma (2 * p)‖ :=
    norm_pos_iff.2 (Complex.Gamma_ne_zero_of_re_pos (re_two_mul_pos hp))
  have hQ : (1 / 2 : ℝ) ^ k ≤ ‖(ascPochhammer ℂ k).eval (p + 1 / 2)‖ :=
    TauCeti.pow_le_norm_ascPochhammer_eval (by norm_num) fun j _ ↦ by
      refine le_trans ?_ (Complex.re_le_norm _)
      simp only [Complex.add_re, Complex.natCast_re, Complex.div_ofNat_re, Complex.one_re]
      linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  have hD : ‖(l.descFactorial k : ℂ)‖ ≤ (l : ℝ) ^ k := by
    rw [Complex.norm_natCast]
    exact_mod_cast Nat.descFactorial_le_pow l k
  have hB : ‖(ascPochhammer ℂ k).eval (2 * p + l)‖ ≤ ((‖2 * p‖ + 2) * l) ^ k := by
    rw [TauCeti.ascPochhammer_eval_eq_prod_range, norm_prod]
    refine (prod_le_prod₀ (g := fun _ ↦ (‖2 * p‖ + 2) * (l : ℝ)) (fun _ _ ↦ norm_nonneg _)
      fun j hj ↦ ?_).trans_eq (by rw [prod_const, card_range])
    have hj : (j : ℝ) ≤ l := by exact_mod_cast (mem_range.1 hj).le.trans hkl
    calc ‖2 * p + l + j‖ ≤ ‖2 * p‖ + ‖(l : ℂ)‖ + ‖(j : ℂ)‖ := norm_add₃_le
      _ = ‖2 * p‖ + l + j := by rw [Complex.norm_natCast, Complex.norm_natCast]
      _ ≤ (‖2 * p‖ + 2) * l := by nlinarith [norm_nonneg (2 * p)]
  have hS : ‖(Real.sin (r / l / 2) : ℂ) ^ (2 * k)‖ ≤ (|r| / l / 2) ^ (2 * k) := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    exact Real.abs_sin_le_abs.trans_eq (by rw [abs_div, abs_div, Nat.abs_cast, abs_two])
  calc ‖contractionTerm p r l k‖
      = 1 / (‖Complex.Gamma (2 * p)‖ * k ! * ‖(ascPochhammer ℂ k).eval (p + 1 / 2)‖) *
        (‖(l.descFactorial k : ℂ)‖ * ‖(ascPochhammer ℂ k).eval (2 * p + l)‖ *
          ‖(Real.sin (r / l / 2) : ℂ) ^ (2 * k)‖) := by
        simp only [contractionTerm, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
          Complex.norm_natCast]
    _ ≤ 1 / (‖Complex.Gamma (2 * p)‖ * k ! * (1 / 2) ^ k) *
        ((l : ℝ) ^ k * ((‖2 * p‖ + 2) * l) ^ k * (|r| / l / 2) ^ (2 * k)) := by
        gcongr
    _ = (2 * (‖2 * p‖ + 2) * (r / 2) ^ 2) ^ k / (‖Complex.Gamma (2 * p)‖ * k !) := by
      have hl0 : (l : ℝ) ≠ 0 := by positivity
      have e : (l : ℝ) ^ k * ((‖2 * p‖ + 2) * l) ^ k * (|r| / l / 2) ^ (2 * k) =
          ((‖2 * p‖ + 2) * (r / 2) ^ 2) ^ k := by
        rw [pow_mul, ← mul_pow, ← mul_pow, ← sq_abs (r / 2), abs_div, abs_two]
        congr 1
        field_simp
      rw [e, show (2 * (‖2 * p‖ + 2) * (r / 2) ^ 2) ^ k =
        2 ^ k * ((‖2 * p‖ + 2) * (r / 2) ^ 2) ^ k by rw [mul_assoc, mul_pow], one_div_pow]
      field_simp

/-- The limit series is the Bessel function: `∑_k (-1)ᵏ (r/2)^{2k} / (Γ(2p) k! (p + 1/2)_k)`
equals `√π / ((2r)^{p - 1/2} Γ(p)) J_{p-1/2}(r)`, by Legendre's duplication formula. -/
private theorem hasSum_limit_contractionTerm {p : ℂ} (hp : 0 < p.re) {r : ℝ} (hr : r ≠ 0) :
    HasSum (fun k : ℕ ↦ (-1) ^ k / (Complex.Gamma (2 * p) * k ! *
        (ascPochhammer ℂ k).eval (p + 1 / 2)) * ((r / 2 : ℝ) : ℂ) ^ (2 * k))
      (Real.sqrt π / ((2 * r : ℂ) ^ (p - 1 / 2) * Complex.Gamma p) *
        Complex.besselJ (p - 1 / 2) r) := by
  have hq : 0 < (p + 1 / 2).re := re_add_half_pos hp
  have hr2 : ((r / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast div_ne_zero hr two_ne_zero
  have hG := Complex.Gamma_ne_zero_of_re_pos hp
  have := Complex.Gamma_ne_zero_of_re_pos hq
  have hG2 := Complex.Gamma_ne_zero_of_re_pos (re_two_mul_pos hp)
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h2ν : (2 : ℂ) ^ (p - 1 / 2) ≠ 0 := (Complex.cpow_ne_zero_iff).2 (Or.inl two_ne_zero)
  have hrν : ((r / 2 : ℝ) : ℂ) ^ (p - 1 / 2) ≠ 0 := (Complex.cpow_ne_zero_iff).2 (Or.inl hr2)
  -- `(2r)^ν = 2^ν 2^ν (r/2)^ν` and `2^ν 2^ν 2^{1-2p} = 1`
  have h2r : (2 * r : ℂ) ^ (p - 1 / 2) =
      (2 : ℂ) ^ (p - 1 / 2) * (2 : ℂ) ^ (p - 1 / 2) * ((r / 2 : ℝ) : ℂ) ^ (p - 1 / 2) := by
    rw [show (2 * r : ℂ) = ((2 : ℝ) : ℂ) * (((2 : ℝ) : ℂ) * ((r / 2 : ℝ) : ℂ)) by push_cast; ring,
      Complex.ofReal_mul_cpow (by norm_num), Complex.ofReal_mul_cpow (by norm_num),
      Complex.ofReal_ofNat, mul_assoc]
  have h22 : (2 : ℂ) ^ (p - 1 / 2) * (2 : ℂ) ^ (p - 1 / 2) * (2 : ℂ) ^ (1 - 2 * p) = 1 := by
    rw [← Complex.cpow_add _ _ two_ne_zero, ← Complex.cpow_add _ _ two_ne_zero,
      show p - 1 / 2 + (p - 1 / 2) + (1 - 2 * p) = 0 by ring, Complex.cpow_zero]
  have hdup := Complex.Gamma_mul_Gamma_add_half p
  convert (Complex.hasSum_besselJ (p - 1 / 2) r).mul_left
    (Real.sqrt π / ((2 * r : ℂ) ^ (p - 1 / 2) * Complex.Gamma p)) using 1
  funext k
  have hk! : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have := TauCeti.ascPochhammer_eval_ne_zero (Complex.ne_neg_natCast_of_re_pos hq) k
  have hΓk : Complex.Gamma (k + (p - 1 / 2) + 1) =
      (ascPochhammer ℂ k).eval (p + 1 / 2) * Complex.Gamma (p + 1 / 2) := by
    rw [← Complex.Gamma_add_natCast_eq_ascPochhammer_eval_mul
      (Complex.ne_neg_natCast_of_re_pos hq)]
    congr 1
    ring
  have hpow : ((r : ℂ) / 2) ^ (2 * (k : ℂ) + (p - 1 / 2)) =
      ((r / 2 : ℝ) : ℂ) ^ (2 * k) * ((r / 2 : ℝ) : ℂ) ^ (p - 1 / 2) := by
    rw [show (r : ℂ) / 2 = ((r / 2 : ℝ) : ℂ) by push_cast; ring, Complex.cpow_add _ _ hr2,
      show (2 : ℂ) * k = ((2 * k : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast]
  have hΓ' : Complex.Gamma (p + 1 / 2) = Complex.Gamma (2 * p) * Real.sqrt π /
      (Complex.Gamma p * ((2 : ℂ) ^ (p - 1 / 2) * (2 : ℂ) ^ (p - 1 / 2))) := by
    rw [eq_div_iff (mul_ne_zero hG (mul_ne_zero h2ν h2ν))]
    linear_combination ((2 : ℂ) ^ (p - 1 / 2) * (2 : ℂ) ^ (p - 1 / 2)) * hdup +
      Complex.Gamma (2 * p) * Real.sqrt π * h22
  rw [hΓk, hpow, h2r, hΓ']
  -- freeze the two powers, so that `field_simp` does not normalize their exponents
  generalize ((r / 2 : ℝ) : ℂ) ^ (p - 1 / 2) = R at hrν ⊢
  generalize (2 : ℂ) ^ (p - 1 / 2) = T at h2ν ⊢
  field_simp

/-- The contraction limit as a series: for `Re p > 0` and every real `r`, the normalized Gegenbauer
polynomials tend to `∑_k (-1)ᵏ (r/2)^{2k} / (Γ(2p) k! (p + 1/2)_k)`, by dominated convergence. -/
private theorem tendsto_gegenbauer_tsum {p : ℂ} (hp : 0 < p.re) (r : ℝ) :
    Tendsto (fun l : ℕ ↦ (l ! : ℂ) / Complex.Gamma (2 * p + l) *
        (gegenbauer p l).eval (Real.cos (r / l) : ℂ))
      atTop (𝓝 (∑' k : ℕ, (-1) ^ k / (Complex.Gamma (2 * p) * k ! *
        (ascPochhammer ℂ k).eval (p + 1 / 2)) * ((r / 2 : ℝ) : ℂ) ^ (2 * k))) := by
  have hsum : Summable fun k : ℕ ↦
      (2 * (‖2 * p‖ + 2) * (r / 2) ^ 2) ^ k / (‖Complex.Gamma (2 * p)‖ * k !) :=
    ((Real.summable_pow_div_factorial _).div_const ‖Complex.Gamma (2 * p)‖).congr fun k ↦ by
      rw [div_div, mul_comm (k ! : ℝ)]
  refine (tendsto_tsum_of_dominated_convergence hsum (tendsto_contractionTerm p r) (by
    filter_upwards [eventually_ne_atTop 0] with l hl k
    exact norm_contractionTerm_le hp r hl k)).congr fun l ↦ ?_
  rw [sum_contractionTerm hp r l, tsum_eq_sum (s := range (l + 1)) fun k hk ↦
    contractionTerm_of_lt p r (by simpa using hk)]

/-- **Contraction of Gegenbauer polynomials to Bessel functions** (Vilenkin–Klimyk, Vol. 2,
§9.3.4 (3)): for `Re p > 0` and real `r ≠ 0`, as `l → ∞`,
`l! / Γ(2p + l) · C_l^{(p)}(cos (r / l)) → √π / ((2r)^{p - 1/2} Γ(p)) · J_{p - 1/2}(r)`,
with the principal branch of the complex power. -/
theorem tendsto_gegenbauer_besselJ {p : ℂ} (hp : 0 < p.re) {r : ℝ} (hr : r ≠ 0) :
    Tendsto (fun l : ℕ ↦ (l ! : ℂ) / Complex.Gamma (2 * p + l) *
        (gegenbauer p l).eval (Real.cos (r / l) : ℂ))
      atTop (𝓝 (Real.sqrt π / ((2 * r : ℂ) ^ (p - 1 / 2) * Complex.Gamma p) *
        Complex.besselJ (p - 1 / 2) r)) := by
  simpa only [(hasSum_limit_contractionTerm hp hr).tsum_eq] using tendsto_gegenbauer_tsum hp r

/-- **Contraction of the normalized Gegenbauer polynomials to the zonal Bessel functions**: for
`n ≥ 2`, `p = (n - 1)/2` and every real `r`, `C_l^{(p)}(cos (r / l)) / C_l^{(p)}(1) → Ω_n(1, r)`
as `l → ∞`. -/
theorem tendsto_gegenbauer_div_eval_one_besselZonal {n : ℕ} (hn : 2 ≤ n) (r : ℝ) :
    Tendsto (fun l : ℕ ↦ (gegenbauer (((n : ℂ) - 1) / 2) l).eval (Real.cos (r / l) : ℂ) /
        (gegenbauer (((n : ℂ) - 1) / 2) l).eval 1)
      atTop (𝓝 (TauCeti.besselZonal n 1 r)) := by
  set p : ℂ := ((n : ℂ) - 1) / 2 with hpdef
  have hp : 0 < p.re := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    simpa [hpdef] using (by linarith : (0 : ℝ) < ((n : ℝ) - 1) / 2)
  have h2p : 0 < (2 * p).re := re_two_mul_pos hp
  have hG2 := Complex.Gamma_ne_zero_of_re_pos h2p
  have hq : p + 1 / 2 = n / 2 := by rw [hpdef]; ring
  have h := (tendsto_gegenbauer_tsum hp r).const_mul (Complex.Gamma (2 * p))
  rw [← tsum_mul_left] at h
  convert h using 2 with l
  · -- `C_l^{(p)}(1) = (2p)_l / l!` and `Γ(2p + l) = Γ(2p) (2p)_l`
    have hA := TauCeti.ascPochhammer_eval_ne_zero (Complex.ne_neg_natCast_of_re_pos h2p) l
    rw [eval_one_gegenbauer, Complex.Gamma_add_natCast_eq_ascPochhammer_eval_mul
      (Complex.ne_neg_natCast_of_re_pos h2p), ← eval_eq_smeval, Algebra.smul_def, eq_ratCast]
    have hl! : (l ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 l.factorial_ne_zero
    push_cast
    field_simp
  · rw [TauCeti.besselZonal_def, one_pow,
      show -1 * (r : ℂ) ^ 2 / 4 = -1 * ((r : ℂ) / 2) ^ 2 by ring, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hq0 : 0 < (p + 1 / 2).re := re_add_half_pos hp
    have hQ := TauCeti.ascPochhammer_eval_ne_zero (Complex.ne_neg_natCast_of_re_pos hq0) k
    have hG' := Complex.Gamma_ne_zero_of_re_pos hq0
    have hk! : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
    rw [← hq, add_comm (k : ℂ), Complex.Gamma_add_natCast_eq_ascPochhammer_eval_mul
      (Complex.ne_neg_natCast_of_re_pos hq0), pow_mul]
    -- freeze `p + 1/2` and `Γ(2p)`, so that `field_simp` sees the nonvanishing hypotheses
    generalize p + 1 / 2 = q at hQ hG' ⊢
    generalize Complex.Gamma (2 * p) = G at hG2 ⊢
    push_cast
    rw [mul_pow]
    field_simp

end Polynomial
