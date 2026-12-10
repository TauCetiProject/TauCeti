/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import TauCeti.Analysis.SpecialFunctions.Bessel.I
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.TwoDivPi
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# The modified Bessel function `I_ν` of a complex argument

The modified Bessel function of the first kind is

`I_ν(z) = (z / 2)^ν ₀F₁(; ν + 1; (z / 2)²) / Γ(ν + 1)`   (DLMF 10.25.2),

defined here, as Mathlib defines `Complex.besselJ`, with the regularized series
`Complex.regularizedHGFun 0 {ν + 1}`, so that it makes sense for every complex order `ν`, and
with the principal power `(z / 2)^ν`. It is holomorphic in `z` on the slit plane, and entire for
integer orders.

## Main definitions

* `Complex.besselI ν z`: the modified Bessel function `I_ν(z)`.

## Main results

* `Complex.besselI_ofReal`: `I_ν(x)` is Tau Ceti's `Real.besselI ν x` for real `ν` and `x ≥ 0`;
* `Complex.besselI_zero`: `I_ν(0)` is `1` for `ν = 0` and `0` otherwise;
* `Complex.hasSum_besselI`: the power series of `I_ν(z)`, for every `z`;
* `Complex.besselI_one_half_eq_sinh_div`: the order-`1/2` formula in terms of `sinh` divided by
  a principal square root, valid on all of `ℂ`;
* `Complex.besselI_one_half`, `Real.besselI_one_half`: the order-`1/2` formula in terms of `sinh`
  (DLMF 10.39.1), off the negative real axis of `ℂ` and on the whole real line, respectively;
* `Complex.analyticOnNhd_besselI`: `I_ν` is holomorphic on the slit plane;
  `Complex.analyticAt_besselI_int`: `I_n` is entire for `n ∈ ℤ`;
* `Complex.differentiable_besselI_left`: for `z ≠ 0`, `ν ↦ I_ν(z)` is entire;
* `Complex.besselI_neg_int`: `I_{−n} = I_n` for `n ∈ ℤ` (DLMF 10.27.1);
* `Complex.besselI_int_neg`: `I_n(−z) = (−1)ⁿ I_n(z)` for `n ∈ ℤ` (DLMF 10.34.1);
* `Complex.two_mul_self_mul_besselI`, `Complex.hasDerivAt_besselI`,
  `Complex.besselI_sub_one_add_besselI_add_one`: the recurrences DLMF 10.29.1–10.29.2;
* `Complex.hasDerivAt_cpow_mul_besselI`, `Complex.hasDerivAt_cpow_neg_mul_besselI`: the
  derivatives of `z^ν I_ν(z)` and `z^{−ν} I_ν(z)` (DLMF 10.29.4 with `k = 1`);
* `Complex.modifiedBessel_ode_of_hasDerivAt`: a function `f` with `f′ = (ν/z) f + g` and
  `g′ = f − ((ν + 1)/z) g` solves the modified Bessel equation DLMF 10.25.1;
* `Complex.besselI_ode`: the modified Bessel equation DLMF 10.25.1,
  `z² I_ν′′ + z I_ν′ − (z² + ν²) I_ν = 0` on the slit plane, for every complex `ν`;
* `Complex.analyticAt_uncurry_besselI`, `Complex.hasDerivAt_deriv_besselI_left`,
  `Complex.deriv_besselI_left_sub_one_sub_add_one`: `I_ν(z)` is jointly analytic in `(ν, z)` for
  `z` in the slit plane, the derivative in `z` of the order derivative `∂_ν I_ν(z)`, and the
  order derivative of the first recurrence DLMF 10.29.1;
* `Complex.besselI_eq_exp_mul_besselJ_I_mul`, `Complex.besselI_eq_exp_mul_besselJ_neg_I_mul`:
  `I_ν(z) = e^{∓νπi/2} J_ν(z e^{±πi/2})` (DLMF 10.27.6), for those `z` for which `z e^{±πi/2}` has
  principal argument `arg z ± π / 2`, and `Complex.besselI_int_eq_neg_I_zpow_mul_besselJ_I_mul`:
  `I_n(z) = (−i)ⁿ J_n(i z)` for `n ∈ ℤ` and every `z`;
* `Real.besselI_eq_re_besselI`: at every real `x`, `Real.besselI ν x` is the real part of
  `Complex.besselI ν x`.

## References

* NIST Digital Library of Mathematical Functions, §§10.25, 10.27, 10.29,
  <https://dlmf.nist.gov/10.25>.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, (9.25)–(9.31) and (9.34)–(9.36).
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  (4.12.1)–(4.12.3).

The definition and the statements follow the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), files `DLMF/Bessel/Basic/Definitions.lean` (`besselI`),
`DLMF/Bessel/Basic/Equation.lean` (`besselI_ode`, `analyticAt_besselI`, `besselI_apply_zero`),
`DLMF/Bessel/Basic/SecondKind.lean` (`hasDerivAt_besselI`, `besselI_sub_add`, `besselI_neg_int`)
and `DLMF/Bessel/Basic/RealModified.lean` (`besselI_ofReal`). The proofs follow Mathlib's
`Complex.besselJ` and Tau Ceti's `Complex.besselJ_ode`.
-/

public section

noncomputable section

open Filter
open scoped Topology Nat Real

namespace Complex

/-- The **modified Bessel function of the first kind** `I_ν(z) = (z / 2)^ν 𝐅(ν + 1, (z / 2)²)`
(DLMF 10.25.2), where `𝐅(b, w) = ∑ₙ wⁿ / (n! Γ(b + n))` is the regularized `₀F₁` series and
`(z / 2)^ν` is the principal power. -/
@[pp_nodot]
def besselI (ν z : ℂ) : ℂ := (z / 2) ^ ν * regularizedHGFun 0 {ν + 1} ((z / 2) ^ 2)

/-- The defining formula of `besselI`. -/
theorem besselI_def (ν z : ℂ) :
    besselI ν z = (z / 2) ^ ν * regularizedHGFun 0 {ν + 1} ((z / 2) ^ 2) := (rfl)

/-- `I_ν(0)` is `1` for `ν = 0` and `0` otherwise. -/
@[simp]
theorem besselI_zero (ν : ℂ) : besselI ν 0 = if ν = 0 then 1 else 0 := by
  split_ifs with h <;> simp [besselI, h, regularizedHGFunCoeff]

/-- For `μ ↦ I_μ(0)`, which is `1` at `μ = 0` and `0` elsewhere, `deriv` returns `0` everywhere.
The function is locally constant off `0`; at `0` it is discontinuous, so `deriv` returns its
default value `0`. -/
theorem deriv_besselI_left_zero (μ : ℂ) : deriv (fun μ => besselI μ 0) μ = 0 := by
  simp only [besselI_zero]
  rcases eq_or_ne μ 0 with rfl | hμ
  · refine deriv_zero_of_not_differentiableAt fun hd => ?_
    have h := hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have h0 : Tendsto (fun μ : ℂ => if μ = 0 then (1 : ℂ) else 0) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun μ hμ =>
        (ite_eq_right (Set.mem_compl_singleton_iff.mp hμ)).symm)
    simpa using tendsto_nhds_unique h h0
  · refine (Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℂ)) ?_).trans (deriv_const μ 0)
    filter_upwards [isOpen_ne.mem_nhds hμ] with ν hν
    exact ite_eq_right hν

/-- **`I_ν` restricts to the real modified Bessel function** on `[0, ∞)`: for real `ν` and
`x ≥ 0`, `I_ν(x) = Real.besselI ν x`. -/
theorem besselI_ofReal (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    besselI ν x = (Real.besselI ν x : ℂ) := by
  have hF := regularizedHGFun_zero_singleton_ofReal_im (ν + 1) ((x / 2) ^ 2)
  have hpow : ((x : ℂ) / 2) ^ (ν : ℂ) = ((x / 2 : ℝ) ^ ν : ℝ) := by
    rw [ofReal_cpow (by positivity)]
    simp only [ofReal_div, ofReal_ofNat]
  apply Complex.ext
  · rw [besselI_def, ofReal_re, Real.besselI_def]
  · rw [besselI_def, hpow, mul_im, ofReal_im, ofReal_re]
    push_cast at hF
    simp [hF]

/-- The power series of `I_ν`: `I_ν(z) = ∑ⱼ (z / 2)^ν ((z / 2)²)ʲ / (j! Γ(ν + 1 + j))`, for every
`ν` and `z`. -/
theorem hasSum_besselI (ν z : ℂ) :
    HasSum (fun j : ℕ => (z / 2) ^ ν * ((z / 2) ^ 2) ^ j / (j ! * Gamma (ν + 1 + j)))
      (besselI ν z) := by
  have h := (hasSum_regularizedHGFun (a := 0) (b := {ν + 1}) (by simp) ((z / 2) ^ 2)).mul_left
    ((z / 2) ^ ν)
  simp only [regularizedHGFunCoeff_zero_singleton] at h
  rw [besselI_def]
  convert h using 2 with j
  rw [div_eq_mul_inv]
  ring

/-- At every complex argument, the order-`1/2` modified Bessel function is
`sinh z / (√π * (z / 2)^{1/2})`, with the principal power (DLMF 10.39.1).
The quotient is totalized to zero at `z = 0`. -/
theorem besselI_one_half_eq_sinh_div (z : ℂ) :
    besselI (1 / 2) z = sinh z / ((√π : ℝ) * (z / 2) ^ (1 / 2 : ℂ)) := by
  rcases eq_or_ne z 0 with rfl | hz₀
  · norm_num [besselI_zero]
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos))
  have hp : (z / 2) ^ (1 / 2 : ℂ) * (z / 2) ^ (1 / 2 : ℂ) = z / 2 := by
    simpa only [one_div, Nat.cast_ofNat, pow_two] using
      cpow_nat_inv_pow (z / 2) (n := 2) (by decide)
  refine (hasSum_besselI (1 / 2) z).unique ((z.hasSum_sinh.div_const _).congr_fun ?_)
  intro j
  have hg : (1 / 2 : ℂ) + 1 + j = ((j + 1 : ℕ) : ℂ) + 1 / 2 := by push_cast; ring
  have hn : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
  have hΓ : Gamma ((1 / 2 : ℂ) + 1 + j) = (2 * j + 1)! * (√π : ℝ) / (2 * 4 ^ j * j !) := by
    rw [hg, Gamma_natCast_add_half_eq_factorial, hn]
    rw [Nat.factorial_succ (2 * j + 1), Nat.factorial_succ j, pow_succ (4 : ℂ)]
    push_cast
    field
  have hpow : ((z / 2) ^ 2) ^ j = z ^ (2 * j) / (4 : ℂ) ^ j := by
    norm_num [div_pow, ← pow_mul]
  have hf : (↑(j !) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hq : (z / 2) ^ (1 / 2 : ℂ) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero hz₀ (by norm_num)))
  have hodd : z ^ (2 * j + 1) = z ^ (2 * j) * (2 * ((z / 2) ^ (1 / 2 : ℂ) *
      (z / 2) ^ (1 / 2 : ℂ))) := by
    rw [pow_succ, hp, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
  rw [hΓ, hpow, hodd]
  field

/-- Off the negative real axis, the order-`1/2` modified Bessel function satisfies
`I_{1/2}(z) = (2/(πz))^{1/2} sinh z` with the principal power (DLMF 10.39.1); at `z = 0` both
sides are `0`. -/
theorem besselI_one_half {z : ℂ} (hz : z.arg ≠ π) :
    besselI (1 / 2) z = (2 / (π * z)) ^ (1 / 2 : ℂ) * sinh z := by
  rw [two_div_pi_mul_cpow_one_half hz,
    besselI_one_half_eq_sinh_div, div_eq_mul_one_div, mul_comm]

/-! ### Analyticity -/

/-- `I_ν` is analytic on the slit plane. -/
theorem analyticAt_besselI (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) : AnalyticAt ℂ (besselI ν) z := by
  fun_prop (disch := simpa [slitPlane] using hz) [besselI]

/-- `I_ν` is holomorphic on the slit plane. -/
theorem analyticOnNhd_besselI (ν : ℂ) : AnalyticOnNhd ℂ (besselI ν) slitPlane :=
  fun _ hz ↦ analyticAt_besselI ν hz

/-- **DLMF 10.27.1**: `I_{−n} = I_n` for every integer `n`. -/
theorem besselI_neg_int (n : ℤ) (z : ℂ) : besselI (-n) z = besselI n z := by
  wlog! hn : 0 ≤ n
  · simpa using (this (-n) z (by omega)).symm
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  push_cast
  have h : (z / 2) ^ (n : ℂ) = (z / 2) ^ (-n : ℂ) * ((z / 2) ^ 2) ^ n := by
    by_cases hz : z = 0
    · by_cases hn : n = 0 <;> simp [hz, hn]
    rw [← pow_mul, ← cpow_natCast, ← cpow_add _ _ (by simpa using hz)]
    push_cast
    ring_nf
  rw [besselI_def, besselI_def, regularizedHGFun_zero_singleton_neg_nat_add_one, h]
  ring

/-- `I_n` is even or odd with `n`: `I_n(−z) = (−1)ⁿ I_n(z)` for every integer `n` (DLMF 10.34.1
at `m = 1`). -/
theorem besselI_int_neg (n : ℤ) (z : ℂ) : besselI n (-z) = (-1) ^ n * besselI n z := by
  simp [besselI_def, ← mul_assoc, neg_div, ← mul_zpow]

/-- `I_n` is entire for every integer `n`. -/
@[fun_prop]
theorem analyticAt_besselI_int (n : ℤ) (z : ℂ) : AnalyticAt ℂ (besselI n) z := by
  wlog! hn : 0 ≤ n
  · have hI : besselI (n : ℂ) = besselI ((-n : ℤ) : ℂ) := by
      funext w
      rw [Int.cast_neg, besselI_neg_int]
    rw [hI]
    exact this (-n) z (by omega)
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  have hI : besselI ((n : ℤ) : ℂ) = fun w ↦ (w / 2) ^ n * regularizedHGFun 0 {(n : ℂ) + 1}
      ((w / 2) ^ 2) :=
    funext fun w => by rw [besselI_def, Int.cast_natCast, cpow_natCast]
  rw [hI]
  fun_prop

/-- `I_n` is holomorphic on the whole complex plane for every integer `n`. -/
@[fun_prop]
theorem analyticOnNhd_besselI_int (n : ℤ) : AnalyticOnNhd ℂ (besselI n) .univ :=
  fun z _ ↦ analyticAt_besselI_int n z

-- Register the general rules last so that integer-order matching does not make
-- slit-plane automation for an arbitrary complex order time out.
attribute [fun_prop] analyticAt_besselI analyticOnNhd_besselI

/-- For `z ≠ 0`, `I_ν(z)` is an entire function of the order `ν`. -/
theorem differentiable_besselI_left {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun ν => besselI ν z := by
  simp only [besselI_def]
  exact fun ν => (differentiableAt_id.const_cpow (Or.inl (div_ne_zero hz two_ne_zero))).mul
    ((differentiable_id.add_const 1).regularizedHGFun_zero_singleton (differentiable_const _) ν)

/-! ### Recurrences and derivatives -/

/-- **DLMF 10.29.1**, first identity: `2ν I_ν(z) = z I_{ν−1}(z) − z I_{ν+1}(z)`, for every `ν`
and `z`. -/
theorem two_mul_self_mul_besselI (ν z : ℂ) :
    2 * ν * besselI ν z = z * besselI (ν - 1) z - z * besselI (ν + 1) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [besselI_zero]
    split_ifs with h <;> simp [h]
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have h := regularizedHGFun_zero_singleton_eq_mul_add_mul ν ((z / 2) ^ 2)
  have h2 : ν + 1 + 1 = ν + 2 := by ring
  rw [besselI_def, besselI_def, besselI_def, sub_add_cancel, h2, h, cpow_sub _ _ hz2,
    cpow_add _ _ hz2, cpow_one]
  field_simp
  ring

/-- The derivative of `I_ν` on the slit plane (DLMF 10.29.2):
`I_ν′(z) = (ν / z) I_ν(z) + I_{ν+1}(z)`. -/
theorem hasDerivAt_besselI (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselI ν) (ν / z * besselI ν z + besselI (ν + 1) z) z := by
  have hz2 : z / 2 ∈ slitPlane := by simpa [slitPlane] using hz
  have hz0 : z / 2 ≠ 0 := slitPlane_ne_zero hz2
  have hd : HasDerivAt (fun w : ℂ => w / 2) (1 / 2) z := (hasDerivAt_id' z).div_const 2
  have hpow : HasDerivAt (fun w : ℂ => (w / 2) ^ ν) (ν * (z / 2) ^ (ν - 1) * (1 / 2)) z :=
    hd.cpow_const hz2
  have hg : HasDerivAt (fun w : ℂ => (w / 2) ^ 2) (2 * (z / 2) ^ 1 * (1 / 2)) z := hd.pow 2
  have hF : HasDerivAt (fun w : ℂ => regularizedHGFun 0 {ν + 1} ((w / 2) ^ 2))
      (regularizedHGFun 0 {ν + 1 + 1} ((z / 2) ^ 2) * (2 * (z / 2) ^ 1 * (1 / 2))) z :=
    (hasDerivAt_regularizedHGFun_zero_singleton (ν + 1) ((z / 2) ^ 2)).comp z hg
  refine (hpow.mul hF).congr_deriv ?_
  simp only [besselI, cpow_sub _ _ hz0, cpow_add _ _ hz0, cpow_one]
  field_simp

/-- The derivative of `I_ν` on the slit plane (DLMF 10.29.2), in the form
`I_ν′(z) = I_{ν−1}(z) − (ν / z) I_ν(z)`. -/
theorem hasDerivAt_besselI' (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselI ν) (besselI (ν - 1) z - ν / z * besselI ν z) z := by
  have hz0 := slitPlane_ne_zero hz
  refine (hasDerivAt_besselI ν hz).congr_deriv ?_
  have h := two_mul_self_mul_besselI ν z
  field_simp
  linear_combination h

/-- The derivative of `I_ν` on the slit plane, as a value of `deriv`:
`I_ν′(z) = (ν / z) I_ν(z) + I_{ν+1}(z)`. -/
theorem deriv_besselI (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselI ν) z = ν / z * besselI ν z + besselI (ν + 1) z :=
  (hasDerivAt_besselI ν hz).deriv

/-- **DLMF 10.29.1**, second identity: `I_{ν−1}(z) + I_{ν+1}(z) = 2 I_ν′(z)` on the slit plane. -/
theorem besselI_sub_one_add_besselI_add_one (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselI (ν - 1) z + besselI (ν + 1) z = 2 * deriv (besselI ν) z := by
  rw [deriv_besselI ν hz]
  have hz0 := slitPlane_ne_zero hz
  have h := two_mul_self_mul_besselI ν z
  field_simp
  linear_combination -h

/-- A function `f` with `f′(w) = (ν / w) f(w) + g(w)` near `z`, for a function `g` with
`g′(z) = f(z) − ((ν + 1) / z) g(z)`, solves the modified Bessel equation (DLMF 10.25.1) at `z`:
`z² f''(z) + z f′(z) − (z² + ν²) f(z) = 0`. This applies to `f = I_ν`, `g = I_{ν+1}`, and to
`f = K_ν`, `g = −K_{ν+1}`. -/
theorem modifiedBessel_ode_of_hasDerivAt {f g : ℂ → ℂ} {ν z : ℂ}
    (hf : ∀ᶠ w in 𝓝 z, HasDerivAt f (ν / w * f w + g w) w)
    (hg : HasDerivAt g (f z - (ν + 1) / z * g z) z) :
    z ^ 2 * deriv^[2] f z + z * deriv f z - (z ^ 2 + ν ^ 2) * f z = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · -- At `z = 0`, `f(w) = w (f′(w) − g(w)) / ν` off `0` forces `f(0) = 0` when `ν ≠ 0`.
    rcases eq_or_ne ν 0 with rfl | hν
    · simp
    obtain ⟨s, hs, hfs⟩ := hf.exists_mem
    have hfa : AnalyticAt ℂ f 0 :=
      DifferentiableOn.analyticAt (fun w hw => (hfs w hw).differentiableAt.differentiableWithinAt)
        hs
    have h₁ : Tendsto (fun w => w * (deriv f w - g w) / ν) (𝓝[≠] 0) (𝓝 0) := by
      have h : Tendsto (fun w => w * (deriv f w - g w) / ν) (𝓝 0)
          (𝓝 (0 * (deriv f 0 - g 0) / ν)) :=
        ((continuousAt_id.mul (hfa.deriv.continuousAt.sub hg.continuousAt)).div_const ν).tendsto
      rw [zero_mul, zero_div] at h
      exact h.mono_left nhdsWithin_le_nhds
    have h₂ : Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) := hfa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hf0 : f 0 = 0 := tendsto_nhds_unique h₂ (h₁.congr' (by
      filter_upwards [nhdsWithin_le_nhds hs, self_mem_nhdsWithin] with w hw hw0
      rw [(hfs w hw).deriv]
      field_simp [show w ≠ 0 from hw0]
      ring))
    simp [hf0]
  have hd : deriv f =ᶠ[𝓝 z] fun w => ν / w * f w + g w := hf.mono fun w hw => hw.deriv
  have h2 : HasDerivAt (fun w => ν / w * f w + g w)
      ((0 * z - ν * 1) / z ^ 2 * f z + ν / z * (ν / z * f z + g z) +
        (f z - (ν + 1) / z * g z)) z :=
    (((hasDerivAt_const z ν).div (hasDerivAt_id' z) hz).mul hf.self_of_nhds).add hg
  rw [Function.iterate_succ_apply', Function.iterate_one, hd.deriv_eq, h2.deriv,
    hf.self_of_nhds.deriv]
  field_simp
  ring

/-- **The modified Bessel equation** (DLMF 10.25.1): on the slit plane, `I_ν` satisfies
`z² I_ν′′(z) + z I_ν′(z) − (z² + ν²) I_ν(z) = 0`, for every complex order `ν`. -/
theorem besselI_ode (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv^[2] (besselI ν) z + z * deriv (besselI ν) z - (z ^ 2 + ν ^ 2) * besselI ν z =
      0 := by
  have hI₁ := hasDerivAt_besselI' (ν + 1) hz
  rw [add_sub_cancel_right] at hI₁
  exact modifiedBessel_ode_of_hasDerivAt
    (eventually_of_mem (isOpen_slitPlane.mem_nhds hz) fun w hw => hasDerivAt_besselI ν hw) hI₁

/-- The derivative of `z^ν I_ν(z)` on the slit plane is `z^ν I_{ν−1}(z)` (DLMF 10.29.4 with
`k = 1`). -/
theorem hasDerivAt_cpow_mul_besselI (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => w ^ ν * besselI ν w) (z ^ ν * besselI (ν - 1) z) z := by
  have hz0 := slitPlane_ne_zero hz
  refine (((hasDerivAt_id' z).cpow_const (c := ν) hz).mul (hasDerivAt_besselI' ν hz)).congr_deriv
    ?_
  rw [cpow_sub _ _ hz0, cpow_one]
  field_simp
  ring

/-- The derivative of `z^{−ν} I_ν(z)` on the slit plane is `z^{−ν} I_{ν+1}(z)` (DLMF 10.29.4 with
`k = 1`). -/
theorem hasDerivAt_cpow_neg_mul_besselI (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => w ^ (-ν) * besselI ν w) (z ^ (-ν) * besselI (ν + 1) z) z := by
  have hz0 := slitPlane_ne_zero hz
  refine (((hasDerivAt_id' z).cpow_const (c := -ν) hz).mul (hasDerivAt_besselI ν hz)).congr_deriv
    ?_
  rw [cpow_sub _ _ hz0, cpow_one]
  field_simp
  ring

/-! ### Dependence on the order -/

/-- `I_ν(z)` is jointly analytic in the order `ν` and the argument `z`, for `z` in the slit
plane. -/
theorem analyticAt_uncurry_besselI {p : ℂ × ℂ} (hp : p.2 ∈ slitPlane) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => besselI q.1 q.2) p := by
  have h2 : p.2 / 2 ∈ slitPlane := by simpa [slitPlane] using hp
  have hfst : AnalyticAt ℂ (fun q : ℂ × ℂ => q.1) p := analyticAt_fst
  have hsnd : AnalyticAt ℂ (fun q : ℂ × ℂ => q.2 / 2) p := analyticAt_snd.div_const
  simp only [besselI_def]
  exact (hsnd.cpow hfst h2).mul
    ((hfst.add analyticAt_const).regularizedHGFun_zero_singleton (hsnd.pow 2))

/-- The derivative in `w` of `∂_ν I_ν(w)` at order `μ`, on the slit plane:
`∂_w ∂_ν I_ν(w)|_{ν=μ} = I_μ(w)/w + (μ/w) ∂_ν I_ν(w)|_{ν=μ} + ∂_ν I_ν(w)|_{ν=μ+1}`. -/
theorem hasDerivAt_deriv_besselI_left (μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => deriv (fun ν => besselI ν w) μ)
      (besselI μ z / z + μ / z * deriv (fun ν => besselI ν z) μ +
        deriv (fun ν => besselI ν z) (μ + 1)) z := by
  have hI := differentiable_besselI_left (slitPlane_ne_zero hz)
  have hA := analyticAt_uncurry_besselI (p := (μ, z)) hz
  have hc := deriv_deriv_comm (g := fun q : ℂ × ℂ => besselI q.1 q.2) (t := μ) (x := z)
    hA.contDiffAt
  refine ((TauCeti.contDiffAt_deriv_slice_left (n := 1) hA.contDiffAt).differentiableAt
    one_ne_zero).hasDerivAt.congr_deriv ?_
  dsimp only at hc ⊢
  rw [← hc]
  have h2 : HasDerivAt (fun ν => ν / z * besselI ν z + besselI (ν + 1) z)
      (1 / z * besselI μ z + μ / z * deriv (fun ν => besselI ν z) μ +
        deriv (fun ν => besselI ν z) (μ + 1)) μ :=
    (((hasDerivAt_id' μ).div_const z).mul (hI μ).hasDerivAt).add
      ((hI (μ + 1)).hasDerivAt.comp_add_const μ 1)
  rw [funext fun ν => deriv_besselI ν hz, h2.deriv]
  ring

/-- The derivative in the order of the first identity of DLMF 10.29.1:
`∂_ν I_ν(z)|_{ν=μ−1} − ∂_ν I_ν(z)|_{ν=μ+1} = (2/z) I_μ(z) + (2μ/z) ∂_ν I_ν(z)|_{ν=μ}`, for every
`z`; at `z = 0` both sides vanish. -/
theorem deriv_besselI_left_sub_one_sub_add_one (z μ : ℂ) :
    deriv (fun ν => besselI ν z) (μ - 1) - deriv (fun ν => besselI ν z) (μ + 1) =
      2 / z * besselI μ z + 2 * μ / z * deriv (fun ν => besselI ν z) μ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [deriv_besselI_left_zero, sub_self, div_zero, zero_mul, add_zero]
  have hI := differentiable_besselI_left hz
  have h1 : HasDerivAt (fun ν => besselI (ν - 1) z - besselI (ν + 1) z)
      (deriv (fun ν => besselI ν z) (μ - 1) - deriv (fun ν => besselI ν z) (μ + 1)) μ :=
    ((hI (μ - 1)).hasDerivAt.comp_sub_const μ 1).sub ((hI (μ + 1)).hasDerivAt.comp_add_const μ 1)
  have h2 : HasDerivAt (fun ν => 2 * ν / z * besselI ν z)
      (2 / z * besselI μ z + 2 * μ / z * deriv (fun ν => besselI ν z) μ) μ := by
    refine ((((hasDerivAt_id' μ).const_mul 2).div_const z).mul (hI μ).hasDerivAt).congr_deriv ?_
    ring
  refine h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ν => ?_))
  -- `I_{ν−1}(z) − I_{ν+1}(z) = (2ν/z) I_ν(z)`
  have h := two_mul_self_mul_besselI ν z
  field_simp
  linear_combination -h

/-- DLMF 10.27.6 with the upper signs: `I_ν(z) = e^{−νπi/2} J_ν(i z)` whenever `arg z ≤ π / 2`, so
that `i z` has the principal argument `arg z + π / 2`. -/
theorem besselI_eq_exp_mul_besselJ_I_mul (ν : ℂ) {z : ℂ} (hz : arg z ≤ π / 2) :
    besselI ν z = exp (-(ν * π * I / 2)) * besselJ ν (I * z) := by
  have harg : arg I + arg (z / 2) ∈ Set.Ioc (-π) π := by
    rw [arg_I, arg_div_ofNat]
    constructor <;> linarith [neg_pi_lt_arg z, Real.pi_pos]
  have hJ : besselJ ν (I * z) = (I * (z / 2)) ^ ν * regularizedHGFun 0 {ν + 1} ((z / 2) ^ 2) := by
    simp only [besselJ_def, mul_div_assoc, mul_pow, I_sq, neg_one_mul, neg_neg]
  rw [hJ, mul_cpow harg, I_cpow, besselI_def]
  simp [← mul_assoc, ← exp_add]

/-- DLMF 10.27.6 with the lower signs: `I_ν(z) = e^{νπi/2} J_ν(−i z)` whenever `−π / 2 < arg z`, so
that `−i z` has the principal argument `arg z − π / 2`. -/
theorem besselI_eq_exp_mul_besselJ_neg_I_mul (ν : ℂ) {z : ℂ} (hz : -(π / 2) < arg z) :
    besselI ν z = exp (ν * π * I / 2) * besselJ ν (-I * z) := by
  have harg : arg (-I) + arg (z / 2) ∈ Set.Ioc (-π) π := by
    rw [arg_neg_I, arg_div_ofNat]
    constructor <;> linarith [arg_le_pi z, Real.pi_pos]
  have hJ : besselJ ν (-I * z) =
      (-I * (z / 2)) ^ ν * regularizedHGFun 0 {ν + 1} ((z / 2) ^ 2) := by
    simp only [besselJ_def, mul_div_assoc, mul_pow, neg_sq, I_sq, neg_one_mul, neg_neg]
  rw [hJ, mul_cpow harg, neg_I_cpow, besselI_def]
  simp [← mul_assoc, ← exp_add]

/-- DLMF 10.27.6 at an integer order `n`: `I_n(z) = (−i)ⁿ J_n(i z)` for every complex `z`. Both
sides are entire, so unlike `Complex.besselI_eq_exp_mul_besselJ_I_mul` no condition on `arg z` is
needed. -/
theorem besselI_int_eq_neg_I_zpow_mul_besselJ_I_mul (n : ℤ) (z : ℂ) :
    besselI n z = (-I) ^ n * besselJ n (I * z) := by
  simp [besselI_def, besselJ_def, mul_div_assoc, mul_pow, ← mul_assoc, ← mul_zpow]

end Complex

/-- At every real order `ν` and real argument `x`, `Real.besselI ν x` is the real part of
`Complex.besselI ν x`. -/
theorem Real.besselI_eq_re_besselI (ν x : ℝ) : Real.besselI ν x = (Complex.besselI ν x).re := by
  rw [Real.besselI_def, Complex.besselI_def]

/-- The order-`1/2` modified Bessel function satisfies `I_{1/2}(x) = √(2/(πx)) sinh x`
(DLMF 10.39.1). Both sides vanish for `x ≤ 0` with the real totalizations. -/
theorem Real.besselI_one_half (x : ℝ) : Real.besselI (1 / 2) x = √(2 / (π * x)) * Real.sinh x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hcos : Real.cos ((1 / 2 : ℝ) * π) = 0 := by
      rw [mul_comm, mul_one_div, Real.cos_pi_div_two]
    have hs : 2 / (π * x) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num)
      (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hx.le)
    have hp : (x / 2) ^ (1 / 2 : ℝ) = 0 := by
      rw [Real.rpow_def_of_neg (div_neg_of_neg_of_pos hx (by norm_num)), hcos, mul_zero]
    rw [Real.besselI_eq_rpow_mul, hp, Real.sqrt_eq_zero_of_nonpos hs, zero_mul, zero_mul]
  · norm_num [Real.besselI_zero]
  · rw [Real.besselI_eq_re_besselI]
    push_cast
    rw [Complex.besselI_one_half
        (Complex.slitPlane_arg_ne_pi (Complex.ofReal_mem_slitPlane.mpr hx)),
      Complex.two_div_pi_mul_ofReal_cpow_one_half hx.le, ← Complex.ofReal_sinh,
      ← Complex.ofReal_mul, Complex.ofReal_re]
