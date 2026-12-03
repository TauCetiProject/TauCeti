/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.I
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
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
* `Complex.analyticOnNhd_besselI`: `I_ν` is holomorphic on the slit plane;
  `Complex.analyticAt_besselI_int`: `I_n` is entire for `n ∈ ℤ`;
* `Complex.besselI_neg_int`: `I_{−n} = I_n` for `n ∈ ℤ` (DLMF 10.27.1);
* `Complex.besselI_int_neg`: `I_n(−z) = (−1)ⁿ I_n(z)` for `n ∈ ℤ` (DLMF 10.34.1);
* `Complex.two_mul_self_mul_besselI`, `Complex.hasDerivAt_besselI`,
  `Complex.besselI_sub_one_add_besselI_add_one`: the recurrences DLMF 10.29.1–10.29.2;
* `Complex.besselI_ode`: the modified Bessel equation DLMF 10.25.1,
  `z² I_ν′′ + z I_ν′ − (z² + ν²) I_ν = 0` on the slit plane, for every complex `ν`.

## References

* NIST Digital Library of Mathematical Functions, §§10.25, 10.27, 10.29,
  <https://dlmf.nist.gov/10.25>.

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
open scoped Topology Nat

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

/-- **The modified Bessel equation** (DLMF 10.25.1): on the slit plane, `I_ν` satisfies
`z² I_ν′′(z) + z I_ν′(z) − (z² + ν²) I_ν(z) = 0`, for every complex order `ν`. -/
theorem besselI_ode (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv^[2] (besselI ν) z + z * deriv (besselI ν) z - (z ^ 2 + ν ^ 2) * besselI ν z =
      0 := by
  have hz0 := slitPlane_ne_zero hz
  have hd : deriv (besselI ν) =ᶠ[𝓝 z] fun w => ν / w * besselI ν w + besselI (ν + 1) w := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact deriv_besselI ν hw
  have hI₁ := hasDerivAt_besselI' (ν + 1) hz
  rw [add_sub_cancel_right] at hI₁
  have h2 : HasDerivAt (fun w => ν / w * besselI ν w + besselI (ν + 1) w)
      ((0 * z - ν * 1) / z ^ 2 * besselI ν z + ν / z * (ν / z * besselI ν z + besselI (ν + 1) z) +
        (besselI ν z - (ν + 1) / z * besselI (ν + 1) z)) z :=
    (((hasDerivAt_const z ν).div (hasDerivAt_id' z) hz0).mul (hasDerivAt_besselI ν hz)).add hI₁
  rw [Function.iterate_succ_apply', Function.iterate_one, hd.deriv_eq, h2.deriv,
    deriv_besselI ν hz]
  field_simp
  ring

end Complex
