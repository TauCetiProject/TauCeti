/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Continuation
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.KummerLaplace
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Integrals
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Recurrences
import TauCeti.Analysis.SpecialFunctions.Pow.HalfLineExpKernel
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.StieltjesTypeIntegrals

/-!
# The generalized exponential integral

This file defines the generalized exponential integral of complex order `p`,
`E_p(z) = z^{p−1} Γ(1 − p, z)` (DLMF 8.19.1), as the principal power times the principal upper
incomplete Gamma function `Complex.upperIncompleteGamma`, together with its continuation
`E_p(e^w)` to the logarithmic plane through `Complex.upperIncompleteGammaLog`. The exponential
integral `E₁ = Γ(0, ·)` is the case `p = 1`.

## Main definitions

* `TauCeti.expIntegralE p z`: `E_p(z) = z^{p−1} Γ(1 − p, z)`. It is holomorphic on `slitPlane`;
  at `z = 0` it takes the value `0` for every `p`. For `Re p > 1`, the limit along the positive real
  axis is `1/(p − 1)` (DLMF 8.19.6). On the negative real axis it takes the junk value `0` for
  `Re p ≥ 1`
  (`TauCeti.expIntegralE_ofReal_of_nonpos`).
* `TauCeti.expIntegralELog p w`: `E_p(e^w) = e^{(p−1)w} Γ(1 − p, e^w)` on the logarithmic plane,
  entire in `p` and in `w`.

## Main results

* `TauCeti.expIntegralE_eq_cpow_mul_integral`, `TauCeti.expIntegralE_ofReal`: DLMF 8.19.2, the
  integral `z^{p−1} ∫_z^∞ e^{−t} t^{−p} dt` along the horizontal ray from `z`;
* `TauCeti.expIntegralE_eq_integral`: DLMF 8.19.3, `E_p(z) = ∫₁^∞ e^{−zt} t^{−p} dt` for
  `Re z > 0`, and `TauCeti.expIntegralE_eq_exp_neg_mul_kummerLaplace`, its continuation to
  `slitPlane` by rotating the ray;
* `TauCeti.expIntegralE_ofReal_eq_ofReal_integral`: for real `p` and `x > 0`, `E_p(x)` is the real
  integral `∫₁^∞ e^{−xt} t^{−p} dt`.
* `TauCeti.expIntegralE_eq_mul_integral_div_one_add`: DLMF 8.19.4 (equivalently 2.11.5),
  `E_p(z) = z^{p−1} e^{−z} Γ(p)⁻¹ ∫₀^∞ t^{p−1} e^{−zt}/(1 + t) dt` for `Re z > 0`, `Re p > 0`;
* `TauCeti.exists_norm_expIntegralE_le`: `‖E_p(z)‖ ≤ C (Re z)^{−c} e^{−Re z/2}` for `Re z > 0`,
  when `c ≥ 0` and `c > 1 − Re p`, and `TauCeti.isBigO_expIntegralE_add_ofReal`:
  `E_p(z + t) = O(e^{−t/2})` as `t → +∞`;
* `TauCeti.cpow_one_sub_mul_expIntegralE`: `z^{1−p} E_p(z) = Γ(1 − p, z)` for `z ≠ 0`, the
  identity behind DLMF 8.22.1;
* `TauCeti.expIntegralE_add_one`: the recurrence DLMF 8.19.12, `p E_{p+1}(z) + z E_p(z) = e^{−z}`;
* `TauCeti.hasDerivAt_expIntegralE`, `TauCeti.differentiableOn_expIntegralE`: DLMF 8.19.13,
  `E_p′ = −E_{p−1}` on `slitPlane`, and `TauCeti.differentiable_expIntegralE_left`: `E_p(z)` is
  entire in `p` for `z ∈ slitPlane`;
* `TauCeti.hasDerivAt_exp_mul_expIntegralE`: DLMF 8.19.14,
  `(e^z E_p(z))′ = e^z E_p(z) (1 + (p − 1)/z) − 1/z` on `slitPlane`;
* `TauCeti.expIntegralELog_log`: `E_p(e^{log z}) = E_p(z)` on `slitPlane`;
* `TauCeti.expIntegralELog_add_two_pi_mul_I`: the monodromy DLMF 8.19.18 for `p ∉ ℤ_{>0}`,
  `E_p(e^{w + 2πim}) = 2πi e^{mpπi} Γ(p)⁻¹ (sin(mpπ)/sin(pπ)) e^{(p−1)w} + E_p(e^w)`, and
  `TauCeti.expIntegralELog_natCast_add_one_add_two_pi_mul_I`, its limiting form
  `E_{n+1}(e^{w + 2πim}) = E_{n+1}(e^w) − 2πim (−1)ⁿ e^{nw}/n!` at the positive integers, with
  the monodromy `E₁(e^{w + 2πim}) = E₁(e^w) − 2πim` (DLMF 6.4.2) as its case `n = 0`;
* `TauCeti.expIntegralELog_add_two_pi_I`, `TauCeti.expIntegralELog_sub_two_pi_I`: the monodromy
  over one turn, `m = ±1`, in a form that holds for every `p`;
* the special values `E₀(z) = e^{−z}/z`, `E₁(z) = Γ(0, z)` and `E₂(z) = e^{−z} − z E₁(z)`.

* `TauCeti.expIntegralE_one_eq_integral`, `TauCeti.expIntegralE_one_eq_exp_neg_mul_integral`,
  `TauCeti.expIntegralE_one_ofReal`: `E₁(z) = ∫_z^∞ e^{−t}/t dt` along the horizontal ray
  (DLMF 6.2.1), `E₁(z) = e^{−z} ∫₀^∞ e^{−t}/(t + z) dt` (DLMF 6.2.2), and
  `E₁(x) = ∫_x^∞ e^{−t}/t dt` on the real axis.
* `TauCeti.expIntegralE_conj`: conjugating both arguments conjugates the value on the slit plane.
* `TauCeti.hasDerivAt_expIntegralE_one`, `TauCeti.expIntegralE_one_conj`: `E₁′(z) = −e^{−z}/z` on
  `slitPlane`, and `E₁(conj z)` is the conjugate of `E₁(z)`.
* `TauCeti.norm_expIntegralE_one_le`: `‖E₁(z)‖ ≤ 1/‖z‖` for `Re z ≥ 0`.
* `TauCeti.norm_expIntegralE_one_le_exp_div_abs_im`: `‖E₁(z)‖ ≤ e^{−Re z}/|Im z|` off the real
  axis.
* `TauCeti.tendsto_expIntegralE_one_mul_add`: `E₁(a (t + b)) → 0` as `t → +∞` for `Re a ≥ 0` and
  `a ≠ 0`, with the case `E₁(x) → 0` as `x → +∞`, `TauCeti.tendsto_expIntegralE_one_atTop`.

The integral representations of `E₁` hold for every `z`, as identities between Bochner integrals;
for `z` on the closed negative real axis these are junk values.

## References

* NIST *Digital Library of Mathematical Functions*, §8.19, <https://dlmf.nist.gov/8.19>, and
  §2.11(ii) and §6.2(i), <https://dlmf.nist.gov/6.2>.
* A. Cuyt, V. B. Petersen, B. Verdonk, H. Waadeland and W. B. Jones, *Handbook of Continued
  Fractions for Special Functions*, Springer, 2008, (14.1.1)–(14.1.4).
* F. W. J. Olver, *Asymptotics and Special Functions*, A K Peters, 1997, Ch. 2, Ex. 3.5.

The statements of DLMF 6.2.1 and 6.2.2 follow B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/ExpIntegrals/AnalyticProperties.lean`.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Set
open scoped Nat Real Topology ComplexConjugate

namespace TauCeti

/-- The generalized exponential integral `E_p(z) = z^{p−1} Γ(1 − p, z)` (DLMF 8.19.1), with the
principal power and the principal upper incomplete Gamma function. It is holomorphic on
`slitPlane` (`TauCeti.differentiableOn_expIntegralE`) and entire in `p` there
(`TauCeti.differentiable_expIntegralE_left`). Off `slitPlane` its value is not the analytic
continuation: in particular `expIntegralE p 0 = 0` for every `p`. -/
def expIntegralE (p z : ℂ) : ℂ :=
  z ^ (p - 1) * upperIncompleteGamma (1 - p) z

/-- The defining formula DLMF 8.19.1. -/
theorem expIntegralE_def (p z : ℂ) :
    expIntegralE p z = z ^ (p - 1) * upperIncompleteGamma (1 - p) z := (rfl)

/-- The generalized exponential integral on the logarithmic plane,
`E_p(e^w) = e^{(p−1)w} Γ(1 − p, e^w)`, with `Γ(1 − p, e^w)` the continuation
`Complex.upperIncompleteGammaLog`. It is entire in `p` and in `w`, and agrees with
`TauCeti.expIntegralE p z` at `w = log z` for `z ∈ slitPlane` (`TauCeti.expIntegralELog_log`). -/
def expIntegralELog (p w : ℂ) : ℂ :=
  cexp ((p - 1) * w) * upperIncompleteGammaLog (1 - p) w

/-- The defining formula of `TauCeti.expIntegralELog`. -/
theorem expIntegralELog_def (p w : ℂ) :
    expIntegralELog p w = cexp ((p - 1) * w) * upperIncompleteGammaLog (1 - p) w := (rfl)

/-- `z^{1−p} E_p(z) = Γ(1 − p, z)` for `z ≠ 0`. This is the identity behind the terminant
DLMF 8.22.1, `F_p(z) = Γ(p)/(2π) E_p(z) = Γ(p)/(2π) z^{p−1} Γ(1 − p, z)`. -/
theorem cpow_one_sub_mul_expIntegralE (p : ℂ) {z : ℂ} (hz : z ≠ 0) :
    z ^ (1 - p) * expIntegralE p z = upperIncompleteGamma (1 - p) z := by
  rw [expIntegralE_def, ← mul_assoc, ← cpow_add _ _ hz, sub_add_sub_cancel', sub_self, cpow_zero,
    one_mul]

/-! ### Integral representations -/

/-- **DLMF 8.19.2**: `E_p(z) = z^{p−1} ∫_z^∞ e^{−t} t^{−p} dt`, the integral taken along the
horizontal ray `z + t`, `t > 0`. This holds for every `z`; the integral converges absolutely for
`z ∈ slitPlane` (`Complex.integrableOn_upperIncompleteGamma_integrand`). -/
theorem expIntegralE_eq_cpow_mul_integral (p z : ℂ) :
    expIntegralE p z =
      z ^ (p - 1) * ∫ t in Ioi (0 : ℝ), (z + t) ^ (-p) * cexp (-(z + t)) := by
  rw [expIntegralE_def, upperIncompleteGamma_eq_integral, sub_sub_cancel_left]

/-- On the slit plane, conjugating the order and argument conjugates the generalized
exponential integral. -/
theorem expIntegralE_conj (p : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    expIntegralE (conj p) (conj z) = conj (expIntegralE p z) := by
  rw [expIntegralE_eq_cpow_mul_integral, expIntegralE_eq_cpow_mul_integral, map_mul,
    conj_cpow _ _ (mem_slitPlane_iff_arg.mp hz).1, map_sub, conj_conj, map_one, ← integral_conj]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have h : z + t ∈ slitPlane := by
    rw [add_comm]
    exact ofReal_add_mem_slitPlane hz (le_of_lt ht)
  rw [show conj z + t = conj (z + t) by simp, conj_cpow _ _ (mem_slitPlane_iff_arg.mp h).1,
    map_neg, conj_conj, map_mul, ← exp_conj, map_neg]

/-- **DLMF 8.19.2** on the real axis: `E_p(x) = x^{p−1} ∫ₓ^∞ t^{−p} e^{−t} dt`. -/
theorem expIntegralE_ofReal (p : ℂ) (x : ℝ) :
    expIntegralE p x = (x : ℂ) ^ (p - 1) * ∫ t in Ioi x, (t : ℂ) ^ (-p) * cexp (-(t : ℂ)) := by
  rw [expIntegralE_def, upperIncompleteGamma_ofReal, sub_sub_cancel_left]

/-- On `slitPlane`, `E_p(z) = e^{−z} K(0, −p; z)`, where `Complex.kummerLaplace 0 (-p) z` is the
Laplace integral `∫₀^∞ e^{−zt} (1 + t)^{−p} dt` continued by rotating the ray. This is the
continuation of DLMF 8.19.3 (`TauCeti.expIntegralE_eq_integral`) to `slitPlane`. -/
theorem expIntegralE_eq_exp_neg_mul_kummerLaplace (p : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    expIntegralE p z = cexp (-z) * kummerLaplace 0 (-p) z := by
  have h := kummerLaplace_zero_eq_cpow_neg_mul_exp_mul_upperIncompleteGamma (1 - p) hz
  rw [sub_sub_cancel_left, neg_sub] at h
  have he : cexp (-z) * cexp z = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [h, expIntegralE_def]
  linear_combination (-(z ^ (p - 1) * upperIncompleteGamma (1 - p) z)) * he

/-- **DLMF 8.19.3**: for `Re z > 0`, `E_p(z) = ∫₁^∞ e^{−zt} t^{−p} dt`. -/
theorem expIntegralE_eq_integral (p : ℂ) {z : ℂ} (hz : 0 < z.re) :
    expIntegralE p z = ∫ t in Ioi (1 : ℝ), cexp (-(z * t)) * (t : ℂ) ^ (-p) := by
  have hz0 := slitPlane_ne_zero (Or.inl hz)
  -- multiply by `z^{1−p}`, which turns the left side into `Γ(1 − p, z)`
  refine mul_left_cancel₀ (cpow_ne_zero_iff.2 (Or.inl hz0) : z ^ (1 - p) ≠ 0) ?_
  rw [cpow_one_sub_mul_expIntegralE p hz0,
    upperIncompleteGamma_eq_cpow_mul_integral_Ioi_one _ hz, sub_sub_cancel_left]

/-- For real `p` and `x > 0`, `E_p(x) = ∫₁^∞ e^{−xt} t^{−p} dt` is real. -/
theorem expIntegralE_ofReal_eq_ofReal_integral (p : ℝ) {x : ℝ} (hx : 0 < x) :
    expIntegralE p x = ((∫ t in Ioi (1 : ℝ), Real.exp (-(x * t)) * t ^ (-p) : ℝ) : ℂ) := by
  have he : ∀ t ∈ Ioi (1 : ℝ),
      cexp (-((x : ℂ) * t)) * (t : ℂ) ^ (-(p : ℂ)) =
        ((Real.exp (-(x * t)) * t ^ (-p) : ℝ) : ℂ) := by
    intro t ht
    simp only [ofReal_mul, ofReal_exp, ofReal_cpow (zero_lt_one.trans ht).le, ofReal_neg]
  rw [expIntegralE_eq_integral _ (by simpa using hx), ← integral_complex_ofReal]
  exact setIntegral_congr_fun measurableSet_Ioi he

/-- **DLMF 8.19.4** (equivalently DLMF 2.11.5): for `Re z > 0` and `Re p > 0`,
`E_p(z) = z^{p−1} e^{−z} Γ(p)⁻¹ ∫₀^∞ t^{p−1} e^{−zt}/(1 + t) dt`. This is DLMF 8.6.4
(`Complex.upperIncompleteGamma_eq_exp_neg_div_Gamma_mul_integral`) at `a = 1 − p`. -/
theorem expIntegralE_eq_mul_integral_div_one_add {p z : ℂ} (hp : 0 < p.re) (hz : 0 < z.re) :
    expIntegralE p z =
      z ^ (p - 1) * cexp (-z) / Gamma p *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (p - 1) * cexp (-(z * t)) / (1 + t) := by
  have ha : (1 - p).re < 1 := by
    rw [sub_re, one_re]
    linarith
  rw [expIntegralE_def, upperIncompleteGamma_eq_exp_neg_div_Gamma_mul_integral ha hz,
    sub_sub_cancel, neg_sub, ← mul_assoc, mul_div_assoc]

/-! ### Decay in the right half-plane -/

/-- For `c ≥ 0` and `c > 1 − Re p` there is a constant `C` with
`‖E_p(z)‖ ≤ C (Re z)^{−c} e^{−Re z/2}` for all `z` with `Re z > 0`. -/
theorem exists_norm_expIntegralE_le {p : ℂ} {c : ℝ} (hc : 0 ≤ c) (hcp : 1 - p.re < c) :
    ∃ C, 0 ≤ C ∧ ∀ z : ℂ, 0 < z.re →
      ‖expIntegralE p z‖ ≤ C * z.re ^ (-c) * Real.exp (-(z.re / 2)) := by
  obtain ⟨M, hM0, hM⟩ := exists_rpow_mul_exp_neg_mul_le hc (one_half_pos (α := ℝ))
  have hlt : -p.re - c < -1 := by linarith
  refine ⟨M * ∫ s in Ioi (1 : ℝ), s ^ (-p.re - c),
    mul_nonneg hM0 (setIntegral_nonneg measurableSet_Ioi fun s hs ↦
      Real.rpow_nonneg (zero_le_one.trans (le_of_lt hs)) _), fun z hz ↦ ?_⟩
  rw [expIntegralE_eq_integral p hz, mul_assoc, mul_right_comm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((integrableOn_Ioi_rpow_of_lt hlt one_pos).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs1 : 1 < s := hs
  have hs0 : 0 < s := one_pos.trans hs1
  have hzs : 0 < z.re * s := mul_pos hz hs0
  -- `e^{−xs} ≤ e^{−x/2} e^{−xs/2}` and `(xs)^c e^{−xs/2} ≤ M`
  have h1 : Real.exp (-(z.re * s)) ≤
      Real.exp (-(z.re / 2)) * Real.exp (-(1 / 2 * (z.re * s))) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith
  have h2 : Real.exp (-(1 / 2 * (z.re * s))) ≤ M * (z.re * s) ^ (-c) := by
    rw [Real.rpow_neg hzs.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact hM _ hzs.le
  calc ‖cexp (-(z * s)) * (s : ℂ) ^ (-p)‖ = Real.exp (-(z.re * s)) * s ^ (-p.re) := by
        rw [norm_mul, Complex.norm_exp, norm_cpow_eq_rpow_re_of_pos hs0, neg_re, neg_re,
          re_mul_ofReal]
    _ ≤ Real.exp (-(z.re / 2)) * (M * (z.re * s) ^ (-c)) * s ^ (-p.re) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = _ := by
        rw [Real.mul_rpow hz.le hs0.le, sub_eq_add_neg, Real.rpow_add hs0]
        ring

/-- `E_p(z + t) = O(e^{−t/2})` as `t → +∞`, along the horizontal ray from any `z`. -/
theorem isBigO_expIntegralE_add_ofReal (p z : ℂ) :
    (fun t : ℝ ↦ expIntegralE p (z + t)) =O[atTop] fun t ↦ Real.exp (-(1 / 2) * t) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_expIntegralE_le (p := p) (c := |1 - p.re| + 1)
    (by positivity) (by linarith [le_abs_self (1 - p.re)])
  refine IsBigO.of_bound (C * Real.exp (-(z.re / 2))) ?_
  filter_upwards [eventually_ge_atTop (1 - z.re)] with t ht
  have hre : (z + t).re = z.re + t := by simp
  refine (hC (z + t) (by rw [hre]; linarith)).trans ?_
  have h1 : (z.re + t) ^ (-(|1 - p.re| + 1)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.2 (by positivity))
  rw [hre, Real.norm_of_nonneg (Real.exp_nonneg _), mul_assoc C (Real.exp _), ← Real.exp_add,
    show -((z.re + t) / 2) = -(z.re / 2) + -(1 / 2) * t by ring]
  gcongr
  exact mul_le_of_le_one_right hC0 h1

/-! ### Recurrence and holomorphy -/

/-- **DLMF 8.19.12**: `p E_{p+1}(z) + z E_p(z) = e^{−z}` on `slitPlane`. -/
theorem expIntegralE_add_one (p : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    p * expIntegralE (p + 1) z + z * expIntegralE p z = cexp (-z) := by
  have hz0 := slitPlane_ne_zero hz
  have hrec := upperIncompleteGamma_add_one hz (-p)
  rw [neg_add_eq_sub] at hrec
  have h₁ : z * z ^ (p - 1) = z ^ p := by
    nth_rw 1 [← cpow_one z]
    rw [← cpow_add _ _ hz0, add_sub_cancel]
  have h₂ : z ^ p * z ^ (-p) = 1 := by rw [← cpow_add _ _ hz0, add_neg_cancel, cpow_zero]
  rw [expIntegralE_def, expIntegralE_def, add_sub_cancel_right, sub_add_eq_sub_sub,
    sub_sub_cancel_left, ← mul_assoc z, h₁, hrec]
  linear_combination cexp (-z) * h₂

/-- **DLMF 8.19.12** at `p = 1`: `E₂(z) = e^{−z} − z E₁(z)` on `slitPlane`. -/
theorem expIntegralE_two_left {z : ℂ} (hz : z ∈ slitPlane) :
    expIntegralE 2 z = cexp (-z) - z * expIntegralE 1 z := by
  have h := expIntegralE_add_one 1 hz
  rw [show (1 : ℂ) + 1 = 2 by norm_num, one_mul] at h
  linear_combination h

/-- **DLMF 8.19.13**: on `slitPlane`, `E_p′(z) = −E_{p−1}(z)`. -/
theorem hasDerivAt_expIntegralE (p : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (expIntegralE p) (-expIntegralE (p - 1) z) z := by
  have hz0 := slitPlane_ne_zero hz
  have h := ((hasDerivAt_id z).cpow_const (c := p - 1) hz).mul
    (hasDerivAt_upperIncompleteGamma hz (1 - p))
  -- `Γ(2 − p, z) = (1 − p) Γ(1 − p, z) + z^{1−p} e^{−z}`, DLMF 8.8.2
  have hrec := upperIncompleteGamma_add_one hz (1 - p)
  have h₁ : z ^ (p - 1) * z ^ (1 - p - 1) = z ^ (p - 1 - 1) * z ^ (1 - p) := by
    rw [← cpow_add _ _ hz0, ← cpow_add _ _ hz0]
    congr 1
    ring
  refine h.congr_deriv ?_
  rw [expIntegralE_def, show (1 : ℂ) - (p - 1) = 1 - p + 1 by ring, hrec]
  simp only [id_eq, mul_one]
  linear_combination (-cexp (-z)) * h₁

/-- **DLMF 8.19.13** for `deriv`: `E_p′(z) = −E_{p−1}(z)` on `slitPlane`. -/
@[simp]
theorem deriv_expIntegralE (p : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (expIntegralE p) z = -expIntegralE (p - 1) z :=
  (hasDerivAt_expIntegralE p hz).deriv

/-- `E_p` is holomorphic on `slitPlane`. -/
theorem differentiableOn_expIntegralE (p : ℂ) :
    DifferentiableOn ℂ (expIntegralE p) slitPlane := fun _ hz =>
  (hasDerivAt_expIntegralE p hz).differentiableAt.differentiableWithinAt

/-- For `z ∈ slitPlane`, `p ↦ E_p(z)` is entire. -/
theorem differentiable_expIntegralE_left {z : ℂ} (hz : z ∈ slitPlane) :
    Differentiable ℂ fun p => expIntegralE p z := fun p =>
  ((differentiableAt_id.sub_const 1).const_cpow (Or.inl (slitPlane_ne_zero hz))).mul
    ((differentiable_upperIncompleteGamma_left hz).comp (differentiable_id.const_sub 1) p)

/-- **DLMF 8.19.14**: on `slitPlane`,
`(e^z E_p(z))′ = e^z E_p(z) (1 + (p − 1)/z) − 1/z`. -/
theorem hasDerivAt_exp_mul_expIntegralE (p : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun z => cexp z * expIntegralE p z)
      (cexp z * expIntegralE p z * (1 + (p - 1) / z) - 1 / z) z := by
  have hz0 := slitPlane_ne_zero hz
  -- `(p − 1) E_p(z) + z E_{p−1}(z) = e^{−z}`, DLMF 8.19.12 at `p − 1`
  have hrec := expIntegralE_add_one (p - 1) hz
  rw [sub_add_cancel] at hrec
  have he : cexp z * cexp (-z) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  refine ((hasDerivAt_exp z).mul (hasDerivAt_expIntegralE p hz)).congr_deriv ?_
  field_simp
  linear_combination (-cexp z) * hrec - he

/-! ### The logarithmic plane -/

/-- On the principal sheet, `E_p(e^{log z}) = E_p(z)` for `z ∈ slitPlane`. -/
theorem expIntegralELog_log (p : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    expIntegralELog p (log z) = expIntegralE p z := by
  rw [expIntegralELog_def, upperIncompleteGammaLog_log hz, expIntegralE_def,
    cpow_def_of_ne_zero (slitPlane_ne_zero hz), mul_comm (log z)]

/-- On the positive axis, `E_p(e^{ln x}) = E_p(x)`. -/
theorem expIntegralELog_ofReal_log (p : ℂ) {x : ℝ} (hx : 0 < x) :
    expIntegralELog p (Real.log x) = expIntegralE p x := by
  rw [ofReal_log hx.le, expIntegralELog_log p (ofReal_mem_slitPlane.2 hx)]

/-- `w ↦ E_p(e^w)` is entire. -/
theorem differentiable_expIntegralELog (p : ℂ) : Differentiable ℂ (expIntegralELog p) := by
  have := differentiable_upperIncompleteGammaLog (1 - p)
  unfold expIntegralELog
  fun_prop

/-- `p ↦ E_p(e^w)` is entire. -/
theorem differentiable_expIntegralELog_left (w : ℂ) :
    Differentiable ℂ fun p => expIntegralELog p w := fun p =>
  ((differentiableAt_id.sub_const 1).mul_const w).cexp.mul
    ((differentiable_upperIncompleteGammaLog_left w).comp (differentiable_id.const_sub 1) p)

/-- **DLMF 8.19.18**, the monodromy of `E_p` for `p ∉ ℤ_{>0}`: on the `m`-th sheet of the
logarithmic plane,
`E_p(e^{w + 2πim}) = 2πi e^{mpπi} Γ(p)⁻¹ (sin(mpπ)/sin(pπ)) e^{(p−1)w} + E_p(e^w)`. At
`p ∈ ℤ_{≤0}` the correction term is `0` (Lean's `x / 0 = 0`), and `E_p(e^w)` is single-valued
there. For `p ∈ ℤ_{>0}` see `TauCeti.expIntegralELog_natCast_add_one_add_two_pi_mul_I`. -/
theorem expIntegralELog_add_two_pi_mul_I {p : ℂ} (hp : ∀ n : ℕ, p ≠ n + 1) (w : ℂ) (m : ℤ) :
    expIntegralELog p (w + 2 * π * I * m) =
      2 * π * I * cexp (m * p * π * I) / Gamma p *
          (Complex.sin (m * p * π) / Complex.sin (p * π)) * cexp ((p - 1) * w) +
        expIntegralELog p w := by
  have ha (n : ℕ) : 1 - p ≠ -n := fun h => hp n (by linear_combination -h)
  have h₁ : cexp ((p - 1) * (w + 2 * π * I * m)) * cexp (2 * π * I * m * (1 - p)) =
      cexp ((p - 1) * w) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  -- split off the period `m * (2πi)`
  have h₂ : cexp ((p - 1) * (w + 2 * π * I * m)) =
      cexp (2 * π * I * m * p) * cexp ((p - 1) * w) := by
    rw [← Complex.exp_add, show (p - 1) * (w + 2 * π * I * m) =
        2 * π * I * m * p + (p - 1) * w - m * (2 * π * I) by ring]
    exact (exp_periodic.int_mul m).sub_eq _
  rw [expIntegralELog_def, expIntegralELog_def, upperIncompleteGammaLog_add_two_pi_mul_I ha,
    ← exp_two_pi_mul_I_mul_sub_one_mul_Gamma_one_sub]
  linear_combination upperIncompleteGammaLog (1 - p) w * h₁ - Gamma (1 - p) * h₁ +
    Gamma (1 - p) * h₂

/-- **DLMF 8.19.18 at `p = n + 1`**, the limiting form at the positive integers: on the `m`-th
sheet of the logarithmic plane,
`E_{n+1}(e^{w + 2πim}) = E_{n+1}(e^w) − 2πim (−1)ⁿ e^{nw}/n!`. -/
theorem expIntegralELog_natCast_add_one_add_two_pi_mul_I (n : ℕ) (w : ℂ) (m : ℤ) :
    expIntegralELog (n + 1) (w + 2 * π * I * m) =
      expIntegralELog (n + 1) w - 2 * π * I * m * (-1) ^ n * cexp (n * w) / (n ! : ℂ) := by
  have h := upperIncompleteGammaLog_neg_natCast_add_two_pi_mul_I n w m
  have he : cexp (n * (w + 2 * π * I * m)) = cexp (n * w) := by
    rw [show (n : ℂ) * (w + 2 * π * I * m) = n * w + ((n * m : ℤ) : ℂ) * (2 * π * I) by
        push_cast; ring]
    exact (exp_periodic.int_mul _) _
  rw [expIntegralELog_def, expIntegralELog_def, add_sub_cancel_right,
    show (1 : ℂ) - (n + 1) = -n by ring, he, h]
  ring

/-- **The monodromy of `E_p` over one positive turn**, for every `p`:
`E_p(e^{w + 2πi}) = E_p(e^w) + 2πi e^{pπi} Γ(p)⁻¹ e^{(p−1)w}`. This is DLMF 8.19.18 at `m = 1`, with
its limiting values at `p ∈ ℤ`. -/
theorem expIntegralELog_add_two_pi_I (p w : ℂ) :
    expIntegralELog p (w + 2 * π * I) =
      expIntegralELog p w + 2 * π * I * cexp (p * π * I) / Gamma p * cexp ((p - 1) * w) := by
  have h := exp_mul_upperIncompleteGammaLog_add_pi_mul_I_sub (1 - p) (w + π * I)
  rw [add_sub_cancel_right, sub_sub_cancel, show w + π * I + π * I = w + 2 * π * I by ring] at h
  have h₁ : cexp ((p - 1) * (w + π * I)) * cexp (-(π * I * (1 - p))) =
      cexp ((p - 1) * (w + 2 * π * I)) := by
    rw [← Complex.exp_add]
    ring_nf
  have h₂ : cexp ((p - 1) * (w + π * I)) * cexp (π * I * (1 - p)) = cexp ((p - 1) * w) := by
    rw [← Complex.exp_add]
    ring_nf
  have h₃ : cexp ((p - 1) * (w + π * I)) = -(cexp (p * π * I) * cexp ((p - 1) * w)) := by
    rw [← Complex.exp_add, ← Complex.exp_sub_pi_mul_I]
    ring_nf
  rw [expIntegralELog_def, expIntegralELog_def]
  linear_combination cexp ((p - 1) * (w + π * I)) * h -
    upperIncompleteGammaLog (1 - p) (w + 2 * π * I) * h₁ +
    upperIncompleteGammaLog (1 - p) w * h₂ - 2 * π * I * (Gamma p)⁻¹ * h₃

/-- **The monodromy of `E_p` over one negative turn**, for every `p`:
`E_p(e^{w − 2πi}) = E_p(e^w) − 2πi e^{−pπi} Γ(p)⁻¹ e^{(p−1)w}`. This is DLMF 8.19.18 at `m = −1`,
with its limiting values at `p ∈ ℤ`. -/
theorem expIntegralELog_sub_two_pi_I (p w : ℂ) :
    expIntegralELog p (w - 2 * π * I) =
      expIntegralELog p w - 2 * π * I * cexp (-(p * π * I)) / Gamma p * cexp ((p - 1) * w) := by
  have h := expIntegralELog_add_two_pi_I p (w - 2 * π * I)
  have he : cexp (p * π * I) * cexp ((p - 1) * (w - 2 * π * I)) =
      cexp (-(p * π * I)) * cexp ((p - 1) * w) := by
    rw [← Complex.exp_add, ← Complex.exp_add, show p * π * I + (p - 1) * (w - 2 * π * I) =
      -(p * π * I) + (p - 1) * w + 2 * π * I by ring, Complex.exp_periodic]
  rw [sub_add_cancel] at h
  linear_combination -h - 2 * π * I / Gamma p * he

/-! ### Special values -/

/-- `E₀(z) = e^{−z}/z`, DLMF 8.19.5 at `n = 0`. -/
@[simp]
theorem expIntegralE_zero_left (z : ℂ) : expIntegralE 0 z = cexp (-z) / z := by
  rw [expIntegralE_def, zero_sub, sub_zero, cpow_neg_one, upperIncompleteGamma_one_left,
    inv_mul_eq_div]

/-- `E₁(z) = Γ(0, z)`. -/
theorem expIntegralE_one_left (z : ℂ) : expIntegralE 1 z = upperIncompleteGamma 0 z := by
  rw [expIntegralE_def, sub_self, cpow_zero, one_mul]

/-- `E₁(e^w) = Γ(0, e^w)` on the whole logarithmic plane. -/
theorem expIntegralELog_one_left (w : ℂ) :
    expIntegralELog 1 w = upperIncompleteGammaLog 0 w := by
  rw [expIntegralELog_def, sub_self, zero_mul, Complex.exp_zero, one_mul]

/-- The junk value `E_p(x) = 0` for `Re p ≥ 1` and `x ≤ 0`. In `expIntegralE_ofReal`,
the integrand `t^{−p} e^{−t}` on `(x, ∞)` is not integrable near `t = 0`, so its Bochner integral
is zero. -/
@[simp]
theorem expIntegralE_ofReal_of_nonpos {p : ℂ} {x : ℝ} (hp : 1 ≤ p.re) (hx : x ≤ 0) :
    expIntegralE p x = 0 := by
  rw [expIntegralE_ofReal, integral_undef, mul_zero]
  intro h
  have h0 := IntegrableOn.mono_set h (Ioi_subset_Ioi hx)
  have hs := (integrableOn_cpow_mul_cexp_neg_mul_add_cpow_iff
    (s := -p) 0 one_mem_slitPlane).mp (by simpa using h0)
  simp only [neg_re] at hs
  exact (not_lt_of_ge (neg_le_neg hp)) hs

/-- The junk value `E_p(0) = 0`, for every `p`. DLMF's value `1/(p − 1)` for `Re p > 1` is the
limit of `E_p` as `z` tends to zero along the positive real axis. -/
@[simp]
theorem expIntegralE_zero_right (p : ℂ) : expIntegralE p 0 = 0 := by
  rcases ne_or_eq p 1 with hp | rfl
  -- For `p ≠ 1`, the factor `0^{p−1}` vanishes.
  · rw [expIntegralE_def, zero_cpow (sub_ne_zero.2 hp), zero_mul]
  simpa using expIntegralE_ofReal_of_nonpos (p := 1) (x := 0) (by simp) le_rfl

/-- `E₀(e^w) = e^{−w} e^{−e^w}` on the whole logarithmic plane. -/
@[simp]
theorem expIntegralELog_zero_left (w : ℂ) : expIntegralELog 0 w = cexp (-w) * cexp (-cexp w) := by
  rw [expIntegralELog_def, zero_sub, sub_zero, upperIncompleteGammaLog_one_left, neg_one_mul]

/-! ### The exponential integral `E₁` -/

/-- **DLMF 6.2.1**: `E₁(z) = ∫_z^∞ e^{−t}/t dt`, the integral taken along the horizontal ray
`z + t`, `t > 0`. This holds for every `z`; the integral converges absolutely for
`z ∈ slitPlane`. -/
theorem expIntegralE_one_eq_integral (z : ℂ) :
    expIntegralE 1 z = ∫ t in Ioi (0 : ℝ), cexp (-(z + t)) / (z + t) := by
  rw [expIntegralE_eq_cpow_mul_integral, sub_self, cpow_zero, one_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [cpow_neg_one, inv_mul_eq_div]

/-- **DLMF 6.2.2** (equivalently 2.5.49): `E₁(z) = e^{−z} ∫₀^∞ e^{−t}/(t + z) dt`. This holds for
every `z`; the integral converges absolutely for `z ∈ slitPlane`. -/
theorem expIntegralE_one_eq_exp_neg_mul_integral (z : ℂ) :
    expIntegralE 1 z = cexp (-z) * ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ)) / (t + z) := by
  rw [expIntegralE_one_eq_integral, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [neg_add, Complex.exp_add, add_comm z, mul_div_assoc]

/-- `‖E₁(z)‖ ≤ 1/‖z‖` on the closed right half-plane. At `z = 0` both sides are `0`. -/
theorem norm_expIntegralE_one_le {z : ℂ} (hz : 0 ≤ z.re) : ‖expIntegralE 1 z‖ ≤ ‖z‖⁻¹ := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [expIntegralE_zero_right]
  have hnorm (t : ℝ) (ht : 0 ≤ t) : ‖z‖ ≤ ‖(t : ℂ) + z‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, ofReal_re, ofReal_im,
      zero_add]
    nlinarith
  have hI : ‖∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ)) / (t + z)‖ ≤ ‖z‖⁻¹ := by
    rw [← mul_one ‖z‖⁻¹, ← integral_exp_neg_Ioi_zero, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi 0).const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_div, ← Complex.ofReal_neg, Complex.norm_exp_ofReal, div_eq_mul_inv, mul_comm]
    gcongr
    exact hnorm t (le_of_lt ht)
  rw [expIntegralE_one_eq_exp_neg_mul_integral, norm_mul, Complex.norm_exp, neg_re]
  calc Real.exp (-z.re) * _ ≤ 1 * ‖z‖⁻¹ := by
        gcongr
        exact Real.exp_le_one_iff.2 (neg_nonpos.2 hz)
    _ = ‖z‖⁻¹ := one_mul _

/-- Off the real axis `‖E₁(z)‖ ≤ e^{−Re z}/|Im z|`: in DLMF 6.2.2 every point `t + z` of the ray
is at distance at least `|Im z|` from `0`. -/
theorem norm_expIntegralE_one_le_exp_div_abs_im {z : ℂ} (hz : z.im ≠ 0) :
    ‖expIntegralE 1 z‖ ≤ Real.exp (-z.re) / |z.im| := by
  rw [expIntegralE_one_left]
  simpa [Real.rpow_neg_one, div_eq_mul_inv] using
    norm_upperIncompleteGamma_le_of_im_ne_zero (a := 0) (by simp) hz

/-- On the real axis `E₁(x) = ∫_x^∞ e^{−t}/t dt`, a real integral. The identity also holds at the
junk values of both sides; the integral converges for `x > 0`. -/
theorem expIntegralE_one_ofReal (x : ℝ) :
    expIntegralE 1 x = ((∫ t in Ioi x, Real.exp (-t) / t : ℝ) : ℂ) := by
  rw [expIntegralE_ofReal, sub_self, cpow_zero, one_mul, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [cpow_neg_one, inv_mul_eq_div, Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_neg]

/-- `E₁′(z) = −e^{−z}/z` on `slitPlane`. -/
theorem hasDerivAt_expIntegralE_one {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (expIntegralE 1) (-cexp (-z) / z) z := by
  have h := hasDerivAt_expIntegralE 1 hz
  rwa [sub_self, expIntegralE_zero_left, ← neg_div] at h

/-- `E₁(conj z)` is the conjugate of `E₁(z)`. Off `slitPlane` both sides are junk values. -/
theorem expIntegralE_one_conj (z : ℂ) : expIntegralE 1 (conj z) = conj (expIntegralE 1 z) := by
  simp only [expIntegralE_one_eq_integral, ← integral_conj, map_div₀, ← Complex.exp_conj, map_neg,
    map_add, Complex.conj_ofReal]

/-- `E₁(a (t + b)) → 0` as `t → ∞`, for `Re a ≥ 0` and `a ≠ 0`. -/
theorem tendsto_expIntegralE_one_mul_add {a : ℂ} (ha0 : a ≠ 0) (ha : 0 ≤ a.re) (b : ℂ) :
    Tendsto (fun t : ℝ ↦ expIntegralE 1 (a * (t + b))) atTop (𝓝 0) := by
  have hre (t : ℝ) : (a * (t + b)).re = a.re * t + (a * b).re := by simp [mul_add]
  have him (t : ℝ) : (a * (t + b)).im = a.im * t + (a * b).im := by simp [mul_add]
  rcases ha.eq_or_lt with h0 | hpos
  · -- `Re (a (t + b))` is constant and `|Im (a (t + b))| → ∞`
    have him0 : a.im ≠ 0 := fun h ↦ ha0 (Complex.ext h0.symm h)
    have hlim : Tendsto (fun t : ℝ ↦ |(a * (t + b)).im|) atTop atTop := by
      simp only [him]
      rcases him0.lt_or_gt with h | h
      · exact tendsto_abs_atBot_atTop.comp
          (tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atTop_of_neg h))
      · exact tendsto_abs_atTop_atTop.comp
          (tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop h))
    refine squeeze_zero_norm' ?_ (hlim.const_div_atTop (Real.exp (-(a * b).re)))
    filter_upwards [hlim.eventually_gt_atTop 0] with t ht
    simpa [hre, ← h0] using norm_expIntegralE_one_le_exp_div_abs_im (abs_pos.1 ht)
  · -- `Re (a (t + b)) → ∞`
    have hlim : Tendsto (fun t : ℝ ↦ (a * (t + b)).re) atTop atTop := by
      simp only [hre]
      exact tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hpos)
    refine squeeze_zero_norm' ?_ hlim.inv_tendsto_atTop
    filter_upwards [hlim.eventually_gt_atTop 0] with t ht
    exact (norm_expIntegralE_one_le ht.le).trans
      (inv_anti₀ ht (Complex.re_le_norm _))

/-- `E₁(x) → 0` as `x → +∞` along the real axis. -/
theorem tendsto_expIntegralE_one_atTop :
    Tendsto (fun x : ℝ ↦ expIntegralE 1 x) atTop (𝓝 0) := by
  simpa using tendsto_expIntegralE_one_mul_add one_ne_zero (by simp) 0

end TauCeti
