/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Continuation
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.KummerLaplace
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Integrals
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.LegendreFraction
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Recurrences

/-!
# The generalized exponential integral

This file defines the generalized exponential integral of complex order `p`,
`E_p(z) = z^{p−1} Γ(1 − p, z)` (DLMF 8.19.1), as the principal power times the principal upper
incomplete Gamma function `Complex.upperIncompleteGamma`, together with its continuation
`E_p(e^w)` to the logarithmic plane through `Complex.upperIncompleteGammaLog`. The exponential
integral `E₁ = Γ(0, ·)` is the case `p = 1`.

## Main definitions

* `TauCeti.expIntegralE p z`: `E_p(z) = z^{p−1} Γ(1 − p, z)`. It is holomorphic on `slitPlane`;
  at `z = 0` it takes the value `0` for every `p`, not the limit `1/(p − 1)` of DLMF 8.19.6 for
  `Re p > 1`.
* `TauCeti.expIntegralELog p w`: `E_p(e^w) = e^{(p−1)w} Γ(1 − p, e^w)` on the logarithmic plane,
  entire in `p` and in `w`.

## Main results

* `TauCeti.expIntegralE_eq_cpow_mul_integral`, `TauCeti.expIntegralE_ofReal`: DLMF 8.19.2, the
  integral `z^{p−1} ∫_z^∞ e^{−t} t^{−p} dt` along the horizontal ray from `z`;
* `TauCeti.expIntegralE_eq_integral`: DLMF 8.19.3, `E_p(z) = ∫₁^∞ e^{−zt} t^{−p} dt` for
  `Re z > 0`, and `TauCeti.expIntegralE_eq_exp_neg_mul_kummerLaplace`, its continuation to
  `slitPlane` by rotating the ray;
* `TauCeti.expIntegralE_eq_mul_integral_div_one_add`: DLMF 8.19.4 (equivalently 2.11.5),
  `E_p(z) = z^{p−1} e^{−z} Γ(p)⁻¹ ∫₀^∞ t^{p−1} e^{−zt}/(1 + t) dt` for `Re z > 0`, `Re p > 0`;
* `TauCeti.cpow_one_sub_mul_expIntegralE`: `z^{1−p} E_p(z) = Γ(1 − p, z)` for `z ≠ 0`, the
  identity behind DLMF 8.22.1;
* `TauCeti.expIntegralE_add_one`: the recurrence DLMF 8.19.12, `p E_{p+1}(z) + z E_p(z) = e^{−z}`;
* `TauCeti.hasDerivAt_expIntegralE`, `TauCeti.differentiableOn_expIntegralE`: DLMF 8.19.13,
  `E_p′ = −E_{p−1}` on `slitPlane`, and `TauCeti.differentiable_expIntegralE_left`: `E_p(z)` is
  entire in `p` for `z ∈ slitPlane`;
* `TauCeti.expIntegralELog_log`: `E_p(e^{log z}) = E_p(z)` on `slitPlane`;
* `TauCeti.expIntegralELog_add_two_pi_mul_I`: the monodromy DLMF 8.19.18 for `p ∉ {1, 2, …}`,
  `E_p(e^{w + 2πim}) = 2πi e^{mpπi} Γ(p)⁻¹ (sin(mpπ)/sin(pπ)) e^{(p−1)w} + E_p(e^w)`. At the
  integers `p ≤ 0` the monodromy is trivial; DLMF's quotient `sin(mpπ)/sin(pπ)` is then
  undefined, and in Lean, where division by zero is zero, the first term is `0`;
* `TauCeti.expIntegralELog_natCast_add_one_add_two_pi_mul_I`: its limiting form at the positive
  integers, `E_{n+1}(e^{w + 2πim}) = E_{n+1}(e^w) + 2πim (−1)^{n+1} e^{nw}/n!`, which at `n = 0`
  is the monodromy `E₁(e^{w + 2πim}) = E₁(e^w) − 2πim` of DLMF 6.4.2;
* the special values `E₀(z) = e^{−z}/z`, `E₁(z) = Γ(0, z)` and `E₂(z) = e^{−z} − z E₁(z)`.

* `TauCeti.expIntegralE_one_eq_integral`, `TauCeti.expIntegralE_one_eq_exp_neg_mul_integral`,
  `TauCeti.expIntegralE_one_ofReal`: `E₁(z) = ∫_z^∞ e^{−t}/t dt` along the horizontal ray
  (DLMF 6.2.1), `E₁(z) = e^{−z} ∫₀^∞ e^{−t}/(t + z) dt` (DLMF 6.2.2), and
  `E₁(x) = ∫_x^∞ e^{−t}/t dt` on the real axis.
* `TauCeti.hasDerivAt_expIntegralE_one`, `TauCeti.expIntegralE_one_conj`: `E₁′(z) = −e^{−z}/z` on
  `slitPlane`, and `E₁(conj z)` is the conjugate of `E₁(z)`.
* `TauCeti.tendsto_expIntegralE_one_atTop`: `E₁(x) → 0` as `x → +∞`.

The integral representations of `E₁` hold for every `z`, as identities between Bochner integrals;
for `z` on the closed negative real axis these are junk values.

## References

* NIST *Digital Library of Mathematical Functions*, §8.19, <https://dlmf.nist.gov/8.19>,
  including 8.19.18, <https://dlmf.nist.gov/8.19.E18>, and §2.11(ii), §6.2(i) and §6.4,
  <https://dlmf.nist.gov/6.2>.
* A. Cuyt, V. B. Petersen, B. Verdonk, H. Waadeland and W. B. Jones, *Handbook of Continued
  Fractions for Special Functions*, Springer, 2008, (14.1.1)–(14.1.4).
* F. W. J. Olver, *Asymptotics and Special Functions*, A K Peters, 1997, Ch. 2, Ex. 3.5.

The statements of DLMF 6.2.1 and 6.2.2 follow B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/ExpIntegrals/AnalyticProperties.lean`.
The monodromy theorems for DLMF 8.19.18 are adapted from the same repository, file
`DLMF/IncompleteGamma/ExponentialIntegral/RepresentationsAndContinuation.lean`
(`genExpIntEOnLog_monodromy`, `genExpIntEOnLog_nat_monodromy`), here derived from Tau Ceti's
continuation formulas for `Γ(a, ·)` and from DLMF 8.19.1.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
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

/-! ### Integral representations -/

/-- **DLMF 8.19.2**: `E_p(z) = z^{p−1} ∫_z^∞ e^{−t} t^{−p} dt`, the integral taken along the
horizontal ray `z + t`, `t > 0`. This holds for every `z`; the integral converges absolutely for
`z ∈ slitPlane` (`Complex.integrableOn_upperIncompleteGamma_integrand`). -/
theorem expIntegralE_eq_cpow_mul_integral (p z : ℂ) :
    expIntegralE p z =
      z ^ (p - 1) * ∫ t in Ioi (0 : ℝ), (z + t) ^ (-p) * cexp (-(z + t)) := by
  rw [expIntegralE_def, upperIncompleteGamma_eq_integral, sub_sub_cancel_left]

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
  rw [expIntegralE_eq_exp_neg_mul_kummerLaplace p (mem_slitPlane_iff.2 (Or.inl hz)),
    kummerLaplace_eq_integral_of_re_pos 0 (-p) hz, ← integral_const_mul]
  -- substitute `t = 1 + s`, which maps `(0, ∞)` onto `(1, ∞)`
  have hshift := (measurePreserving_add_left volume (1 : ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft (1 : ℝ)).measurableEmbedding
    (fun t : ℝ => cexp (-(z * t)) * (t : ℂ) ^ (-p)) (Ioi 1)
  rw [preimage_const_add_Ioi, sub_self] at hshift
  rw [← hshift]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  rw [pow_zero, mul_one, ofReal_add, ofReal_one, show -(z * (1 + s)) = -z + -z * s by ring,
    Complex.exp_add]
  ring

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

/-- `z^{1−p} E_p(z) = Γ(1 − p, z)` for `z ≠ 0`. This is the identity behind the terminant
DLMF 8.22.1, `F_p(z) = Γ(p)/(2π) E_p(z) = Γ(p)/(2π) z^{p−1} Γ(1 − p, z)`. -/
theorem cpow_one_sub_mul_expIntegralE (p : ℂ) {z : ℂ} (hz : z ≠ 0) :
    z ^ (1 - p) * expIntegralE p z = upperIncompleteGamma (1 - p) z := by
  rw [expIntegralE_def, ← mul_assoc, ← cpow_add _ _ hz, sub_add_sub_cancel', sub_self, cpow_zero,
    one_mul]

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

/-- **The monodromy of the generalized exponential integral** (DLMF 8.19.18): for
`p ∉ {1, 2, …}`, every `w` and every integer `m`,
`E_p(e^{w + 2πim}) = 2πi e^{mpπi} Γ(p)⁻¹ (sin(mpπ)/sin(pπ)) e^{(p−1)w} + E_p(e^w)`, on the
logarithmic plane. At the integers `p ≤ 0` the monodromy is trivial: there DLMF's quotient
`sin(mpπ)/sin(pπ)` is undefined, while in Lean it is `0/0 = 0` (division by zero is zero), so
the first term vanishes and the formula reads `E_p(e^{w + 2πim}) = E_p(e^w)`. The positive
integers are `TauCeti.expIntegralELog_natCast_add_one_add_two_pi_mul_I`. -/
theorem expIntegralELog_add_two_pi_mul_I {p : ℂ} (hp : ∀ n : ℕ, p ≠ n + 1) (w : ℂ) (m : ℤ) :
    expIntegralELog p (w + 2 * π * I * m) =
      2 * π * I * cexp (m * p * π * I) / Gamma p *
          (sin (m * p * π) / sin (p * π)) * cexp ((p - 1) * w) +
        expIntegralELog p w := by
  have ha (n : ℕ) : 1 - p ≠ -n := fun h => hp n (by linear_combination -h)
  -- the phase `e^{2πim(p−1)}` of the prefactor is `e^{2πimp}`, and it cancels the phase
  -- `e^{2πim(1−p)}` of `Γ(1 − p, ·)` (DLMF 8.2.9)
  have hq : cexp ((p - 1) * (2 * π * I * m)) = cexp (2 * π * I * m * p) := by
    rw [show (p - 1) * (2 * π * I * m) = 2 * π * I * m * p + ((-m : ℤ) : ℂ) * (2 * π * I) by
      push_cast; ring]
    exact exp_periodic.int_mul (-m) _
  have hq' : cexp ((p - 1) * (2 * π * I * m)) * cexp (2 * π * I * m * (1 - p)) = 1 := by
    rw [← exp_add, show (p - 1) * (2 * π * I * m) + 2 * π * I * m * (1 - p) = 0 by ring,
      exp_zero]
  -- `e^{2πimp} − 1 = 2i e^{mpπi} sin(mpπ)`, by `two_sin`
  have hsin : cexp (2 * π * I * m * p) - 1 = 2 * I * cexp (m * p * π * I) * sin (m * p * π) := by
    have hX : cexp (2 * π * I * m * p) = cexp (m * p * π * I) * cexp (m * p * π * I) := by
      rw [← exp_add]
      ring_nf
    have hXY : cexp (m * p * π * I) * cexp (-(m * p * π) * I) = 1 := by
      rw [← exp_add, neg_mul, add_neg_cancel, exp_zero]
    linear_combination hX - I * cexp (m * p * π * I) * two_sin (m * p * π) + hXY +
      cexp (m * p * π * I) * (cexp (m * p * π * I) - cexp (-(m * p * π) * I)) * I_sq
  -- the reflection formula `Γ(1 − p) sin(pπ) = π/Γ(p)`
  have hrefl : Gamma (1 - p) * sin (p * π) = π / Gamma p := by
    have h := Gamma_mul_sin_pi_mul ha
    rwa [sub_sub_cancel, mul_one_sub, sin_pi_sub, mul_comm (π : ℂ)] at h
  -- `sin(mpπ) = 0` whenever `sin(pπ) = 0`, since then `p` is an integer
  have hss : sin (m * p * π) * (sin (p * π) * (sin (p * π))⁻¹) = sin (m * p * π) := by
    rcases eq_or_ne (sin (p * π)) 0 with h | h
    · obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp h
      rw [mul_assoc (m : ℂ) p, hk, ← mul_assoc (m : ℂ), ← Int.cast_mul, sin_int_mul_pi,
        zero_mul]
    · rw [mul_inv_cancel₀ h, mul_one]
  rw [expIntegralELog_def, expIntegralELog_def, upperIncompleteGammaLog_add_two_pi_mul_I ha w m,
    mul_add (p - 1) w, exp_add]
  set X := cexp (m * p * π * I)
  set E := cexp ((p - 1) * w)
  set F := upperIncompleteGammaLog (1 - p) w
  set G := Gamma (1 - p)
  set S := sin (p * π)
  linear_combination (E * F - E * G) * hq' + E * G * hq + E * G * hsin -
    2 * I * X * E * G * hss + 2 * I * X * sin (m * p * π) * E * S⁻¹ * hrefl

/-- **The monodromy of `E_{n+1}`** (the limiting form of DLMF 8.19.18 at the positive integers):
`E_{n+1}(e^{w + 2πim}) = E_{n+1}(e^w) + 2πim (−1)^{n+1} e^{nw}/n!` for every `n : ℕ`, every `w`
and every integer `m`. At `n = 0` it is the monodromy `E₁(e^{w + 2πim}) = E₁(e^w) − 2πim` of
DLMF 6.4.2. -/
theorem expIntegralELog_natCast_add_one_add_two_pi_mul_I (n : ℕ) (w : ℂ) (m : ℤ) :
    expIntegralELog (n + 1) (w + 2 * π * I * m) =
      expIntegralELog (n + 1) w + 2 * π * I * m * (-1) ^ (n + 1) * cexp (n * w) / (n ! : ℂ) := by
  have he : cexp (n * (w + 2 * π * I * m)) = cexp (n * w) := by
    rw [show (n : ℂ) * (w + 2 * π * I * m) = n * w + ((n * m : ℤ) : ℂ) * (2 * π * I) by
      push_cast; ring]
    exact exp_periodic.int_mul _ _
  rw [expIntegralELog_def, expIntegralELog_def, add_sub_cancel_right, sub_add_cancel_right,
    upperIncompleteGammaLog_neg_natCast_add_two_pi_mul_I, he]
  ring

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

/-- The junk value `E_p(0) = 0`, for every `p`. DLMF's value `1/(p − 1)` for `Re p > 1` is the
limit of `E_p` at `0`, not its value there. -/
@[simp]
theorem expIntegralE_zero_right (p : ℂ) : expIntegralE p 0 = 0 := by
  rcases ne_or_eq p 1 with hp | rfl
  -- For `p ≠ 1`, the factor `0^{p−1}` vanishes.
  · rw [expIntegralE_def, zero_cpow (sub_ne_zero.2 hp), zero_mul]
  -- For `p = 1`, the ray integral defining `Γ(0, 0)` diverges, so its Bochner integral is zero.
  rw [expIntegralE_one_left, upperIncompleteGamma_def, integral_undef, mul_zero]
  -- `t⁻¹ e^{−t} ≥ e^{−1} t⁻¹` on `(0, 1]`, and `t⁻¹` is not integrable there
  intro h
  refine (intervalIntegrable_inv_iff (a := (0 : ℝ)) (b := 1)).not.2 (by simp) ?_
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine ((h.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)).norm.const_mul
    (Real.exp 1)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ⟨ht0, ht1⟩
  have hexp : 1 ≤ Real.exp 1 * Real.exp (-t) := by
    rw [← Real.exp_add]
    exact Real.one_le_exp (by linarith)
  simp only [zero_add, zero_sub, cpow_neg_one, norm_mul, norm_inv, norm_real, norm_exp, neg_re,
    ofReal_re, Real.norm_of_nonneg ht0.le]
  nlinarith [inv_nonneg.2 ht0.le]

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

/-- `E₁(x) → 0` as `x → +∞` along the real axis. -/
theorem tendsto_expIntegralE_one_atTop :
    Tendsto (fun x : ℝ ↦ expIntegralE 1 x) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ Real.tendsto_exp_neg_atTop_nhds_zero
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [expIntegralE_one_ofReal, Complex.norm_real, ← integral_exp_neg_Ioi x]
  refine norm_integral_le_of_norm_le (integrableOn_exp_neg_Ioi x) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : 1 ≤ t := hx.trans (le_of_lt ht)
  rw [norm_div, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by linarith)]
  exact div_le_self (Real.exp_pos _).le ht1

end TauCeti
