/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Scorer.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Values
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.Exp.PowerDecay

/-!
# Bleistein's identity for the Airy-type ray integral

For `x > 0`, `ζ : ℂ` and an amplitude `φ`, `TauCeti.airyRayIntegral x ζ φ` is the integral
`J(φ) = ∫ exp(x (t³/3 − ζ t)) φ(t) dt` along the contour of `Ai`, from `∞ e^{−πi/3}` through `0`
to `∞ e^{πi/3}`, written as two rays. The phase `t³/3 − ζ t` has the two saddle points `±√ζ`,
which coalesce as `ζ → 0`; this is the model integral of the uniform Airy-type expansion of
integrals with two coalescing saddle points (Chester, Friedman and Ursell; Bleistein).

Its values at `1` and at `t` are Airy functions, by scaling `t = x^{−1/3} s` in the ray integral
of `Ai` (`TauCeti.airyAi_eq_ray_integral`):
`J(1) = 2πi x^{−1/3} Ai(x^{2/3} ζ)` and `J(t) = −2πi x^{−2/3} Ai′(x^{2/3} ζ)`. Since `x (t² − ζ)`
is the derivative of the phase, an integration by parts on each ray gives
`J((t² − ζ) ψ) = −x⁻¹ J(ψ′)`, the boundary terms at the common vertex `0` cancelling between the
two rays. So if `φ_m = a_m + b_m t + (t² − ζ) ψ_m` (Bleistein's division,
`TauCeti.exists_bleistein_division`) and `φ_{m+1} = −ψ_m′` on an open set containing the contour,
with each `ψ_m` holomorphic there and each `φ_m` polynomially bounded on the two rays, then for
every `n` (see `TauCeti.airyRayIntegral_eq_bleistein` for the exact hypotheses)

`J(φ₀) = 2πi (x^{−1/3} Ai ∑_{m<n} a_m x^{−m} − x^{−2/3} Ai′ ∑_{m<n} b_m x^{−m}) + x^{−n} J(φ_n)`,

the Airy functions being taken at `x^{2/3} ζ`. This exact identity reduces the uniform expansion
to a bound on the last term.

## Main results

* `TauCeti.airyRayIntegral`: the integral `J(φ)`.
* `TauCeti.airyRayIntegral_zero`, `TauCeti.airyRayIntegral_const_mul`,
  `TauCeti.airyRayIntegral_congr`, `TauCeti.airyRayIntegral_add`, `TauCeti.airyRayIntegral_sub`:
  `J(0) = 0`, `J` is homogeneous in the amplitude and depends only on its values on the two
  rays; for `x > 0` it is additive on amplitudes continuous on a set containing the two rays and
  polynomially bounded on them.
* `TauCeti.airyRayIntegral_one`, `TauCeti.airyRayIntegral_id`: `J(1)` and `J(t)`.
* `TauCeti.airyRayIntegral_eq_bleistein`: Bleistein's identity after `n` divisions.
* `TauCeti.airyRayIntegral_sq`: `J(t²) = ζ J(1)`.

## References

* R. Wong, *Asymptotic Approximations of Integrals*, Academic Press, Boston, 1989 (SIAM Classics
  reprint 2001), Chapter VII, §4, (4.21)–(4.31), pp. 369–370.
* N. Bleistein, Uniform asymptotic expansions of integrals with many nearby stationary points
  and algebraic singularities, *J. Math. Mech.* 17 (1967), 533–559.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace TauCeti

/-- The Airy-type contour integral `∫ exp(x (t³/3 − ζ t)) φ(t) dt` along the contour of `Ai`,
from `∞ e^{−πi/3}` through `0` to `∞ e^{πi/3}`, written as two rays `t = r e^{±πi/3}`,
`r > 0`. -/
def airyRayIntegral (x : ℝ) (ζ : ℂ) (φ : ℂ → ℂ) : ℂ :=
  ∫ r in Ioi (0 : ℝ),
    (cexp (π * I / 3) * cexp (x * ((r * cexp (π * I / 3)) ^ 3 / 3 - ζ * (r * cexp (π * I / 3)))) *
        φ (r * cexp (π * I / 3)) -
      cexp (-(π * I / 3)) *
        cexp (x * ((r * cexp (-(π * I / 3))) ^ 3 / 3 - ζ * (r * cexp (-(π * I / 3))))) *
        φ (r * cexp (-(π * I / 3))))

/-- The defining integral of `TauCeti.airyRayIntegral`. -/
theorem airyRayIntegral_def (x : ℝ) (ζ : ℂ) (φ : ℂ → ℂ) :
    airyRayIntegral x ζ φ =
      ∫ r in Ioi (0 : ℝ),
        (cexp (π * I / 3) *
            cexp (x * ((r * cexp (π * I / 3)) ^ 3 / 3 - ζ * (r * cexp (π * I / 3)))) *
            φ (r * cexp (π * I / 3)) -
          cexp (-(π * I / 3)) *
            cexp (x * ((r * cexp (-(π * I / 3))) ^ 3 / 3 - ζ * (r * cexp (-(π * I / 3))))) *
            φ (r * cexp (-(π * I / 3)))) :=
  (rfl)

/-! ### One ray -/

/-- The kernel `exp(x (t³/3 − ζ t))` at `t = r c`. -/
private def rayKernel (x : ℝ) (ζ c : ℂ) (r : ℝ) : ℂ :=
  cexp (x * ((r * c) ^ 3 / 3 - ζ * (r * c)))

/-- The integrand of `TauCeti.airyRayIntegral` along the ray through `c`. -/
private def rayIntegrand (x : ℝ) (ζ c : ℂ) (φ : ℂ → ℂ) (r : ℝ) : ℂ :=
  c * rayKernel x ζ c r * φ (r * c)

/-- The integral along the ray through `c`. -/
private def rayIntegral (x : ℝ) (ζ c : ℂ) (φ : ℂ → ℂ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), rayIntegrand x ζ c φ r

/-- `J(φ)` is the integral of the difference of the two ray integrands. -/
private theorem airyRayIntegral_eq_integral_rayIntegrand (x : ℝ) (ζ : ℂ) (φ : ℂ → ℂ) :
    airyRayIntegral x ζ φ = ∫ r in Ioi (0 : ℝ),
      (rayIntegrand x ζ (cexp (π * I / 3)) φ r - rayIntegrand x ζ (cexp (-(π * I / 3))) φ r) := by
  simp only [airyRayIntegral_def, rayIntegrand, rayKernel]

/-- A cube root of `−1` has norm `1`. -/
private theorem norm_eq_one_of_pow_three_eq_neg_one {c : ℂ} (hc : c ^ 3 = -1) : ‖c‖ = 1 :=
  norm_eq_one_of_pow_eq_one (n := 6) (by rw [show 6 = 3 * 2 from rfl, pow_mul, hc]; norm_num)
    (by norm_num)

/-- On the ray through a cube root `c` of `−1`, `‖r c‖ = r`. -/
private theorem norm_ofReal_mul_of_pow_three_eq_neg_one {c : ℂ} (hc : c ^ 3 = -1) {r : ℝ}
    (hr : 0 ≤ r) : ‖(r : ℂ) * c‖ = r := by
  rw [norm_mul, norm_eq_one_of_pow_three_eq_neg_one hc, mul_one, Complex.norm_of_nonneg hr]

/-- On the ray through a cube root `c` of `−1`, `‖(r c)ⁿ‖ ≤ 1 · (1 + r)ⁿ`. -/
private theorem norm_ofReal_mul_pow_le {c : ℂ} (hc : c ^ 3 = -1) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    ‖((r : ℂ) * c) ^ n‖ ≤ 1 * (1 + r) ^ (n : ℝ) := by
  rw [norm_pow, norm_ofReal_mul_of_pow_three_eq_neg_one hc hr, one_mul, Real.rpow_natCast]
  exact pow_le_pow_left₀ hr (by linarith) n

/-- On a ray `t = r c` with `c³ = −1`, `|exp(x (t³/3 − ζ t))| ≤ exp(x |ζ| r − x r³/3)`. -/
private theorem norm_rayKernel_le {c : ℂ} (hc : c ^ 3 = -1) {x : ℝ} (hx : 0 ≤ x) (ζ : ℂ)
    {r : ℝ} (hr : 0 ≤ r) :
    ‖rayKernel x ζ c r‖ ≤ Real.exp (x * ‖ζ‖ * r - x / 3 * r ^ 3) := by
  have hcube : ((r : ℂ) * c) ^ 3 = -((r ^ 3 : ℝ) : ℂ) := by
    rw [mul_pow, hc]
    push_cast
    ring
  have hexp : (x : ℂ) * (((r : ℂ) * c) ^ 3 / 3 - ζ * (r * c)) =
      ((-(x / 3 * r ^ 3) : ℝ) : ℂ) + ((x * r : ℝ) : ℂ) * -(ζ * c) := by
    rw [hcube]
    push_cast
    ring
  have hre : (-(ζ * c)).re ≤ ‖ζ‖ := by
    calc (-(ζ * c)).re ≤ ‖-(ζ * c)‖ := re_le_norm _
      _ = ‖ζ‖ := by rw [norm_neg, norm_mul, norm_eq_one_of_pow_three_eq_neg_one hc, mul_one]
  rw [rayKernel, norm_exp, hexp, add_re, ofReal_re, re_ofReal_mul]
  gcongr
  nlinarith [mul_nonneg hx hr]

/-- A polynomially bounded factor times the kernel is bounded by `C exp(α r − x r³/3)`. -/
private theorem norm_rayKernel_mul_le {c : ℂ} (hc : c ^ 3 = -1) {x : ℝ} (hx : 0 ≤ x) (ζ : ℂ)
    {r : ℝ} (hr : 0 ≤ r) {χ : ℂ} {C k : ℝ} (hχ : ‖χ‖ ≤ C * (1 + r) ^ k) :
    ‖rayKernel x ζ c r * χ‖ ≤ C * Real.exp ((x * ‖ζ‖ + max k 0) * r - x / 3 * r ^ 3) := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg χ).trans hχ) (by positivity)
  rw [norm_mul]
  calc ‖rayKernel x ζ c r‖ * ‖χ‖
      ≤ Real.exp (x * ‖ζ‖ * r - x / 3 * r ^ 3) * (C * Real.exp (max k 0 * r)) :=
        mul_le_mul (norm_rayKernel_le hc hx ζ hr)
          (hχ.trans (mul_le_mul_of_nonneg_left (Real.one_add_rpow_le_exp hr k) hC))
          (norm_nonneg _) (by positivity)
    _ = C * Real.exp ((x * ‖ζ‖ + max k 0) * r - x / 3 * r ^ 3) := by
        rw [mul_left_comm, ← Real.exp_add]
        ring_nf

/-- A polynomially bounded function times the kernel tends to `0` along the ray. -/
private theorem tendsto_rayKernel_mul {c : ℂ} (hc : c ^ 3 = -1) {x : ℝ} (hx : 0 < x) (ζ : ℂ)
    {χ : ℝ → ℂ} {C k : ℝ} (hχ : ∀ r : ℝ, 0 ≤ r → ‖χ r‖ ≤ C * (1 + r) ^ k) :
    Tendsto (fun r => rayKernel x ζ c r * χ r) atTop (𝓝 0) := by
  -- the majorant `C exp(α r − x r³/3)` is `C` times the norm of a kernel of
  -- `TauCeti.tendsto_cpow_mul_cexp_mul_sub_mul_rpow_atTop`
  have hlim := ((tendsto_cpow_mul_cexp_mul_sub_mul_rpow_atTop (p := 3) (q := 0) (by norm_num)
    (by positivity : 0 < x / 3) ((x * ‖ζ‖ + max k 0 : ℝ) : ℂ)).norm.const_mul C)
  rw [norm_zero, mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [norm_cpow_mul_cexp_mul_sub_mul_rpow hr, ofReal_re, Real.rpow_zero, one_mul, Real.rpow_ofNat]
  exact norm_rayKernel_mul_le hc hx.le ζ hr.le (hχ r hr.le)

/-- The ray integrand of an amplitude continuous and polynomially bounded on the ray is
integrable. -/
private theorem integrableOn_rayIntegrand {c : ℂ} (hc : c ^ 3 = -1) {x : ℝ} (hx : 0 < x)
    (ζ : ℂ) {φ : ℂ → ℂ} (hφc : ContinuousOn (fun r : ℝ => φ (r * c)) (Ioi 0)) {C k : ℝ}
    (hφ : ∀ r : ℝ, 0 ≤ r → ‖φ (r * c)‖ ≤ C * (1 + r) ^ k) :
    IntegrableOn (rayIntegrand x ζ c φ) (Ioi 0) := by
  refine ((integrableOn_rpow_mul_exp_mul_sub_mul_rpow (p := 3) (q := 0) (by norm_num)
    (by norm_num) (by positivity : 0 < x / 3) (x * ‖ζ‖ + max k 0)).const_mul C).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (Continuous.continuousOn (by unfold rayKernel; fun_prop)).mul hφc
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    rw [rayIntegrand, mul_assoc, norm_mul, norm_eq_one_of_pow_three_eq_neg_one hc, one_mul,
      Real.rpow_zero, one_mul, Real.rpow_ofNat]
    exact norm_rayKernel_mul_le hc hx.le ζ hr.le (hφ r hr.le)

/-- The ray moments: for `x = y³` with `y > 0`, substituting `r = s / y`,
`∫₀^∞ c exp(x ((r c)³/3 − ζ r c)) (r c)ⁿ dr = cⁿ⁺¹ y^{−(n+1)} π Hi⁽ⁿ⁾(−c y² ζ)`. -/
private theorem rayIntegral_pow {c : ℂ} (hc : c ^ 3 = -1) {y : ℝ} (hy : 0 < y) (ζ : ℂ)
    (n : ℕ) :
    rayIntegral (y ^ 3) ζ c (· ^ n) =
      c ^ (n + 1) / (y : ℂ) ^ (n + 1) * (π * deriv^[n] scorerHi (-c * ((y : ℂ) ^ 2 * ζ))) := by
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsub := integral_comp_mul_left_Ioi (rayIntegrand (y ^ 3) ζ c (· ^ n)) 0 (inv_pos.2 hy)
  rw [mul_zero, inv_inv] at hsub
  have hpt : ∀ s : ℝ, rayIntegrand (y ^ 3) ζ c (· ^ n) (y⁻¹ * s) = c ^ (n + 1) / (y : ℂ) ^ n *
      ((s : ℂ) ^ n * cexp (-(s : ℂ) ^ 3 / 3 + -c * ((y : ℂ) ^ 2 * ζ) * s)) := by
    intro s
    have hexp : ((y ^ 3 : ℝ) : ℂ) *
        ((((y⁻¹ * s : ℝ) : ℂ) * c) ^ 3 / 3 - ζ * (((y⁻¹ * s : ℝ) : ℂ) * c)) =
        -(s : ℂ) ^ 3 / 3 + -c * ((y : ℂ) ^ 2 * ζ) * s := by
      push_cast
      field_simp
      linear_combination (s : ℂ) ^ 3 * hc
    rw [rayIntegrand, rayKernel, hexp]
    push_cast
    rw [mul_pow, mul_pow, inv_pow]
    field_simp
    ring
  have hint : ∫ s in Ioi (0 : ℝ), rayIntegrand (y ^ 3) ζ c (· ^ n) (y⁻¹ * s) =
      c ^ (n + 1) / (y : ℂ) ^ n * (π * deriv^[n] scorerHi (-c * ((y : ℂ) ^ 2 * ζ))) := by
    simp_rw [hpt]
    rw [integral_const_mul, Nat.iterate_deriv_scorerHi, mul_inv_cancel_left₀ hπ]
  have h := hsub.symm.trans hint
  rw [real_smul] at h
  calc rayIntegral (y ^ 3) ζ c (· ^ n)
      = (y : ℂ)⁻¹ * ((y : ℂ) * ∫ r in Ioi (0 : ℝ), rayIntegrand (y ^ 3) ζ c (· ^ n) r) := by
        rw [inv_mul_cancel_left₀ hy', rayIntegral]
    _ = _ := by
        rw [h]
        field_simp
        ring

/-- The ray integrand of `tⁿ` is integrable. -/
private theorem integrableOn_rayIntegrand_pow {c : ℂ} (hc : c ^ 3 = -1) {x : ℝ} (hx : 0 < x)
    (ζ : ℂ) (n : ℕ) : IntegrableOn (rayIntegrand x ζ c (· ^ n)) (Ioi 0) :=
  integrableOn_rayIntegrand hc hx ζ (Continuous.continuousOn (by fun_prop)) (C := 1) (k := n)
    fun _ hr => norm_ofReal_mul_pow_le hc hr n

/-- The ray integrand of an amplitude continuous on a set containing the ray and polynomially
bounded on it is integrable. -/
private theorem integrableOn_rayIntegrand_of_continuousOn {c : ℂ} (hc : c ^ 3 = -1) {x : ℝ}
    (hx : 0 < x) (ζ : ℂ) {U : Set ℂ} (hray : ∀ r : ℝ, 0 ≤ r → (r : ℂ) * c ∈ U) {φ : ℂ → ℂ}
    (hφU : ContinuousOn φ U) {C k : ℝ} (hφ : ∀ r : ℝ, 0 ≤ r → ‖φ (r * c)‖ ≤ C * (1 + r) ^ k) :
    IntegrableOn (rayIntegrand x ζ c φ) (Ioi 0) :=
  integrableOn_rayIntegrand hc hx ζ
    (hφU.comp (by fun_prop) fun r (hr : 0 < r) => hray r hr.le) hφ

/-- With both ray integrands integrable, `J(φ)` is the difference of the two ray integrals. -/
private theorem airyRayIntegral_eq_sub {x : ℝ} {ζ : ℂ} {φ : ℂ → ℂ}
    (hp : IntegrableOn (rayIntegrand x ζ (cexp (π * I / 3)) φ) (Ioi 0))
    (hm : IntegrableOn (rayIntegrand x ζ (cexp (-(π * I / 3))) φ) (Ioi 0)) :
    airyRayIntegral x ζ φ =
      rayIntegral x ζ (cexp (π * I / 3)) φ - rayIntegral x ζ (cexp (-(π * I / 3))) φ := by
  rw [airyRayIntegral_eq_integral_rayIntegrand, integral_sub hp hm, rayIntegral, rayIntegral]

/-- The integrand of `TauCeti.airyRayIntegral` of an amplitude continuous on a set containing the
two rays and polynomially bounded on them is integrable. -/
private theorem integrableOn_sub_rayIntegrand {x : ℝ} (hx : 0 < x) (ζ : ℂ) {U : Set ℂ}
    (hrays : ∀ r : ℝ, 0 ≤ r → (r : ℂ) * cexp (π * I / 3) ∈ U ∧ (r : ℂ) * cexp (-(π * I / 3)) ∈ U)
    {φ : ℂ → ℂ} (hφU : ContinuousOn φ U)
    (hφ : ∃ C k : ℝ, ∀ r : ℝ, 0 ≤ r → ‖φ (r * cexp (π * I / 3))‖ ≤ C * (1 + r) ^ k ∧
      ‖φ (r * cexp (-(π * I / 3)))‖ ≤ C * (1 + r) ^ k) :
    IntegrableOn (fun r => rayIntegrand x ζ (cexp (π * I / 3)) φ r -
      rayIntegrand x ζ (cexp (-(π * I / 3))) φ r) (Ioi 0) := by
  obtain ⟨C, k, hφ⟩ := hφ
  exact (integrableOn_rayIntegrand_of_continuousOn exp_pi_mul_I_div_three_pow_three hx ζ
    (fun r hr => (hrays r hr).1) hφU fun r hr => (hφ r hr).1).sub
    (integrableOn_rayIntegrand_of_continuousOn exp_neg_pi_mul_I_div_three_pow_three hx ζ
      (fun r hr => (hrays r hr).2) hφU fun r hr => (hφ r hr).2)

/-! ### Linearity in the amplitude -/

/-- `J(w φ) = w J(φ)`. -/
theorem airyRayIntegral_const_mul (x : ℝ) (ζ w : ℂ) (φ : ℂ → ℂ) :
    airyRayIntegral x ζ (fun t => w * φ t) = w * airyRayIntegral x ζ φ := by
  rw [airyRayIntegral_def, airyRayIntegral_def, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun r => by ring)

/-- `J(0) = 0`. -/
@[simp]
theorem airyRayIntegral_zero (x : ℝ) (ζ : ℂ) : airyRayIntegral x ζ (fun _ => 0) = 0 := by
  simp [airyRayIntegral_def]

/-- `J(φ)` depends only on the values of `φ` on the two open rays `r e^{±πi/3}`, `r > 0`. -/
theorem airyRayIntegral_congr (x : ℝ) (ζ : ℂ) {φ φ' : ℂ → ℂ}
    (h : ∀ r : ℝ, 0 < r → φ (r * cexp (π * I / 3)) = φ' (r * cexp (π * I / 3)) ∧
      φ (r * cexp (-(π * I / 3))) = φ' (r * cexp (-(π * I / 3)))) :
    airyRayIntegral x ζ φ = airyRayIntegral x ζ φ' := by
  rw [airyRayIntegral_def, airyRayIntegral_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun r hr => by rw [(h r hr).1, (h r hr).2]

/-- `J(φ₁ + φ₂) = J(φ₁) + J(φ₂)` for amplitudes continuous on a set containing the two rays and
polynomially bounded on them. -/
theorem airyRayIntegral_add {x : ℝ} (hx : 0 < x) (ζ : ℂ) {U : Set ℂ}
    (hrays : ∀ r : ℝ, 0 ≤ r → (r : ℂ) * cexp (π * I / 3) ∈ U ∧ (r : ℂ) * cexp (-(π * I / 3)) ∈ U)
    {φ₁ φ₂ : ℂ → ℂ} (hφ₁U : ContinuousOn φ₁ U) (hφ₂U : ContinuousOn φ₂ U)
    (hφ₁ : ∃ C k : ℝ, ∀ r : ℝ, 0 ≤ r → ‖φ₁ (r * cexp (π * I / 3))‖ ≤ C * (1 + r) ^ k ∧
      ‖φ₁ (r * cexp (-(π * I / 3)))‖ ≤ C * (1 + r) ^ k)
    (hφ₂ : ∃ C k : ℝ, ∀ r : ℝ, 0 ≤ r → ‖φ₂ (r * cexp (π * I / 3))‖ ≤ C * (1 + r) ^ k ∧
      ‖φ₂ (r * cexp (-(π * I / 3)))‖ ≤ C * (1 + r) ^ k) :
    airyRayIntegral x ζ (φ₁ + φ₂) = airyRayIntegral x ζ φ₁ + airyRayIntegral x ζ φ₂ := by
  simp only [airyRayIntegral_eq_integral_rayIntegrand]
  rw [← integral_add (integrableOn_sub_rayIntegrand hx ζ hrays hφ₁U hφ₁)
    (integrableOn_sub_rayIntegrand hx ζ hrays hφ₂U hφ₂)]
  exact integral_congr_ae (ae_of_all _ fun r => by
    simp only [rayIntegrand, Pi.add_apply]
    ring)

/-- `J(φ₁ − φ₂) = J(φ₁) − J(φ₂)` for amplitudes continuous on a set containing the two rays and
polynomially bounded on them. -/
theorem airyRayIntegral_sub {x : ℝ} (hx : 0 < x) (ζ : ℂ) {U : Set ℂ}
    (hrays : ∀ r : ℝ, 0 ≤ r → (r : ℂ) * cexp (π * I / 3) ∈ U ∧ (r : ℂ) * cexp (-(π * I / 3)) ∈ U)
    {φ₁ φ₂ : ℂ → ℂ} (hφ₁U : ContinuousOn φ₁ U) (hφ₂U : ContinuousOn φ₂ U)
    (hφ₁ : ∃ C k : ℝ, ∀ r : ℝ, 0 ≤ r → ‖φ₁ (r * cexp (π * I / 3))‖ ≤ C * (1 + r) ^ k ∧
      ‖φ₁ (r * cexp (-(π * I / 3)))‖ ≤ C * (1 + r) ^ k)
    (hφ₂ : ∃ C k : ℝ, ∀ r : ℝ, 0 ≤ r → ‖φ₂ (r * cexp (π * I / 3))‖ ≤ C * (1 + r) ^ k ∧
      ‖φ₂ (r * cexp (-(π * I / 3)))‖ ≤ C * (1 + r) ^ k) :
    airyRayIntegral x ζ (φ₁ - φ₂) = airyRayIntegral x ζ φ₁ - airyRayIntegral x ζ φ₂ := by
  simp only [airyRayIntegral_eq_integral_rayIntegrand]
  rw [← integral_sub (integrableOn_sub_rayIntegrand hx ζ hrays hφ₁U hφ₁)
    (integrableOn_sub_rayIntegrand hx ζ hrays hφ₂U hφ₂)]
  exact integral_congr_ae (ae_of_all _ fun r => by
    simp only [rayIntegrand, Pi.sub_apply]
    ring)

/-! ### The values `J(1)` and `J(t)` -/

/-- The moment `J(tⁿ)` as the difference of the two ray integrals. -/
private theorem airyRayIntegral_pow_eq_sub {x : ℝ} (hx : 0 < x) (ζ : ℂ) (n : ℕ) :
    airyRayIntegral x ζ (· ^ n) = rayIntegral x ζ (cexp (π * I / 3)) (· ^ n) -
      rayIntegral x ζ (cexp (-(π * I / 3))) (· ^ n) :=
  airyRayIntegral_eq_sub (integrableOn_rayIntegrand_pow exp_pi_mul_I_div_three_pow_three hx ζ n)
    (integrableOn_rayIntegrand_pow exp_neg_pi_mul_I_div_three_pow_three hx ζ n)

/-- Real cube roots: `x = y³` with `y = x^{1/3} > 0`, and the powers of `x` in the Airy
identities in terms of `y`. -/
private theorem exists_cube_root {x : ℝ} (hx : 0 < x) :
    ∃ y : ℝ, 0 < y ∧ x = y ^ 3 ∧ x ^ (-(1 / 3 : ℝ)) = y⁻¹ ∧ x ^ (2 / 3 : ℝ) = y ^ 2 ∧
      x ^ (-(2 / 3 : ℝ)) = (y ^ 2)⁻¹ := by
  refine ⟨x ^ (1 / 3 : ℝ), by positivity, ?_, Real.rpow_neg hx.le _, ?_, ?_⟩
  · rw [← Real.rpow_mul_natCast hx.le]
    norm_num
  · rw [← Real.rpow_mul_natCast hx.le]
    norm_num
  · rw [Real.rpow_neg hx.le, ← Real.rpow_mul_natCast hx.le]
    norm_num

/-- The moments `J(tⁿ)` through `Hi⁽ⁿ⁾` at the rotations `w e^{∓2πi/3}` of `w = y² ζ`, for
`x = y³` with `y > 0`: the form in which the rotation formulas for `Ai` and `Ai′` are stated. -/
private theorem airyRayIntegral_pow_eq_rotations {y : ℝ} (hy : 0 < y) (ζ : ℂ) (n : ℕ) :
    airyRayIntegral (y ^ 3) ζ (· ^ n) = π / (y : ℂ) ^ (n + 1) *
      (cexp (π * I / 3) ^ (n + 1) *
          deriv^[n] scorerHi (((y ^ 2 : ℝ) : ℂ) * ζ * cexp (-(2 * π * I / 3))) -
        cexp (-(π * I / 3)) ^ (n + 1) *
          deriv^[n] scorerHi (((y ^ 2 : ℝ) : ℂ) * ζ * cexp (2 * π * I / 3))) := by
  have e₁ : -cexp (π * I / 3) * ((y : ℂ) ^ 2 * ζ) =
      ((y ^ 2 : ℝ) : ℂ) * ζ * cexp (-(2 * π * I / 3)) := by
    rw [← neg_exp_neg_two_pi_mul_I_div_three]
    push_cast
    ring
  have e₂ : -cexp (-(π * I / 3)) * ((y : ℂ) ^ 2 * ζ) =
      ((y ^ 2 : ℝ) : ℂ) * ζ * cexp (2 * π * I / 3) := by
    rw [← neg_exp_two_pi_mul_I_div_three]
    push_cast
    ring
  rw [airyRayIntegral_pow_eq_sub (by positivity) ζ n,
    rayIntegral_pow exp_pi_mul_I_div_three_pow_three hy,
    rayIntegral_pow exp_neg_pi_mul_I_div_three_pow_three hy, e₁, e₂]
  ring

/-- `J(1) = 2πi x^{−1/3} Ai(x^{2/3} ζ)`: the ray integral of `Ai` after the scaling
`t = x^{−1/3} s`. -/
theorem airyRayIntegral_one {x : ℝ} (hx : 0 < x) (ζ : ℂ) :
    airyRayIntegral x ζ (fun _ => 1) =
      2 * π * I * (((x ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) * airyAi (((x ^ (2 / 3 : ℝ) : ℝ) : ℂ) * ζ)) := by
  obtain ⟨y, hy, rfl, h13, h23, -⟩ := exists_cube_root hx
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  rw [show (fun _ : ℂ => (1 : ℂ)) = (· ^ 0) from funext fun _ => (pow_zero _).symm,
    airyRayIntegral_pow_eq_rotations hy, h13, h23, airyAi_eq_scorerHi_rotations,
    Function.iterate_zero, id]
  push_cast
  field_simp
  grind [I_sq]

/-- `J(t) = −2πi x^{−2/3} Ai′(x^{2/3} ζ)`, as `J(t) = −x⁻¹ ∂J(1)/∂ζ` suggests. -/
theorem airyRayIntegral_id {x : ℝ} (hx : 0 < x) (ζ : ℂ) :
    airyRayIntegral x ζ (fun t => t) =
      -(2 * π * I * (((x ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) *
        deriv airyAi (((x ^ (2 / 3 : ℝ) : ℝ) : ℂ) * ζ))) := by
  obtain ⟨y, hy, rfl, -, h23, h23'⟩ := exists_cube_root hx
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  rw [show (fun t : ℂ => t) = (· ^ 1) from funext fun _ => (pow_one _).symm,
    airyRayIntegral_pow_eq_rotations hy, h23, h23', deriv_airyAi_eq_deriv_scorerHi_rotations,
    Function.iterate_one]
  push_cast
  field_simp
  grind [I_sq, neg_exp_two_pi_mul_I_div_three, neg_exp_neg_two_pi_mul_I_div_three]

/-! ### Integration by parts along a ray -/

/-- The kernel along the ray through `c` has derivative
`x c ((r c)² − ζ) exp(x ((r c)³/3 − ζ r c))`: `x (t² − ζ)` is the derivative of the phase. -/
private theorem hasDerivAt_rayKernel (x : ℝ) (ζ c : ℂ) (r : ℝ) :
    HasDerivAt (rayKernel x ζ c) (x * c * ((r * c) ^ 2 - ζ) * rayKernel x ζ c r) r := by
  have hlin : HasDerivAt (fun w : ℂ => w * c) c (r : ℂ) :=
    (hasDerivAt_id (r : ℂ)).mul_const c |>.congr_deriv (one_mul c)
  have hp : HasDerivAt (fun w : ℂ => (x : ℂ) * ((w * c) ^ 3 / 3 - ζ * (w * c)))
      (x * (c * ((r * c) ^ 2 - ζ))) (r : ℂ) := by
    convert (((hlin.pow 3).div_const 3).sub (hlin.const_mul ζ)).const_mul (x : ℂ) using 1
    push_cast
    ring
  exact hp.cexp.comp_ofReal.congr_deriv (by simp only [rayKernel]; ring)

/-- Integration by parts along the ray through `c`:
`∫₀^∞ c e^{x(…)} ((r c)² − ζ) ψ(r c) dr = −x⁻¹ (ψ(0) + ∫₀^∞ c e^{x(…)} ψ′(r c) dr)`,
the boundary term at `∞` vanishing and that at the vertex being `ψ(0)`. -/
private theorem rayIntegral_sq_sub_mul {c : ℂ} {x : ℝ} (hx : 0 < x) (ζ : ℂ)
    {U : Set ℂ} (hU : IsOpen U) (hray : ∀ r : ℝ, 0 ≤ r → (r : ℂ) * c ∈ U) {ψ : ℂ → ℂ}
    (hψ : DifferentiableOn ℂ ψ U)
    (h₁ : IntegrableOn (rayIntegrand x ζ c fun t => (t ^ 2 - ζ) * ψ t) (Ioi 0))
    (h₂ : IntegrableOn (rayIntegrand x ζ c (deriv ψ)) (Ioi 0))
    (h₃ : Tendsto (fun r => rayKernel x ζ c r * ψ (r * c)) atTop (𝓝 0)) :
    rayIntegral x ζ c (fun t => (t ^ 2 - ζ) * ψ t) =
      -(x : ℂ)⁻¹ * (ψ 0 + rayIntegral x ζ c (deriv ψ)) := by
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (fun r : ℝ => ψ (r * c)) (deriv ψ (r * c) * c) r := by
    intro r hr
    have hd := (hψ.differentiableAt (hU.mem_nhds (hray r (le_of_lt hr)))).hasDerivAt
    exact (hd.comp (r : ℂ) ((hasDerivAt_id (r : ℂ)).mul_const c |>.congr_deriv
      (one_mul c))).comp_ofReal
  have h0 : Tendsto (fun r : ℝ => rayKernel x ζ c r * ψ (r * c)) (𝓝[>] 0) (𝓝 (ψ 0)) := by
    have hψ0 : ContinuousAt ψ (((0 : ℝ) : ℂ) * c) :=
      hψ.continuousOn.continuousAt (hU.mem_nhds (hray 0 le_rfl))
    have hcont : ContinuousAt (fun r : ℝ => rayKernel x ζ c r * ψ (r * c)) 0 :=
      (hasDerivAt_rayKernel x ζ c 0).continuousAt.mul
        (hψ0.comp (f := fun r : ℝ => (r : ℂ) * c) (by fun_prop))
    have hK0 : rayKernel x ζ c 0 = 1 := by simp [rayKernel]
    have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [hK0, ofReal_zero, zero_mul, one_mul] at h
    exact h
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul (fun r _ => hasDerivAt_rayKernel x ζ c r) hv
    (h₂.congr_fun (fun r _ => by simp only [rayIntegrand, Pi.mul_apply]; ring) measurableSet_Ioi)
    (IntegrableOn.congr_fun (h₁.const_mul (x : ℂ))
      (fun r _ => by simp only [rayIntegrand, Pi.mul_apply]; ring) measurableSet_Ioi) h0 h₃
  have e₁ : rayIntegral x ζ c (deriv ψ) =
      ∫ r in Ioi (0 : ℝ), rayKernel x ζ c r * (deriv ψ (r * c) * c) :=
    integral_congr_ae (ae_of_all _ fun r => by simp only [rayIntegrand]; ring)
  have e₂ : ∫ r in Ioi (0 : ℝ), x * c * ((r * c) ^ 2 - ζ) * rayKernel x ζ c r * ψ (r * c) =
      x * rayIntegral x ζ c (fun t => (t ^ 2 - ζ) * ψ t) := by
    rw [rayIntegral, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun r => by simp only [rayIntegrand]; ring)
  rw [e₁, hibp, e₂]
  field_simp
  ring

/-! ### One step of the recursion -/

/-- If `φ = a + b t + (t² − ζ) ψ` with `φ` polynomially bounded on the ray, then the kernel
times `ψ` tends to `0` along the ray: for `r ≥ |ζ| + 1`, `|(r c)² − ζ| ≥ 1`, so
`|ψ(r c)| ≤ |φ(r c) − a − b r c|`. -/
private theorem tendsto_rayKernel_mul_quotient {c : ℂ} (hc : c ^ 3 = -1) {x : ℝ} (hx : 0 < x)
    {ζ : ℂ} {φ ψ : ℂ → ℂ} {a b : ℂ} (hdiv : ∀ r : ℝ, 0 ≤ r →
      φ (r * c) = a + b * (r * c) + ((r * c) ^ 2 - ζ) * ψ (r * c))
    {C k : ℝ} (hφ : ∀ r : ℝ, 0 ≤ r → ‖φ (r * c)‖ ≤ C * (1 + r) ^ k) :
    Tendsto (fun r => rayKernel x ζ c r * ψ (r * c)) atTop (𝓝 0) := by
  have hK1 := tendsto_rayKernel_mul hc hx ζ (χ := fun _ => 1) (C := 1) (k := 0)
    fun r _ => by simp
  have hKt := tendsto_rayKernel_mul hc hx ζ (χ := fun r => (r : ℂ) * c) (C := 1) (k := 1)
    fun r hr => by
      rw [norm_ofReal_mul_of_pow_three_eq_neg_one hc hr, one_mul, Real.rpow_one]
      linarith
  have hlim := ((tendsto_rayKernel_mul hc hx ζ hφ).sub (hK1.const_mul a)).sub (hKt.const_mul b)
  simp only [mul_zero, sub_zero] at hlim
  have hlim' := hlim.norm
  rw [norm_zero] at hlim'
  refine squeeze_zero_norm' ?_ hlim'
  filter_upwards [eventually_ge_atTop (‖ζ‖ + 1)] with r hr
  have hr0 : 0 ≤ r := by linarith [norm_nonneg ζ]
  have hsq : 1 ≤ ‖((r : ℂ) * c) ^ 2 - ζ‖ := by
    have h := norm_sub_norm_le (((r : ℂ) * c) ^ 2) ζ
    rw [norm_pow, norm_ofReal_mul_of_pow_three_eq_neg_one hc hr0] at h
    nlinarith [norm_nonneg ζ, mul_nonneg hr0 (by linarith [norm_nonneg ζ] : 0 ≤ r - 1)]
  calc ‖rayKernel x ζ c r * ψ (r * c)‖
      ≤ ‖rayKernel x ζ c r * ψ (r * c)‖ * ‖((r : ℂ) * c) ^ 2 - ζ‖ :=
        le_mul_of_one_le_right (norm_nonneg _) hsq
    _ = ‖rayKernel x ζ c r * φ (r * c) - a * (rayKernel x ζ c r * 1) -
          b * (rayKernel x ζ c r * (r * c))‖ := by
        rw [← norm_mul, hdiv r hr0]
        congr 1
        ring

/-- One step of Bleistein's recursion along the ray through `c`: if `φ = a + b t + (t² − ζ) ψ`
and `φ' = −ψ′` on `U`, then the ray integral of `φ` is
`a R(1) + b R(t) − x⁻¹ ψ(0) + x⁻¹ R(φ')`. -/
private theorem rayIntegral_step {c : ℂ} (hc : c ^ 3 = -1) {x : ℝ} (hx : 0 < x) {ζ : ℂ}
    {U : Set ℂ} (hU : IsOpen U) (hray : ∀ r : ℝ, 0 ≤ r → (r : ℂ) * c ∈ U)
    {φ φ' ψ : ℂ → ℂ} {a b : ℂ} (hψ : DifferentiableOn ℂ ψ U)
    (hdiv : ∀ t ∈ U, φ t = a + b * t + (t ^ 2 - ζ) * ψ t)
    (hrec : ∀ t ∈ U, φ' t = -deriv ψ t) (hφU : ContinuousOn φ U) (hφ'U : ContinuousOn φ' U)
    {C k C' k' : ℝ} (hφ : ∀ r : ℝ, 0 ≤ r → ‖φ (r * c)‖ ≤ C * (1 + r) ^ k)
    (hφ' : ∀ r : ℝ, 0 ≤ r → ‖φ' (r * c)‖ ≤ C' * (1 + r) ^ k') :
    rayIntegral x ζ c φ = a * rayIntegral x ζ c (· ^ 0) + b * rayIntegral x ζ c (· ^ 1) -
      (x : ℂ)⁻¹ * ψ 0 + (x : ℂ)⁻¹ * rayIntegral x ζ c φ' := by
  have hmaps : MapsTo (fun r : ℝ => (r : ℂ) * c) (Ioi 0) U := fun r hr => hray r (le_of_lt hr)
  have Iφ := integrableOn_rayIntegrand_of_continuousOn hc hx ζ hray hφU hφ
  have Iφ' := integrableOn_rayIntegrand_of_continuousOn hc hx ζ hray hφ'U hφ'
  have I₀ := integrableOn_rayIntegrand_pow hc hx ζ 0
  have I₁ := integrableOn_rayIntegrand_pow hc hx ζ 1
  -- the integrand of `(t² − ζ) ψ` is that of `φ − a − b t`
  have hq : EqOn (rayIntegrand x ζ c fun t => (t ^ 2 - ζ) * ψ t)
      (fun r => rayIntegrand x ζ c φ r - a * rayIntegrand x ζ c (· ^ 0) r -
        b * rayIntegrand x ζ c (· ^ 1) r) (Ioi 0) := fun r hr => by
    simp only [rayIntegrand, hdiv _ (hmaps hr)]
    ring
  have hd : EqOn (rayIntegrand x ζ c (deriv ψ)) (fun r => -rayIntegrand x ζ c φ' r) (Ioi 0) :=
    fun r hr => by simp only [rayIntegrand, hrec _ (hmaps hr)]; ring
  have Iq : IntegrableOn (rayIntegrand x ζ c fun t => (t ^ 2 - ζ) * ψ t) (Ioi 0) :=
    (((Iφ.sub (I₀.const_mul a)).sub (I₁.const_mul b))).congr_fun hq.symm measurableSet_Ioi
  have hibp := rayIntegral_sq_sub_mul hx ζ hU hray hψ Iq
    (Iφ'.neg.congr_fun hd.symm measurableSet_Ioi)
    (tendsto_rayKernel_mul_quotient hc hx (fun r hr => hdiv _ (hray r hr)) hφ)
  have e₁ : rayIntegral x ζ c (fun t => (t ^ 2 - ζ) * ψ t) = rayIntegral x ζ c φ -
      a * rayIntegral x ζ c (· ^ 0) - b * rayIntegral x ζ c (· ^ 1) := by
    simp only [rayIntegral]
    rw [setIntegral_congr_fun measurableSet_Ioi hq, integral_sub, integral_sub,
      integral_const_mul, integral_const_mul]
    exacts [Iφ, I₀.const_mul a, Iφ.sub (I₀.const_mul a), I₁.const_mul b]
  have e₂ : rayIntegral x ζ c (deriv ψ) = -rayIntegral x ζ c φ' := by
    simp only [rayIntegral]
    rw [setIntegral_congr_fun measurableSet_Ioi hd, integral_neg]
  rw [e₁, e₂] at hibp
  linear_combination hibp

/-! ### Bleistein's identity -/

/-- One step of Bleistein's recursion: if `φ = a + b t + (t² − ζ) ψ` and `φ' = −ψ′` on `U`, then
`J(φ) = 2πi (x^{−1/3} Ai a − x^{−2/3} Ai′ b) + x⁻¹ J(φ')`, the boundary values `ψ(0)` of the two
rays cancelling. -/
private theorem airyRayIntegral_step {x : ℝ} (hx : 0 < x) {ζ : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hrays : ∀ r : ℝ, 0 ≤ r → (r : ℂ) * cexp (π * I / 3) ∈ U ∧ (r : ℂ) * cexp (-(π * I / 3)) ∈ U)
    {φ φ' ψ : ℂ → ℂ} {a b : ℂ} (hψ : DifferentiableOn ℂ ψ U)
    (hdiv : ∀ t ∈ U, φ t = a + b * t + (t ^ 2 - ζ) * ψ t)
    (hrec : ∀ t ∈ U, φ' t = -deriv ψ t)
    (hφ : ∃ C k : ℝ, ∀ r : ℝ, 0 ≤ r → ‖φ (r * cexp (π * I / 3))‖ ≤ C * (1 + r) ^ k ∧
      ‖φ (r * cexp (-(π * I / 3)))‖ ≤ C * (1 + r) ^ k)
    (hφ' : ∃ C k : ℝ, ∀ r : ℝ, 0 ≤ r → ‖φ' (r * cexp (π * I / 3))‖ ≤ C * (1 + r) ^ k ∧
      ‖φ' (r * cexp (-(π * I / 3)))‖ ≤ C * (1 + r) ^ k) :
    airyRayIntegral x ζ φ =
      2 * π * I * (((x ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) * airyAi (((x ^ (2 / 3 : ℝ) : ℝ) : ℂ) * ζ) * a -
        ((x ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * deriv airyAi (((x ^ (2 / 3 : ℝ) : ℝ) : ℂ) * ζ) * b) +
      (x : ℂ)⁻¹ * airyRayIntegral x ζ φ' := by
  obtain ⟨C, k, hφ⟩ := hφ
  obtain ⟨C', k', hφ'⟩ := hφ'
  have hp := exp_pi_mul_I_div_three_pow_three
  have hm := exp_neg_pi_mul_I_div_three_pow_three
  have hφU : ContinuousOn φ U := ContinuousOn.congr (by have := hψ.continuousOn; fun_prop) hdiv
  have hφ'U : ContinuousOn φ' U := (hψ.deriv hU).continuousOn.neg.congr hrec
  have hrp : ∀ r : ℝ, 0 ≤ r → (r : ℂ) * cexp (π * I / 3) ∈ U := fun r hr => (hrays r hr).1
  have hrm : ∀ r : ℝ, 0 ≤ r → (r : ℂ) * cexp (-(π * I / 3)) ∈ U := fun r hr => (hrays r hr).2
  have h1 := airyRayIntegral_one hx ζ
  have ht := airyRayIntegral_id hx ζ
  rw [show (fun _ : ℂ => (1 : ℂ)) = (· ^ 0) from funext fun _ => (pow_zero _).symm,
    airyRayIntegral_pow_eq_sub hx] at h1
  rw [show (fun t : ℂ => t) = (· ^ 1) from funext fun _ => (pow_one _).symm,
    airyRayIntegral_pow_eq_sub hx] at ht
  rw [airyRayIntegral_eq_sub
      (integrableOn_rayIntegrand_of_continuousOn hp hx ζ hrp hφU fun r hr => (hφ r hr).1)
      (integrableOn_rayIntegrand_of_continuousOn hm hx ζ hrm hφU fun r hr => (hφ r hr).2),
    airyRayIntegral_eq_sub
      (integrableOn_rayIntegrand_of_continuousOn hp hx ζ hrp hφ'U fun r hr => (hφ' r hr).1)
      (integrableOn_rayIntegrand_of_continuousOn hm hx ζ hrm hφ'U fun r hr => (hφ' r hr).2),
    rayIntegral_step hp hx hU hrp hψ hdiv hrec hφU hφ'U (fun r hr => (hφ r hr).1)
      (fun r hr => (hφ' r hr).1),
    rayIntegral_step hm hx hU hrm hψ hdiv hrec hφU hφ'U (fun r hr => (hφ r hr).2)
      (fun r hr => (hφ' r hr).2)]
  linear_combination a * h1 + b * ht

/-- **Bleistein's identity** (Wong, Ch. VII, (4.21)–(4.31)). Let `U` be an open set containing
the two rays `r e^{±πi/3}`, `r ≥ 0`, of the contour of `Ai`, and suppose that for `m < n`,
`φ_m = a_m + b_m t + (t² − ζ) ψ_m` on `U` with `ψ_m` holomorphic on `U` and `φ_{m+1} = −ψ_m′`
on `U`, and that `φ_m` is polynomially bounded on the rays for `m ≤ n`. Then for `x > 0`, with
`J = TauCeti.airyRayIntegral x ζ` and `Ai`, `Ai′` taken at `x^{2/3} ζ`,
`J(φ₀) = 2πi (x^{−1/3} Ai ∑_{m<n} a_m x^{−m} − x^{−2/3} Ai′ ∑_{m<n} b_m x^{−m}) + x^{−n} J(φ_n)`. -/
theorem airyRayIntegral_eq_bleistein {U : Set ℂ} (hU : IsOpen U)
    (hrays : ∀ r : ℝ, 0 ≤ r → (r : ℂ) * cexp (π * I / 3) ∈ U ∧ (r : ℂ) * cexp (-(π * I / 3)) ∈ U)
    {ζ : ℂ} {φs ψs : ℕ → ℂ → ℂ} {a b : ℕ → ℂ} {x : ℝ} (hx : 0 < x) (n : ℕ)
    (hψ : ∀ m < n, DifferentiableOn ℂ (ψs m) U)
    (hdiv : ∀ m < n, ∀ t ∈ U, φs m t = a m + b m * t + (t ^ 2 - ζ) * ψs m t)
    (hrec : ∀ m < n, ∀ t ∈ U, φs (m + 1) t = -deriv (ψs m) t)
    (hgrowth : ∀ m ≤ n, ∃ C k : ℝ, ∀ r : ℝ, 0 ≤ r →
      ‖φs m (r * cexp (π * I / 3))‖ ≤ C * (1 + r) ^ k ∧
        ‖φs m (r * cexp (-(π * I / 3)))‖ ≤ C * (1 + r) ^ k) :
    airyRayIntegral x ζ (φs 0) =
      2 * π * I * (((x ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) * airyAi (((x ^ (2 / 3 : ℝ) : ℝ) : ℂ) * ζ) *
          ∑ m ∈ Finset.range n, a m / (x : ℂ) ^ m -
        ((x ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * deriv airyAi (((x ^ (2 / 3 : ℝ) : ℝ) : ℂ) * ζ) *
          ∑ m ∈ Finset.range n, b m / (x : ℂ) ^ m) +
      (x : ℂ) ^ (-(n : ℤ)) * airyRayIntegral x ζ (φs n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih (fun m hm => hψ m (by omega)) (fun m hm => hdiv m (by omega))
        (fun m hm => hrec m (by omega)) (fun m hm => hgrowth m (by omega)),
      airyRayIntegral_step hx hU hrays (hψ n (by omega)) (hdiv n (by omega)) (hrec n (by omega))
        (hgrowth n (by omega)) (hgrowth (n + 1) le_rfl),
      Finset.sum_range_succ, Finset.sum_range_succ]
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_succ, mul_inv]
    ring

/-- `J(t²) = ζ J(1)`: the amplitude `t² = ζ + (t² − ζ)` contributes only through its constant
term, since `x (t² − ζ)` is the derivative of the phase. -/
theorem airyRayIntegral_sq {x : ℝ} (hx : 0 < x) (ζ : ℂ) :
    airyRayIntegral x ζ (fun t => t ^ 2) = ζ * airyRayIntegral x ζ (fun _ => 1) := by
  have h := airyRayIntegral_step hx isOpen_univ (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
    (φ := fun t => t ^ 2) (φ' := fun _ => 0) (ψ := fun _ => 1) (a := ζ) (b := 0)
    (differentiableOn_const 1) (fun t _ => by ring) (fun t _ => by simp)
    ⟨1, (2 : ℕ), fun _ hr => ⟨norm_ofReal_mul_pow_le exp_pi_mul_I_div_three_pow_three hr 2,
      norm_ofReal_mul_pow_le exp_neg_pi_mul_I_div_three_pow_three hr 2⟩⟩
    ⟨0, 0, fun r _ => by simp⟩
  rw [h, airyRayIntegral_zero, airyRayIntegral_one hx]
  ring

end TauCeti
