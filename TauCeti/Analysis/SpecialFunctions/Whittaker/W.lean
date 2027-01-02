/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Basic
public import TauCeti.Analysis.SpecialFunctions.Whittaker.M
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Contiguous
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Equation
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.LaplaceIntegral
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Origin
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Polynomial
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Transformation
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# The Whittaker function `W_{κ,μ}`

Whittaker's function of the second kind (DLMF 13.14.3) is

`W_{κ,μ}(z) = e^{−z/2} z^{½+μ} U(½ + μ − κ, 1 + 2μ, z)`,

where `U = Complex.kummerU` is Tricomi's function and `z^{½+μ}` is the principal power. It is
built from `U` as the regularized `𝐌_{κ,μ}` (`Complex.regularizedWhittakerM`) is built from
Kummer's `𝐌`, and like it solves Whittaker's equation `W'' + (−¼ + κ/z + (¼ − μ²)/z²) W = 0`:
the substitution `W = e^{−z/2} z^{½+μ} w` turns Kummer's equation for `w` into Whittaker's. Its
continuation to the logarithmic plane `z = e^w` is
`Complex.whittakerWLog κ μ w = e^{−e^w/2} e^{(½+μ)w} U(½ + μ − κ, 1 + 2μ, e^w)`, with `U` on the
logarithmic plane given by `Complex.kummerULog`; it is entire in `(κ, μ, w)`, and DLMF's
`W_{κ,μ}(z e^{2mπi})` is `whittakerWLog κ μ (log z + 2mπi)`.

## Main definitions

* `Complex.whittakerW κ μ z`: Whittaker's function `W_{κ,μ}(z)`, holomorphic on the slit plane.
* `Complex.whittakerWLog κ μ w`: `W_{κ,μ}(e^w)` on the logarithmic plane.

## Main results

* `Complex.whittakerW_ode`: Whittaker's equation (DLMF 13.14.1) for `W_{κ,μ}` on the slit plane, for
  all `κ`, `μ`;
* `Complex.differentiable_whittakerWLog`: `(κ, μ, w) ↦ W_{κ,μ}(e^w)` is entire;
  `Complex.differentiable_whittakerW_left`: `(κ, μ) ↦ W_{κ,μ}(z)` is entire for `z ≠ 0`;
  `Complex.analyticOnNhd_whittakerW`: `W_{κ,μ}` is holomorphic on the slit plane;
* `Complex.whittakerWLog_log`, `Complex.whittakerW_exp`: the principal sheet of the logarithmic
  plane is the principal branch;
* `Complex.kummerULog_eq_exp_mul_whittakerWLog`, `Complex.kummerU_eq_exp_mul_cpow_mul_whittakerW`:
  the inverse relation DLMF 13.14.5, `U(a, b, z) = e^{z/2} z^{−b/2} W_{b/2−a, b/2−½}(z)`, on the
  logarithmic plane and for `z ≠ 0`;
* `Complex.whittakerWLog_neg`, `Complex.whittakerW_neg`: symmetry in `μ` on the logarithmic plane
  and on the principal branch for `z ≠ 0` (DLMF 13.14.31);
* `Complex.hasDerivAt_whittakerW`: the derivative of `W_{κ,μ}` on the slit plane, in terms of
  `U(½ + μ − κ, 1 + 2μ, z)` and `U(3/2 + μ − κ, 2 + 2μ, z)`;
* `Complex.tendsto_cpow_mul_whittakerW_nhdsWithin_zero`: the leading term at the origin,
  `z^{μ−½} W_{κ,μ}(z) → Γ(2μ) / Γ(½ + μ − κ)` for `0 < Re μ`, and
  `Complex.tendsto_cpow_mul_deriv_whittakerW_nhdsWithin_zero`, that of the derivative,
  `z^{μ+½} W'_{κ,μ}(z) → (½ − μ) Γ(2μ) / Γ(½ + μ − κ)` in the slit plane;
* `Complex.whittakerW_eq_integral`: the Laplace integral DLMF 13.16.5, moved to `(0, ∞)`, for
  `0 < Re (½ + μ − κ)` and `0 < Re z`, and `Complex.whittakerW_eq_integral_Ioi_one`, the same
  integral over `(1, ∞)`,
  `W_{κ,μ}(z) = e^{z/2} z^{½+μ} Γ(½ + μ − κ)⁻¹ ∫₁^∞ t^{μ+κ−½} (t − 1)^{μ−κ−½} e^{−zt} dt`, by
  which `W` is often defined; `Complex.whittakerW_sq_eq_integral`, its form at `z = t²` for real
  `t > 0`, `W_{κ,μ}(t²) = t e^{−t²/2} Γ(½ + μ − κ)⁻¹ ∫₀^∞ x^{μ−κ−½} (x + t)^{μ+κ−½} e^{−tx} dx`;
* `Complex.whittakerW_sub_half`, `Complex.whittakerW_half_sub` and their logarithmic-plane forms:
  the elementary cases DLMF 13.18.2, `W_{κ,κ−½}(z) = W_{κ,½−κ}(z) = e^{−z/2} z^κ`, the first for
  every `z` and the second for `z ≠ 0`;
* `Complex.whittakerWLog_half_add_add_natCast`, `Complex.whittakerW_half_add_add_natCast`: the
  polynomial case `W_{½+μ+m,μ}` for natural `m` and every complex `μ`, containing DLMF 13.14.9, on
  the logarithmic plane and for `z ≠ 0`.

## References

* NIST Digital Library of Mathematical Functions, §13.14, <https://dlmf.nist.gov/13.14>, 13.16.5,
  <https://dlmf.nist.gov/13.16.E5>, and 13.18.2, <https://dlmf.nist.gov/13.18.E2>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 7, §11.1.

`Complex.whittakerW_sq_eq_integral` is adapted from B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>), `SFVK/AffineHeisenberg/TriangularKernels.lean`
(`integral_scaled_whittakerW`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Complex

/-- **Whittaker's function** `W_{κ,μ}(z) = e^{−z/2} z^{½+μ} U(½ + μ − κ, 1 + 2μ, z)`
(DLMF 13.14.3), with the principal power and Tricomi's function `U` on its principal branch. Its
value at `z = 0` is a junk value. -/
def whittakerW (κ μ z : ℂ) : ℂ :=
  cexp (-z / 2) * z ^ (1 / 2 + μ) * kummerU (1 / 2 + μ - κ) (1 + 2 * μ) z

/-- The defining formula of `whittakerW`. -/
theorem whittakerW_def (κ μ z : ℂ) :
    whittakerW κ μ z =
      cexp (-z / 2) * z ^ (1 / 2 + μ) * kummerU (1 / 2 + μ - κ) (1 + 2 * μ) z := (rfl)

/-- Whittaker's function on the logarithmic plane,
`W_{κ,μ}(e^w) = e^{−e^w/2} e^{(½+μ)w} U(½ + μ − κ, 1 + 2μ, e^w)`, in which the power `z^{½+μ}`
and Tricomi's function are continued along every path from the positive axis. -/
def whittakerWLog (κ μ w : ℂ) : ℂ :=
  cexp (-cexp w / 2) * cexp ((1 / 2 + μ) * w) * kummerULog (1 / 2 + μ - κ) (1 + 2 * μ) w

/-- The defining formula of `whittakerWLog`. -/
theorem whittakerWLog_def (κ μ w : ℂ) :
    whittakerWLog κ μ w = cexp (-cexp w / 2) * cexp ((1 / 2 + μ) * w) *
      kummerULog (1 / 2 + μ - κ) (1 + 2 * μ) w := (rfl)

/-! ### The principal sheet -/

/-- On the principal sheet, `whittakerWLog κ μ (log z) = W_{κ,μ}(z)` for `z ≠ 0`. -/
theorem whittakerWLog_log (κ μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    whittakerWLog κ μ (log z) = whittakerW κ μ z := by
  rw [whittakerWLog_def, exp_log hz, whittakerW_def, kummerU_def, cpow_def_of_ne_zero hz,
    mul_comm (log z)]

/-- The logarithmic-plane function agrees with the principal branch in the strip of the principal
logarithm. -/
theorem whittakerW_exp (κ μ : ℂ) {w : ℂ} (h₁ : -π < w.im) (h₂ : w.im ≤ π) :
    whittakerW κ μ (cexp w) = whittakerWLog κ μ w := by
  rw [← whittakerWLog_log κ μ (exp_ne_zero w), log_exp h₁ h₂]

/-! ### Analyticity -/

/-- `(κ, μ, w) ↦ W_{κ,μ}(e^w)` is entire (DLMF §13.14(ii)). -/
theorem differentiable_whittakerWLog :
    Differentiable ℂ fun p : ℂ × ℂ × ℂ => whittakerWLog p.1 p.2.1 p.2.2 := by
  simp only [whittakerWLog_def]
  fun_prop

/-- `(κ, μ) ↦ W_{κ,μ}(z)` is entire, for every `z ≠ 0`. -/
theorem differentiable_whittakerW_left {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun p : ℂ × ℂ => whittakerW p.1 p.2 z := by
  have h : (fun p : ℂ × ℂ => whittakerW p.1 p.2 z) =
      (fun p : ℂ × ℂ × ℂ => whittakerWLog p.1 p.2.1 p.2.2) ∘ fun p : ℂ × ℂ => (p.1, p.2, log z) :=
    funext fun p => (whittakerWLog_log p.1 p.2 hz).symm
  rw [h]
  exact differentiable_whittakerWLog.comp (by fun_prop)

/-- Whittaker's function `W_{κ,μ}` is holomorphic on the slit plane. -/
theorem analyticOnNhd_whittakerW (κ μ : ℂ) : AnalyticOnNhd ℂ (whittakerW κ μ) slitPlane := by
  intro z hz
  have h : whittakerW κ μ = fun w =>
      cexp (-w / 2) * w ^ (1 / 2 + μ) * kummerU (1 / 2 + μ - κ) (1 + 2 * μ) w :=
    funext (whittakerW_def κ μ)
  have hE : AnalyticAt ℂ (fun w : ℂ => cexp (-w / 2) * w ^ (1 / 2 + μ)) z :=
    (AnalyticAt.cexp (by fun_prop)).mul (AnalyticAt.cpow analyticAt_id analyticAt_const hz)
  rw [h]
  exact hE.mul (analyticOnNhd_kummerU _ _ z hz)

/-! ### Whittaker's equation -/

/-- **Whittaker's equation** (DLMF 13.14.1): on the slit plane, `w = W_{κ,μ}` satisfies
`w'' + (-1/4 + κ / z + (1/4 - μ²) / z²) w = 0`, for all complex `κ` and `μ`. -/
theorem whittakerW_ode (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv^[2] (whittakerW κ μ) z +
      (-1 / 4 + κ / z + (1 / 4 - μ ^ 2) / z ^ 2) * whittakerW κ μ z = 0 := by
  have h : whittakerW κ μ = fun w =>
      exp (-(w / 2)) * w ^ (1 / 2 + μ) * kummerU (1 / 2 + μ - κ) (1 + 2 * μ) w :=
    funext fun w => by rw [whittakerW_def, neg_div]
  rw [h]
  exact exp_mul_cpow_mul_whittaker_ode hz (analyticOnNhd_kummerU _ _ z hz)
    (kummerU_kummer_equation (1 / 2 + μ - κ) (1 + 2 * μ) hz)

/-! ### Tricomi's function in Whittaker's form -/

/-- **DLMF 13.14.5** on the logarithmic plane:
`U(a, b, e^w) = e^{e^w/2} e^{−bw/2} W_{b/2−a, b/2−½}(e^w)`, for all `a`, `b`, `w`. -/
theorem kummerULog_eq_exp_mul_whittakerWLog (a b w : ℂ) :
    kummerULog a b w =
      cexp (cexp w / 2) * cexp (-(b * w) / 2) * whittakerWLog (b / 2 - a) (b / 2 - 1 / 2) w := by
  have ha : (1 / 2 + (b / 2 - 1 / 2) - (b / 2 - a) : ℂ) = a := by ring
  have hb : (1 + 2 * (b / 2 - 1 / 2) : ℂ) = b := by ring
  have hexp : cexp (cexp w / 2) * cexp (-(b * w) / 2) * cexp (-cexp w / 2) *
      cexp ((1 / 2 + (b / 2 - 1 / 2)) * w) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    ring
  rw [whittakerWLog_def, ha, hb]
  linear_combination (-kummerULog a b w) * hexp

/-- **DLMF 13.14.5**: `U(a, b, z) = e^{z/2} z^{−b/2} W_{b/2−a, b/2−½}(z)` for `z ≠ 0` and all
`a`, `b`. -/
theorem kummerU_eq_exp_mul_cpow_mul_whittakerW (a b : ℂ) {z : ℂ} (hz : z ≠ 0) :
    kummerU a b z =
      cexp (z / 2) * z ^ (-b / 2) * whittakerW (b / 2 - a) (b / 2 - 1 / 2) z := by
  rw [kummerU_def, kummerULog_eq_exp_mul_whittakerWLog, whittakerWLog_log _ _ hz, exp_log hz,
    cpow_def_of_ne_zero hz]
  congr 3
  ring

/-! ### Symmetry in `μ` -/

/-- **DLMF 13.14.31** on the logarithmic plane: Whittaker's `W` is even in `μ`. -/
@[simp]
theorem whittakerWLog_neg (κ μ w : ℂ) : whittakerWLog κ (-μ) w = whittakerWLog κ μ w := by
  rw [whittakerWLog_def, whittakerWLog_def, kummerULog_eq_exp_mul_kummerULog_sub_add_one_two_sub,
    show 1 / 2 + -μ - κ - (1 + 2 * -μ) + 1 = 1 / 2 + μ - κ by ring,
    show (2 : ℂ) - (1 + 2 * -μ) = 1 + 2 * μ by ring,
    ← mul_assoc, mul_assoc (cexp (-cexp w / 2)), ← exp_add,
    show (1 / 2 + -μ) * w + (1 - (1 + 2 * -μ)) * w = (1 / 2 + μ) * w by ring]

/-- **The symmetry of Whittaker's `W` in `μ`** (DLMF 13.14.31): `W_{κ,−μ}(z) = W_{κ,μ}(z)` for all
complex `κ`, `μ` and every `z ≠ 0`; it is Kummer's second transformation (DLMF 13.2.40). -/
@[simp]
theorem whittakerW_neg (κ μ : ℂ) {z : ℂ} (hz : z ≠ 0) : whittakerW κ (-μ) z = whittakerW κ μ z := by
  rw [← whittakerWLog_log _ _ hz, whittakerWLog_neg, whittakerWLog_log _ _ hz]

/-! ### Behaviour at the origin -/

/-- **The leading term of Whittaker's `W` at the origin** for `0 < Re μ` (DLMF §13.14(iii)):
`z^{μ−½} W_{κ,μ}(z) → Γ(2μ) / Γ(½ + μ − κ)` as `z → 0`, for every `κ`. When `½ + μ − κ` is not
a nonpositive integer this says `W_{κ,μ}(z) ∼ Γ(2μ) / Γ(½ + μ − κ) · z^{½−μ}`; otherwise the limit
is `0`. By `Complex.whittakerW_neg`, the case `Re μ < 0` is the same statement for `-μ`. -/
theorem tendsto_cpow_mul_whittakerW_nhdsWithin_zero (κ : ℂ) {μ : ℂ} (hμ : 0 < μ.re) :
    Tendsto (fun z => z ^ (μ - 1 / 2) * whittakerW κ μ z) (𝓝[≠] 0)
      (𝓝 (Gamma (2 * μ) * (Gamma (1 / 2 + μ - κ))⁻¹)) := by
  have hU := tendsto_cpow_mul_kummerU_nhdsWithin_zero (1 / 2 + μ - κ) (b := 1 + 2 * μ)
    (by simp only [add_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]; linarith)
  rw [show 1 + 2 * μ - 1 = 2 * μ by ring] at hU
  have hE : Tendsto (fun z : ℂ => cexp (-z / 2)) (𝓝[≠] 0) (𝓝 1) := by
    have hc : Continuous fun z : ℂ => cexp (-z / 2) := by fun_prop
    simpa only [neg_zero, zero_div, exp_zero] using
      hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := 0))
  have h := hE.mul hU
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hpow : z ^ (μ - 1 / 2) * z ^ (1 / 2 + μ) = z ^ (2 * μ) := by
    rw [← cpow_add _ _ hz]
    ring_nf
  rw [whittakerW_def]
  linear_combination (-(cexp (-z / 2) * kummerU (1 / 2 + μ - κ) (1 + 2 * μ) z)) * hpow

/-- **The derivative of Whittaker's `W`** on the slit plane:
`W'_{κ,μ}(z) = e^{−z/2} z^{μ−½} ((½ + μ − z/2) U(a, b, z) − a z U(a + 1, b + 1, z))`, with
`a = ½ + μ − κ` and `b = 1 + 2μ`. -/
theorem hasDerivAt_whittakerW (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (whittakerW κ μ)
      (cexp (-z / 2) * z ^ (μ - 1 / 2) *
        ((1 / 2 + μ - z / 2) * kummerU (1 / 2 + μ - κ) (1 + 2 * μ) z -
          (1 / 2 + μ - κ) * z * kummerU (1 / 2 + μ - κ + 1) (1 + 2 * μ + 1) z)) z := by
  have hz₀ := slitPlane_ne_zero hz
  have hprod := hasDerivAt_exp_mul_cpow_mul (-1) (p := 1 / 2 + μ)
    (hasDerivAt_kummerU (1 / 2 + μ - κ) (1 + 2 * μ) hz) hz
  simp only [neg_one_mul, neg_div] at hprod
  convert hprod using 1
  · funext w
    rw [whittakerW_def, neg_div]
  · -- `z^{½+μ} = z · z^{μ−½}`
    rw [show 1 / 2 + μ = 1 + (μ - 1 / 2) by ring, cpow_add _ _ hz₀, cpow_one, neg_div]
    field_simp
    ring

/-- **The leading term of the derivative of Whittaker's `W` at the origin** for `0 < Re μ`:
`z^{μ+½} W'_{κ,μ}(z) → (½ − μ) Γ(2μ) / Γ(½ + μ − κ)` as `z → 0` in the slit plane, where `W_{κ,μ}`
is holomorphic. When `½ + μ − κ` is not a nonpositive integer, this is the derivative of the leading
term `W_{κ,μ}(z) ∼ Γ(2μ) / Γ(½ + μ − κ) · z^{½−μ}` of
`Complex.tendsto_cpow_mul_whittakerW_nhdsWithin_zero`; otherwise both limits are `0`. -/
theorem tendsto_cpow_mul_deriv_whittakerW_nhdsWithin_zero (κ : ℂ) {μ : ℂ} (hμ : 0 < μ.re) :
    Tendsto (fun z => z ^ (μ + 1 / 2) * deriv (whittakerW κ μ) z) (𝓝[slitPlane] 0)
      (𝓝 ((1 / 2 - μ) * Gamma (2 * μ) * (Gamma (1 / 2 + μ - κ))⁻¹)) := by
  have hsub : 𝓝[slitPlane] (0 : ℂ) ≤ 𝓝[≠] 0 :=
    nhdsWithin_mono _ fun z hz => slitPlane_ne_zero hz
  -- with `a = ½ + μ − κ` and `b = 1 + 2μ`, `z^{μ+½} W'` is
  -- `(½ + μ − z/2) e^{−z/2} z^{2μ} U(a, b, z) − a e^{−z/2} z^{2μ+1} U(a + 1, b + 1, z)`,
  -- and the leading terms of `U` give the limit
  have hb : 1 < (1 + 2 * μ).re := by
    simp only [add_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    linarith
  have hU₁ := (tendsto_cpow_mul_kummerU_nhdsWithin_zero (1 / 2 + μ - κ) hb).mono_left hsub
  have hU₂ := (tendsto_cpow_mul_kummerU_nhdsWithin_zero (1 / 2 + μ - κ + 1) (b := 1 + 2 * μ + 1)
    (by rw [add_re, one_re]; linarith)).mono_left hsub
  have hc : Tendsto (fun z : ℂ => 1 / 2 + μ - z / 2) (𝓝[slitPlane] 0) (𝓝 (1 / 2 + μ)) := by
    have h : Continuous fun z : ℂ => 1 / 2 + μ - z / 2 := by fun_prop
    simpa using h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := 0))
  have hE : Tendsto (fun z : ℂ => cexp (-z / 2)) (𝓝[slitPlane] 0) (𝓝 1) := by
    have h : Continuous fun z : ℂ => cexp (-z / 2) := by fun_prop
    simpa only [neg_zero, zero_div, exp_zero] using
      h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := 0))
  have h := (hc.mul (hE.mul hU₁)).sub ((hE.mul hU₂).const_mul (1 / 2 + μ - κ))
  -- the limit: `Γ(2μ + 1) = 2μ Γ(2μ)` and `a / Γ(a + 1) = 1 / Γ(a)`
  have hμ₀ : 2 * μ ≠ 0 := fun h => by simp_all
  have hΓ := (one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (1 / 2 + μ - κ)).symm
  rw [show 1 + 2 * μ - 1 = 2 * μ by ring, show 1 + 2 * μ + 1 - 1 = 2 * μ + 1 by ring,
    Gamma_add_one _ hμ₀] at h
  rw [show (1 / 2 - μ) * Gamma (2 * μ) * (Gamma (1 / 2 + μ - κ))⁻¹ =
      (1 / 2 + μ) * (1 * (Gamma (2 * μ) * (Gamma (1 / 2 + μ - κ))⁻¹)) -
        (1 / 2 + μ - κ) * (1 * (2 * μ * Gamma (2 * μ) * (Gamma (1 / 2 + μ - κ + 1))⁻¹)) by
    linear_combination (2 * μ * Gamma (2 * μ)) * hΓ]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz₀ := slitPlane_ne_zero hz
  have e₁ : z ^ (2 * μ) = z ^ (μ + 1 / 2) * z ^ (μ - 1 / 2) := by
    rw [← cpow_add _ _ hz₀]
    ring_nf
  have e₂ : z ^ (2 * μ + 1) = z ^ (2 * μ) * z := by rw [cpow_add _ _ hz₀, cpow_one]
  rw [(hasDerivAt_whittakerW κ μ hz).deriv, e₂, e₁]
  ring

/-! ### The Laplace integral -/

/-- **The Laplace integral of Whittaker's function**: for `0 < Re (½ + μ − κ)` and `0 < Re z`,
`W_{κ,μ}(z) = e^{−z/2} z^{½+μ} Γ(½ + μ − κ)⁻¹ ∫₀^∞ e^{−zt} t^{μ−κ−½} (1 + t)^{μ+κ−½} dt`. This is
DLMF 13.16.5,
`W_{κ,μ}(z) = 2^{−2μ} z^{½+μ} Γ(½ + μ − κ)⁻¹ ∫₁^∞ e^{−zs/2} (s − 1)^{μ−κ−½} (s + 1)^{μ+κ−½} ds`,
after the substitution `s = 1 + 2t`. -/
theorem whittakerW_eq_integral {κ μ z : ℂ} (h : 0 < (1 / 2 + μ - κ).re) (hz : 0 < z.re) :
    whittakerW κ μ z = cexp (-z / 2) * z ^ (1 / 2 + μ) * (Gamma (1 / 2 + μ - κ))⁻¹ *
      ∫ t : ℝ in Ioi 0,
        cexp (-(z * t)) * (t : ℂ) ^ (μ - κ - 1 / 2) * (1 + (t : ℂ)) ^ (μ + κ - 1 / 2) := by
  rw [whittakerW_def, kummerU_eq_integral h hz, show 1 / 2 + μ - κ - 1 = μ - κ - 1 / 2 by ring,
    show 1 + 2 * μ - (1 / 2 + μ - κ) - 1 = μ + κ - 1 / 2 by ring]
  ring

/-- **The Laplace integral of Whittaker's function over `(1, ∞)`**: for `0 < Re (½ + μ − κ)` and
`0 < Re z`,
`W_{κ,μ}(z) = e^{z/2} z^{½+μ} Γ(½ + μ − κ)⁻¹ ∫₁^∞ t^{μ+κ−½} (t − 1)^{μ−κ−½} e^{−zt} dt`, the form
of `Complex.whittakerW_eq_integral` after the substitution `t ↦ t − 1`. -/
theorem whittakerW_eq_integral_Ioi_one {κ μ z : ℂ} (h : 0 < (1 / 2 + μ - κ).re)
    (hz : 0 < z.re) :
    whittakerW κ μ z = cexp (z / 2) * z ^ (1 / 2 + μ) * (Gamma (1 / 2 + μ - κ))⁻¹ *
      ∫ t : ℝ in Ioi 1,
        (t : ℂ) ^ (μ + κ - 1 / 2) * ((t : ℂ) - 1) ^ (μ - κ - 1 / 2) * cexp (-(z * t)) := by
  set g : ℝ → ℂ := fun t =>
    (t : ℂ) ^ (μ + κ - 1 / 2) * ((t : ℂ) - 1) ^ (μ - κ - 1 / 2) * cexp (-(z * t))
  -- translate `(1, ∞)` to `(0, ∞)`
  have htr : ∫ t : ℝ in Ioi 1, g t = ∫ t : ℝ in Ioi 0, g (t + 1) := by
    rw [TauCeti.integral_comp_add_right_Ioi, zero_add]
  have hg : ∀ t : ℝ, g (t + 1) = cexp (-z) *
      (cexp (-(z * t)) * (t : ℂ) ^ (μ - κ - 1 / 2) * (1 + (t : ℂ)) ^ (μ + κ - 1 / 2)) := by
    intro t
    simp only [g]
    rw [ofReal_add, ofReal_one, add_sub_cancel_right, add_comm (t : ℂ) 1,
      show -(z * (1 + t)) = -z + -(z * t) by ring, Complex.exp_add]
    ring
  have hexp : cexp (z / 2) * cexp (-z) = cexp (-z / 2) := by
    rw [← Complex.exp_add]
    ring_nf
  rw [htr, integral_congr_ae (ae_of_all _ hg), integral_const_mul, whittakerW_eq_integral h hz,
    ← hexp]
  ring

/-- **The Laplace integral of Whittaker's function at a real square**: for real `t > 0` and
`0 < Re (½ + μ − κ)`,
`W_{κ,μ}(t²) = t e^{−t²/2} Γ(½ + μ − κ)⁻¹ ∫₀^∞ x^{μ−κ−½} (x + t)^{μ+κ−½} e^{−tx} dx`, the form
of `Complex.whittakerW_eq_integral` at `z = t²`, with integration variable `u`, after the
substitution `x = tu`. -/
theorem whittakerW_sq_eq_integral {κ μ : ℂ} (h : 0 < (1 / 2 + μ - κ).re) {t : ℝ} (ht : 0 < t) :
    whittakerW κ μ ((t : ℂ) ^ 2) = t * cexp (-(t : ℂ) ^ 2 / 2) * (Gamma (1 / 2 + μ - κ))⁻¹ *
      ∫ x : ℝ in Ioi 0,
        (x : ℂ) ^ (μ - κ - 1 / 2) * ((x : ℂ) + t) ^ (μ + κ - 1 / 2) * cexp (-(t * x)) := by
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  -- substitute `x = tu`
  have hsub : ∫ x : ℝ in Ioi 0,
      (x : ℂ) ^ (μ - κ - 1 / 2) * ((x : ℂ) + t) ^ (μ + κ - 1 / 2) * cexp (-(t * x)) =
        (t : ℂ) ^ (2 * μ) * ∫ u : ℝ in Ioi 0, cexp (-((t : ℂ) ^ 2 * u)) *
          (u : ℂ) ^ (μ - κ - 1 / 2) * (1 + (u : ℂ)) ^ (μ + κ - 1 / 2) := by
    have hs := integral_comp_mul_left_Ioi' (fun x : ℝ ↦
      (x : ℂ) ^ (μ - κ - 1 / 2) * ((x : ℂ) + t) ^ (μ + κ - 1 / 2) * cexp (-(t * x))) 0 ht
    rw [mul_zero] at hs
    rw [← hs, real_smul, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [ofReal_mul, show (t : ℂ) * u + t = t * (1 + u) by ring, ofReal_mul_cpow ht.le,
      ofReal_mul_cpow ht.le,
      show -((t : ℂ) * (t * u)) = -((t : ℂ) ^ 2 * u) by ring,
      show 2 * μ = (μ - κ - 1 / 2) + (μ + κ - 1 / 2) + 1 by ring, cpow_add _ _ ht',
      cpow_add _ _ ht', cpow_one]
    ring
  rw [whittakerW_eq_integral (z := (t : ℂ) ^ 2) h (by simpa [← ofReal_pow] using pow_pos ht 2),
    hsub, TauCeti.ofReal_pow_cpow ht.le, show ((2 : ℕ) : ℂ) * (1 / 2 + μ) = 1 + 2 * μ by
      push_cast; ring, cpow_add _ _ ht', cpow_one]
  ring

/-! ### Elementary cases -/

/-- **DLMF 13.18.2** on the logarithmic plane, `μ = κ − ½`: `W_{κ,κ−½}(e^w) = e^{−e^w/2} e^{κw}`.
Here Tricomi's function is `U(0, 2κ, ·) = 1`. -/
theorem whittakerWLog_sub_half (κ w : ℂ) :
    whittakerWLog κ (κ - 1 / 2) w = cexp (-cexp w / 2) * cexp (κ * w) := by
  -- Rewriting does not normalize parameter arithmetic: the ring identities expose
  -- the zero first parameter for kummerULog_zero_left and the prefactor exponent κ.
  rw [whittakerWLog_def, show 1 / 2 + (κ - 1 / 2) - κ = 0 by ring, kummerULog_zero_left, mul_one,
    show 1 / 2 + (κ - 1 / 2) = κ by ring]

/-- **DLMF 13.18.2** on the logarithmic plane, `μ = ½ − κ`: `W_{κ,½−κ}(e^w) = e^{−e^w/2} e^{κw}`.
Here Tricomi's function is `U(a, a + 1, e^w) = e^{−aw}` with `a = 1 − 2κ`. -/
theorem whittakerWLog_half_sub (κ w : ℂ) :
    whittakerWLog κ (1 / 2 - κ) w = cexp (-cexp w / 2) * cexp (κ * w) := by
  -- kummerULog_add_one requires the second parameter to have the form a + 1;
  -- the ring identities put the unfolded parameters in this form with a = 1 - 2 * κ.
  rw [whittakerWLog_def, show 1 / 2 + (1 / 2 - κ) - κ = 1 - 2 * κ by ring,
    show 1 + 2 * (1 / 2 - κ) = 1 - 2 * κ + 1 by ring, kummerULog_add_one, mul_assoc,
    ← Complex.exp_add]
  congr 2
  ring

/-- **DLMF 13.18.2**, `μ = κ − ½`: `W_{κ,κ−½}(z) = e^{−z/2} z^κ`, for all `κ` and `z`. -/
theorem whittakerW_sub_half (κ z : ℂ) : whittakerW κ (κ - 1 / 2) z = cexp (-z / 2) * z ^ κ := by
  -- Rewriting does not normalize parameter arithmetic: the ring identities expose
  -- the zero first parameter for kummerU_zero_left and the power exponent κ.
  rw [whittakerW_def, show 1 / 2 + (κ - 1 / 2) - κ = 0 by ring, kummerU_zero_left, mul_one,
    show 1 / 2 + (κ - 1 / 2) = κ by ring]

/-- **DLMF 13.18.2**, `μ = ½ − κ`: `W_{κ,½−κ}(z) = e^{−z/2} z^κ`, for `z ≠ 0` and all `κ`. -/
theorem whittakerW_half_sub (κ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    whittakerW κ (1 / 2 - κ) z = cexp (-z / 2) * z ^ κ := by
  rw [← whittakerWLog_log _ _ hz, whittakerWLog_half_sub, exp_log hz, cpow_def_of_ne_zero hz,
    mul_comm (log z)]

/-- On the logarithmic plane, for every natural `m` and all complex `μ` and `w`,
`W_{½+μ+m,μ}(e^w) = (-1)ᵐ e^{-e^w/2} e^{(½+μ)w} ∑_{k ≤ m} C(m, k) (1 + 2μ + k)ₘ₋ₖ (-e^w)ᵏ`. -/
theorem whittakerWLog_half_add_add_natCast (m : ℕ) (μ w : ℂ) :
    whittakerWLog (1 / 2 + μ + m) μ w = (-1) ^ m * cexp (-cexp w / 2) * cexp ((1 / 2 + μ) * w) *
      ∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℂ) * (ascPochhammer ℂ (m - k)).eval (1 + 2 * μ + k) * (-cexp w) ^ k := by
  rw [whittakerWLog_def, show 1 / 2 + μ - (1 / 2 + μ + m) = -(m : ℂ) by ring,
    kummerULog_neg_natCast_left]
  ring

/-- **The polynomial case of Whittaker's `W`**: for every natural `m`, every complex `μ` and
`z ≠ 0`, `W_{½+μ+m,μ}(z) = (-1)ᵐ e^{-z/2} z^{½+μ} ∑_{k ≤ m} C(m, k) (1 + 2μ + k)ₘ₋ₖ (-z)ᵏ`.
DLMF 13.14.9 is the case `μ = n / 2`, and `μ = -n / 2` through `Complex.whittakerW_neg`. -/
theorem whittakerW_half_add_add_natCast (m : ℕ) (μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    whittakerW (1 / 2 + μ + m) μ z = (-1) ^ m * cexp (-z / 2) * z ^ (1 / 2 + μ) *
      ∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℂ) * (ascPochhammer ℂ (m - k)).eval (1 + 2 * μ + k) * (-z) ^ k := by
  rw [← whittakerWLog_log _ _ hz, whittakerWLog_half_add_add_natCast, exp_log hz,
    cpow_def_of_ne_zero hz, mul_comm (log z)]

end Complex
