/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.MellinTransform
public import TauCeti.Analysis.LaplaceTransform.TwoSided
public import TauCeti.Analysis.SpecialFunctions.Bessel.K.Basic
public import TauCeti.Analysis.SpecialFunctions.Bessel.PositiveAxisK
import Mathlib.Analysis.Complex.Convex
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.SpecialFunctions.Bessel.K.Equation
import TauCeti.Analysis.SpecialFunctions.Bessel.K.Integral
import TauCeti.Analysis.SpecialFunctions.MacdonaldIntegral
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Schläfli's integral for `K_ν`

For `x > 0` and `0 < p < 1`, the integral `∫₀^∞ s^{p−1} e^{−s − x²/(4s)} ds` is the combination
`(π / sin pπ)(𝐅(1 − p, x²/4) − (x²/4)^p 𝐅(1 + p, x²/4))` of `₀F₁` series
(`Complex.integral_cpow_mul_exp_neg_add_div_Ioi`), and the substitution `s = (x/2) e^t` turns it
into `2 (x/2)^p ∫₀^∞ e^{−x cosh t} cosh(pt) dt` (`Complex.integral_exp_neg_mul_cosh_mul_cosh_Ioi`).
So the modified Bessel function `K_p(x) = ½π (I_{−p}(x) − I_p(x))/sin pπ` (DLMF 10.27.4) agrees
with the positive-axis kernel `Complex.positiveAxisBesselK p x`. Both sides are entire in the
order, so they agree for every `ν` (identity theorem); and since Schläfli's integral is
holomorphic on the right half-plane, `K_ν(z) = ∫₀^∞ e^{−z cosh t} cosh(νt) dt` for `z ≠ 0`
and `|ph z| < π/2` (DLMF 10.32.9).

## Main results

* `Complex.besselK_ofReal_eq_positiveAxisBesselK`: `K_ν(x) = Complex.positiveAxisBesselK ν x`
  for `x > 0` and every complex `ν`.
* `Complex.besselK_eq_integral`: DLMF 10.32.9.
* `Complex.two_mul_besselK_eq_integral`: its form over the whole line,
  `2 K_ν(z) = ∫ e^{-z cosh t + νt} dt` for `Re z > 0`.
* `Complex.verticalIntegrable_besselK`: for `Re z > 0`, `ν ↦ K_ν(z)` is integrable along every
  vertical line.
* `Complex.fourierLaplace_exp_neg_mul_cosh`: the same identity in terms of the two-sided Laplace
  transform, `∫ e^{-z cosh θ} e^{μθ} dθ = 2 K_μ(z)` for `Re z > 0`.
* `Complex.integrable_fourierLaplace_exp_neg_mul_cosh`: for `Re z > 0`, this transform is
  integrable along every vertical line.

## References

* G. N. Watson, *A Treatise on the Theory of Bessel Functions*, 2nd ed., Cambridge University
  Press, 1944, §6.22.
* NIST *Digital Library of Mathematical Functions*, 10.32.9, <https://dlmf.nist.gov/10.32.E9>.

Adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/Bessel/KIntegralRep.lean` (`besselK_eq_integral_cosh`), here derived from Tau Ceti's
Macdonald integrals and the identity theorem.
-/

public section

open MeasureTheory Set Filter Topology
open scoped Real

namespace Complex

/-- For `x > 0` and `0 < p < 1`, `K_p(x) = Complex.positiveAxisBesselK p x`. -/
private theorem besselK_ofReal_eq_positiveAxisBesselK_of_mem_Ioo {p x : ℝ} (hp : p ∈ Ioo 0 1)
    (hx : 0 < x) : besselK p x = positiveAxisBesselK p x := by
  have hpZ : ∀ n : ℤ, (p : ℂ) ≠ n := fun n h ↦
    TauCeti.ne_intCast_of_mem_Ioo_zero_one hp n (by simpa using congrArg re h)
  have hy : 0 < x ^ 2 / 4 := by positivity
  have hx2 : (0 : ℝ) ≤ x / 2 := by positivity
  rw [positiveAxisBesselK_eq_integral_cosh _ hx, integral_exp_neg_mul_cosh_mul_cosh_Ioi hx,
    integral_cpow_mul_exp_neg_add_div_Ioi hp.1 hp.2 hy, besselK_eq_div_sin hpZ, besselI_def,
    besselI_def]
  -- all powers are powers of the positive real `x / 2`
  have hX : (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) := by push_cast; ring
  have hY : ((x ^ 2 / 4 : ℝ) : ℂ) = ((x / 2 : ℝ) : ℂ) ^ 2 := by push_cast; ring
  have hX0 : ((x / 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hpow : ((x / 2 : ℝ) : ℂ) ^ (-(p : ℂ)) * (((x / 2 : ℝ) : ℂ) ^ 2) ^ (p : ℂ) =
      ((x / 2 : ℝ) : ℂ) ^ (p : ℂ) := by
    rw [TauCeti.ofReal_pow_cpow hx2, ← cpow_add _ _ hX0]
    congr 1
    push_cast
    ring
  rw [hX, ← hY, neg_add_eq_sub, add_comm (p : ℂ) 1, hY]
  push_cast at hpow ⊢
  rw [mul_comm (π : ℂ) p]
  linear_combination
    (π / 2 / sin (p * π) * regularizedHGFun 0 {1 + (p : ℂ)} (((x : ℂ) / 2) ^ 2)) * hpow

/-- **`K_ν` on the positive axis** is the positive-axis kernel: `K_ν(x) = positiveAxisBesselK ν x`
for every complex order `ν` and every `x > 0`. -/
theorem besselK_ofReal_eq_positiveAxisBesselK (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    besselK ν x = positiveAxisBesselK ν x := by
  have h : ∃ᶠ p : ℝ in 𝓝[≠] (1 / 2), besselK p x = positiveAxisBesselK p x := by
    refine (eventually_nhdsWithin_of_eventually_nhds ?_).frequently
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      with p hp
    exact besselK_ofReal_eq_positiveAxisBesselK_of_mem_Ioo hp hx
  exact congrFun ((differentiable_besselK_left (x : ℂ)).eq_of_frequently_ofReal_eq
    (differentiable_positiveAxisBesselK x) h) ν

/-- **Schläfli's integral for `K_ν`** (DLMF 10.32.9): `K_ν(z) = ∫₀^∞ e^{−z cosh t} cosh(νt) dt`
for every complex order `ν` and every `z ≠ 0` with `|ph z| < π/2`. -/
theorem besselK_eq_integral (ν : ℂ) {z : ℂ} (hz : |arg z| < π / 2) (hz₀ : z ≠ 0) :
    besselK ν z = ∫ t in Ioi (0 : ℝ), cexp (-z * Real.cosh t) * cosh (ν * t) := by
  have hre : 0 < z.re := (abs_arg_lt_pi_div_two_iff.mp hz).resolve_right hz₀
  have hsub : {w : ℂ | 0 < w.re} ⊆ slitPlane := fun w hw ↦ mem_slitPlane_iff.mpr (Or.inl hw)
  have hK : DifferentiableOn ℂ (besselK ν) {w : ℂ | 0 < w.re} :=
    ((analyticOnNhd_besselK ν).mono hsub).differentiableOn
  have h : ∃ᶠ t : ℝ in 𝓝[≠] 1, besselK ν t =
      ∫ u in Ioi (0 : ℝ), cexp (-((t : ℂ) * Real.cosh u)) * cosh (ν * u) := by
    refine (eventually_nhdsWithin_of_eventually_nhds ?_).frequently
    filter_upwards [lt_mem_nhds one_pos] with t ht
    rw [besselK_ofReal_eq_positiveAxisBesselK ν ht, positiveAxisBesselK_eq_integral_cosh ν ht]
  simp only [neg_mul]
  exact hK.eqOn_of_frequently_ofReal_eq (differentiableOn_integral_exp_neg_mul_cosh_mul_cosh_Ioi ν)
    (isOpen_lt continuous_const continuous_re) (convex_halfSpace_re_gt 0).isPreconnected
    (by simp) h hre

/-- **Schläfli's integral over the whole line**: `2 K_ν(z) = ∫ e^{-z cosh t + νt} dt`, the integral
over all real `t`, for every complex order `ν` and `Re z > 0`. -/
theorem two_mul_besselK_eq_integral (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    2 * besselK ν z = ∫ t : ℝ, cexp (-z * Real.cosh t + ν * t) := by
  have hz₀ : z ≠ 0 := fun h ↦ by simp [h] at hz
  have h := integral_exp_mul_mul_exp_neg_mul_cosh hz ν
  simp only [← neg_mul] at h
  rw [besselK_eq_integral ν (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)) hz₀, ← h]
  simp only [Complex.exp_add, mul_comm]

/-- **`K_ν(z)` is integrable in the order** along every vertical line `Re ν = b`, for `Re z > 0`.
By Schläfli's integral it is bounded on vertical lines, and the recurrence
`2ν K_ν = z (K_{ν+1} - K_{ν-1})`, used twice, improves this to `O(|Im ν|⁻²)`. -/
theorem verticalIntegrable_besselK {z : ℂ} (hz : 0 < z.re) (b : ℝ) :
    VerticalIntegrable (fun ν ↦ besselK ν z) b := by
  -- `K_ν(z)` is bounded on vertical lines
  have hbdd (c : ℝ) : ∃ M, ∀ t : ℝ, ‖besselK (c + t * I) z‖ ≤ M := by
    refine ⟨∫ u : ℝ, Real.exp (-z.re * Real.cosh u + c * u), fun t ↦ ?_⟩
    calc ‖besselK (c + t * I) z‖ ≤ ‖2 * besselK (c + t * I) z‖ := by
          rw [norm_mul, norm_ofNat]
          linarith [norm_nonneg (besselK (c + t * I) z)]
      _ ≤ _ := by
          rw [two_mul_besselK_eq_integral _ hz]
          refine (norm_integral_le_integral_norm _).trans_eq
            (integral_congr_ae (.of_forall fun u ↦ ?_))
          simp [norm_exp]
  choose M hM using hbdd
  -- one use of the recurrence gains a factor `|t|`
  have hstep (c t : ℝ) : |t| * ‖besselK (c + t * I) z‖ ≤
      ‖z‖ * (‖besselK ((c + 1 : ℝ) + t * I) z‖ + ‖besselK ((c - 1 : ℝ) + t * I) z‖) := by
    have h := two_mul_self_mul_besselK (c + t * I) z
    rw [show (c + t * I + 1 : ℂ) = (c + 1 : ℝ) + t * I by push_cast; ring,
      show (c + t * I - 1 : ℂ) = (c - 1 : ℝ) + t * I by push_cast; ring, ← mul_sub] at h
    have him : |t| ≤ ‖2 * (c + t * I : ℂ)‖ := by
      rw [norm_mul, norm_ofNat]
      linarith [abs_nonneg t, show |t| ≤ ‖(c + t * I : ℂ)‖ by
        simpa using abs_im_le_norm (c + t * I : ℂ)]
    calc |t| * ‖besselK (c + t * I) z‖ ≤ ‖2 * (c + t * I : ℂ)‖ * ‖besselK (c + t * I) z‖ := by
          gcongr
      _ = ‖z‖ * ‖besselK ((c + 1 : ℝ) + t * I) z - besselK ((c - 1 : ℝ) + t * I) z‖ := by
          rw [← norm_mul, h, norm_mul]
      _ ≤ _ := by gcongr; exact norm_sub_le _ _
  have hstepM (c t : ℝ) : |t| * ‖besselK (c + t * I) z‖ ≤ ‖z‖ * (M (c + 1) + M (c - 1)) :=
    (hstep c t).trans (by gcongr <;> exact hM _ t)
  -- a second use, on the lines `Re ν = b ± 1`, gives the bound by a multiple of `(1 + t²)⁻¹`
  refine (integrable_inv_one_add_sq.const_mul (M b + ‖z‖ * (‖z‖ * (M (b + 1 + 1) + M (b + 1 - 1)) +
    ‖z‖ * (M (b - 1 + 1) + M (b - 1 - 1))))).mono' (Continuous.aestronglyMeasurable
      ((differentiable_besselK_left z).continuous.comp (by fun_prop))) (.of_forall fun t ↦ ?_)
  rw [← div_eq_mul_inv, le_div_iff₀' (by positivity), add_mul, one_mul]
  refine add_le_add (hM b t) ?_
  calc t ^ 2 * ‖besselK (b + t * I) z‖ = |t| * (|t| * ‖besselK (b + t * I) z‖) := by
        rw [← sq_abs]; ring
    _ ≤ |t| * (‖z‖ * (‖besselK ((b + 1 : ℝ) + t * I) z‖ + ‖besselK ((b - 1 : ℝ) + t * I) z‖)) := by
        exact mul_le_mul_of_nonneg_left (hstep b t) (abs_nonneg t)
    _ = ‖z‖ * (|t| * ‖besselK ((b + 1 : ℝ) + t * I) z‖ +
          |t| * ‖besselK ((b - 1 : ℝ) + t * I) z‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (hstepM _ t) (hstepM _ t)) (norm_nonneg z)

/-- **The two-sided Laplace transform of `e^{-z cosh θ}`** is `2 K_μ(z)`, for every complex `μ` and
`Re z > 0`: Schläfli's integral over the whole line. -/
theorem fourierLaplace_exp_neg_mul_cosh {z : ℂ} (hz : 0 < z.re) (μ : ℂ) :
    TauCeti.fourierLaplace (fun θ ↦ cexp (-z * Real.cosh θ)) μ = 2 * besselK μ z := by
  simp only [two_mul_besselK_eq_integral μ hz, TauCeti.fourierLaplace_def, Complex.exp_add]

/-- The two-sided Laplace transform of `e^{-z cosh θ}`, which is `2 K_μ(z)`, is integrable along
every vertical line `Re μ = b`, for `Re z > 0`. -/
theorem integrable_fourierLaplace_exp_neg_mul_cosh {z : ℂ} (hz : 0 < z.re) (b : ℝ) :
    Integrable fun u : ℝ ↦
      TauCeti.fourierLaplace (fun θ ↦ cexp (-z * Real.cosh θ)) (b + u * I) := by
  simp only [fourierLaplace_exp_neg_mul_cosh hz]
  exact (verticalIntegrable_besselK hz b).const_mul 2

end Complex
