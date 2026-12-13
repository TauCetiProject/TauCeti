/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.J
public import TauCeti.Analysis.SpecialFunctions.Bessel.K.Basic
public import TauCeti.Analysis.SpecialFunctions.Bessel.PositiveAxisK
import Mathlib.Analysis.Complex.Convex
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.SpecialFunctions.Bessel.K.Equation
import TauCeti.Analysis.SpecialFunctions.Bessel.K.Integral
import TauCeti.Analysis.SpecialFunctions.MacdonaldIntegral

/-!
# Schläfli's integral for `K_ν` and Bessel's integral for `J_n`

For `x > 0` and `0 < p < 1`, the integral `∫₀^∞ s^{p−1} e^{−s − x²/(4s)} ds` is the combination
`(π / sin pπ)(𝐅(1 − p, x²/4) − (x²/4)^p 𝐅(1 + p, x²/4))` of `₀F₁` series
(`Complex.integral_cpow_mul_exp_neg_add_div_Ioi`), and the substitution `s = (x/2) e^t` turns it
into `2 (x/2)^p ∫₀^∞ e^{−x cosh t} cosh(pt) dt` (`Complex.integral_exp_neg_mul_cosh_mul_cosh_Ioi`).
So the modified Bessel function `K_p(x) = ½π (I_{−p}(x) − I_p(x))/sin pπ` (DLMF 10.27.4) agrees
with the positive-axis kernel `Complex.positiveAxisBesselK p x`. Both sides are entire in the
order, so they agree for every `ν` (identity theorem); and since Schläfli's integral is
holomorphic on the right half-plane, `K_ν(z) = ∫₀^∞ e^{−z cosh t} cosh(νt) dt` for `|ph z| < π/2`
(DLMF 10.32.9).

Folding Bessel's integral `∫₀^{2π} e^{i(nθ − z sin θ)} dθ = 2π J_n(z)`
(`Complex.integral_exp_mul_sub_mul_sin_mul_I`) about `θ = π` gives its cosine form
`J_n(z) = π⁻¹ ∫₀^π cos(z sin θ − nθ) dθ` (DLMF 10.9.2).

## Main results

* `Complex.besselK_ofReal_eq_positiveAxisBesselK`: `K_ν(x) = Complex.positiveAxisBesselK ν x`
  for `x > 0` and every complex `ν`.
* `Complex.besselK_eq_integral`: DLMF 10.32.9.
* `Complex.besselJ_int_eq_integral`: DLMF 10.9.2.

## References

* G. N. Watson, *A Treatise on the Theory of Bessel Functions*, 2nd ed., Cambridge University
  Press, 1944, §2.2 and §6.22.
* NIST *Digital Library of Mathematical Functions*, 10.9.2 and 10.32.9,
  <https://dlmf.nist.gov/10.9.E2>, <https://dlmf.nist.gov/10.32.E9>.

Adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/Bessel/KIntegralRep.lean` (`besselK_eq_integral_cosh`) and `DLMF/Bessel/BesselIntegral.lean`
(`besselJ_int_eq_integral_cos`), here derived from Tau Ceti's Macdonald integrals and the identity
theorem.
-/

public section

open Set Filter Topology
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
  have harg : arg ((x / 2 : ℝ) : ℂ) = 0 := arg_ofReal_of_nonneg hx2
  have hpow : ((x / 2 : ℝ) : ℂ) ^ (-(p : ℂ)) * (((x / 2 : ℝ) : ℂ) ^ 2) ^ (p : ℂ) =
      ((x / 2 : ℝ) : ℂ) ^ (p : ℂ) := by
    rw [← cpow_nat_mul' (by rw [harg, mul_zero]; exact neg_lt_zero.mpr Real.pi_pos)
      (by rw [harg, mul_zero]; exact Real.pi_pos.le), ← cpow_add _ _ hX0]
    congr 1
    push_cast
    ring
  rw [hX, ← hY, show -(p : ℂ) + 1 = 1 - p by ring, show (p : ℂ) + 1 = 1 + p by ring, hY]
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
for every complex order `ν` and `|ph z| < π/2`. -/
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

/-- **Bessel's integral** (DLMF 10.9.2): `J_n(z) = π⁻¹ ∫₀^π cos(z sin θ − nθ) dθ` for every integer
`n` and every complex `z`. -/
theorem besselJ_int_eq_integral (n : ℤ) (z : ℂ) :
    besselJ n z = (π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..π, cos (z * Real.sin θ - n * θ) := by
  set f : ℝ → ℂ := fun θ ↦ cexp ((n * θ - z * Real.sin θ) * I) with hf_def
  have hf : Continuous f := by fun_prop
  have hf₂ : Continuous fun θ : ℝ ↦ f (2 * π - θ) := hf.comp (by fun_prop)
  -- the half `[π, 2π]` is the reflection `θ ↦ 2π − θ` of `[0, π]`
  have h₂ : ∫ θ in π..2 * π, f θ = ∫ θ in (0 : ℝ)..π, f (2 * π - θ) := by
    rw [intervalIntegral.integral_comp_sub_left f (2 * π), sub_zero,
      show 2 * π - π = π by ring]
  have hg (θ : ℝ) : f θ + f (2 * π - θ) = 2 * cos (z * Real.sin θ - n * θ) := by
    have h : ((n : ℂ) * ((2 * π - θ : ℝ) : ℂ) - z * Real.sin (2 * π - θ)) * I =
        (z * Real.sin θ - n * θ) * I + n * (2 * π * I) := by
      rw [Real.sin_two_pi_sub]
      push_cast
      ring
    rw [two_cos, hf_def]
    dsimp only
    rw [h, exp_add, exp_int_mul_two_pi_mul_I, mul_one, add_comm]
    congr 2
    ring
  have h := integral_exp_mul_sub_mul_sin_mul_I n z
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π) (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _), h₂, ← intervalIntegral.integral_add (hf.intervalIntegrable _ _)
      (hf₂.intervalIntegrable _ _)] at h
  simp only [hg, intervalIntegral.integral_const_mul] at h
  have hπ : (π : ℂ)⁻¹ * π = 1 := inv_mul_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero)
  linear_combination (-(π : ℂ)⁻¹ / 2) * h - besselJ n z * hπ

end Complex
