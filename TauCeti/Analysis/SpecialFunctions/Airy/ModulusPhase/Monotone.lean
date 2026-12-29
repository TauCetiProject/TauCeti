/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.ModulusPhase
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.Analysis.SpecialFunctions.Airy.LargeArgument.Real
import TauCeti.Analysis.SpecialFunctions.Airy.ModulusPhase.Identities
import TauCeti.Analysis.SpecialFunctions.Airy.Product.Integral
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Monotonicity of the modulus functions of the Airy functions

Let `M = (Ai² + Bi²)^{1/2}` and `N = (Ai′² + Bi′²)^{1/2}`. By the integral representation

`M(x)² = π^{−3/2} ∫₀^∞ exp(x t − t³/12) t^{−1/2} dt`

all derivatives of `M²` are positive on the real line. The first three of them, rewritten with
`w′′′ = 4 x w′ + 2 w` for `w = M²`, give the monotonicity properties of `M` and `N` of DLMF
§9.8(iii): on the negative axis `M`, `M′`, `M N` and `|x|^{−1/4} N` increase, and `|x|^{1/4} M`
decreases. The first three are proved here on the whole real line. Together with
`M(x) ∼ π^{−1/2} |x|^{−1/4}` at `−∞`, the last of these gives the bound `|x| M(x)⁴ < π^{−2}` for
`x ≤ 0`.

## Main results

* `TauCeti.iteratedDeriv_airyModulus_sq_eq_integral`,
  `TauCeti.iteratedDeriv_airyModulus_sq_pos`: the derivatives of `M²` as integrals, and their
  positivity.
* `TauCeti.strictMono_airyModulus`, `TauCeti.strictMono_deriv_airyModulus`,
  `TauCeti.strictMono_airyModulus_mul_airyDerivModulus`: `M`, `M′` and `M N` are strictly
  increasing on `ℝ`.
* `TauCeti.strictAntiOn_abs_rpow_mul_airyModulus`: `|x|^{1/4} M` is strictly decreasing on
  `(−∞, 0]`.
* `TauCeti.strictMonoOn_airyDerivModulus_div_abs_rpow`: `N/|x|^{1/4}` is strictly increasing on
  `(−∞, 0)`.
* `Real.neg_mul_airyModulus_pow_four_lt`: `−x M(x)⁴ < π^{−2}`.

## References

* NIST Digital Library of Mathematical Functions, §§9.8(iii), 9.11(iii),
  <https://dlmf.nist.gov/9.8.iii>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Chapter 11,
  Lemma 5.1. The proof here, through the integral for `M²`, is different from Olver's.
-/

public section

open Asymptotics Filter MeasureTheory Set Topology
open scoped Real

namespace TauCeti

/-! ### The derivatives of `M²` -/

/-- **The derivatives of `M²` on the real line**, from DLMF 9.11.4 by differentiation under the
integral sign:
`(M²)⁽ⁿ⁾(x) = π^{−3/2} ∫₀^∞ tⁿ exp(x t − t³/12) t^{−1/2} dt`. -/
theorem iteratedDeriv_airyModulus_sq_eq_integral (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t ↦ Real.airyModulus t ^ 2) x =
      π ^ (-3 / 2 : ℝ) *
        ∫ t in Ioi (0 : ℝ), t ^ n * Real.exp (x * t - t ^ 3 / 12) * t ^ (-1 / 2 : ℝ) := by
  have hF : Differentiable ℂ fun w : ℂ ↦ airyAi w ^ 2 + airyBi w ^ 2 :=
    (differentiable_airyAi.pow 2).add (differentiable_airyBi.pow 2)
  have hM : (fun t : ℝ ↦ Real.airyModulus t ^ 2) =
      fun t : ℝ ↦ (airyAi (t : ℂ) ^ 2 + airyBi (t : ℂ) ^ 2).re := by
    funext t
    rw [Real.airyModulus_sq, ← Real.ofReal_real_airyAi, ← Real.ofReal_real_airyBi]
    norm_cast
  rw [hM, hF.iteratedDeriv_re_comp_ofReal, iteratedDeriv_eq_iterate]
  beta_reduce
  rw [iterate_deriv_airyAi_sq_add_airyBi_sq_ofReal_eq_integral, Complex.ofReal_re]

/-- Every derivative of `M² = Ai² + Bi²` is positive on the real line. -/
theorem iteratedDeriv_airyModulus_sq_pos (n : ℕ) (x : ℝ) :
    0 < iteratedDeriv n (fun t ↦ Real.airyModulus t ^ 2) x := by
  rw [iteratedDeriv_airyModulus_sq_eq_integral]
  refine mul_pos (by positivity) (setIntegral_pos_of_ae_pos (by simp) ?_ ?_)
  · refine IntegrableOn.congr_fun
      (integrableOn_pow_mul_cexp_sub_cube_div_twelve_mul_cpow n x).norm
      (fun t ht ↦ ?_) measurableSet_Ioi
    have ht : 0 < t := ht
    rw [pow_mul_cexp_sub_cube_div_twelve_mul_cpow_ofReal n x ht, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  · exact (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by positivity

/-- `M M′ = Ai Ai′ + Bi Bi′ > 0`. -/
private theorem airyAi_mul_deriv_add_pos (x : ℝ) :
    0 < Real.airyAi x * deriv Real.airyAi x + Real.airyBi x * deriv Real.airyBi x := by
  have h := iteratedDeriv_airyModulus_sq_pos 1 x
  rw [iteratedDeriv_one, (hasDerivAt_airyModulus_sq x).deriv] at h
  linarith

/-- Half the second derivative of `M²`. -/
private theorem airyDerivModulus_sq_add_pos (x : ℝ) :
    0 < Real.airyDerivModulus x ^ 2 + x * Real.airyModulus x ^ 2 := by
  have h := iteratedDeriv_airyModulus_sq_pos 2 x
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    funext fun t ↦ (hasDerivAt_airyModulus_sq t).deriv,
    ((hasDerivAt_airyAi_mul_deriv_add_airyBi_mul_deriv x).const_mul 2).deriv] at h
  linarith

/-- Half the third derivative of `M²`, by the differential equation `w′′′ = 4 x w′ + 2 w`. -/
private theorem airyModulus_sq_add_pos (x : ℝ) :
    0 < Real.airyModulus x ^ 2 +
      4 * x * (Real.airyAi x * deriv Real.airyAi x + Real.airyBi x * deriv Real.airyBi x) := by
  have h := iteratedDeriv_airyModulus_sq_pos 3 x
  have h' := airyModulus_sq_differential_equation x
  rw [← iteratedDeriv_eq_iterate, (hasDerivAt_airyModulus_sq x).deriv] at h'
  linarith

/-! ### Monotonicity -/

/-- The modulus `M` is strictly increasing on the real line. -/
theorem strictMono_airyModulus : StrictMono Real.airyModulus :=
  strictMono_of_hasDerivAt_pos Real.hasDerivAt_airyModulus fun x ↦
    div_pos (airyAi_mul_deriv_add_pos x) (Real.airyModulus_pos x)

/-- `M N` is strictly increasing on the real line. -/
theorem strictMono_airyModulus_mul_airyDerivModulus :
    StrictMono fun x ↦ Real.airyModulus x * Real.airyDerivModulus x := by
  -- `(M N)² = (Ai Ai′ + Bi Bi′)² + π⁻²`, and `Ai Ai′ + Bi Bi′` is positive and increasing.
  have h := strictMono_of_hasDerivAt_pos hasDerivAt_airyAi_mul_deriv_add_airyBi_mul_deriv
    airyDerivModulus_sq_add_pos
  intro x y hxy
  refine lt_of_pow_lt_pow_left₀ 2
    (mul_pos (Real.airyModulus_pos y) (Real.airyDerivModulus_pos y)).le ?_
  simp only [mul_pow]
  rw [Real.airyModulus_sq_mul_airyDerivModulus_sq, Real.airyModulus_sq_mul_airyDerivModulus_sq]
  have := pow_lt_pow_left₀ (h hxy) (airyAi_mul_deriv_add_pos x).le two_ne_zero
  linarith

/-- `−x M(x)⁴` is strictly decreasing on the real line. -/
private theorem strictAnti_neg_mul_airyModulus_pow_four :
    StrictAnti fun x ↦ -x * Real.airyModulus x ^ 4 := by
  refine strictAnti_of_hasDerivAt_neg (f' := fun x ↦ -(Real.airyModulus x ^ 2 *
    (Real.airyModulus x ^ 2 +
      4 * x * (Real.airyAi x * deriv Real.airyAi x + Real.airyBi x * deriv Real.airyBi x))))
    (fun x ↦ ?_) fun x ↦ neg_neg_of_pos
      (mul_pos (pow_pos (Real.airyModulus_pos x) 2) (airyModulus_sq_add_pos x))
  have h := (hasDerivAt_neg x).mul ((hasDerivAt_airyModulus_sq x).pow 2)
  refine (h.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp only [Pi.mul_apply, Pi.pow_apply]
    ring
  · simp only [Pi.pow_apply]
    ring

/-- `−x M(x)⁴ < π^{−2}` for every real `x`. The left side tends to `π^{−2}` as `x → −∞`. -/
theorem _root_.Real.neg_mul_airyModulus_pow_four_lt (x : ℝ) :
    -x * Real.airyModulus x ^ 4 < (π ^ 2)⁻¹ := by
  refine strictAnti_neg_mul_airyModulus_pow_four.gt_of_tendsto ?_ x
  have h := (((isEquivalent_iff_tendsto_one ((eventually_lt_atBot 0).mono fun x hx ↦ ?_)).1
    Real.isEquivalent_airyModulus_atBot).pow 4).mul_const (π ^ 2)⁻¹
  · rw [one_pow, one_mul] at h
    refine h.congr' ((eventually_lt_atBot 0).mono fun x hx ↦ ?_)
    have hx : 0 < -x := neg_pos.2 hx
    have hπ : √π ^ 4 = π ^ 2 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt Real.pi_pos.le]
    have hx4 : ((-x) ^ (-(1 / 4 : ℝ))) ^ 4 = (-x)⁻¹ := by
      rw [← Real.rpow_mul_natCast hx.le]
      norm_num [Real.rpow_neg_one]
    simp only [Pi.div_apply, div_pow, mul_pow, hx4, inv_pow, hπ]
    field_simp
  · have : 0 < -x := neg_pos.2 hx
    positivity

/-- The derivative `M′` of the modulus is strictly increasing on the real line. -/
theorem strictMono_deriv_airyModulus : StrictMono (deriv Real.airyModulus) := by
  refine strictMono_of_hasDerivAt_pos hasDerivAt_deriv_airyModulus fun x ↦ ?_
  have hM := Real.airyModulus_pos x
  have h := Real.neg_mul_airyModulus_pow_four_lt x
  have h' : 0 < (x * Real.airyModulus x ^ 4 + (π ^ 2)⁻¹) / Real.airyModulus x ^ 3 :=
    div_pos (by linarith) (by positivity)
  refine h'.trans_eq ?_
  field_simp

/-- `(x^{1/4})⁴ = x` for `x ≥ 0`. -/
private theorem rpow_one_div_four_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

/-- `|x|^{1/4} M(x)` is strictly decreasing on `(−∞, 0]` (DLMF §9.8(iii)). -/
theorem strictAntiOn_abs_rpow_mul_airyModulus :
    StrictAntiOn (fun x ↦ |x| ^ (1 / 4 : ℝ) * Real.airyModulus x) (Iic 0) := by
  intro x hx y hy hxy
  refine lt_of_pow_lt_pow_left₀ 4 (mul_nonneg (by positivity) (Real.airyModulus_pos x).le) ?_
  simp only [mul_pow, rpow_one_div_four_pow (abs_nonneg _)]
  rw [abs_of_nonpos (mem_Iic.1 hx), abs_of_nonpos (mem_Iic.1 hy)]
  exact strictAnti_neg_mul_airyModulus_pow_four hxy

/-- `N(x)/|x|^{1/4}` is strictly increasing on `(−∞, 0)` (DLMF §9.8(iii)). -/
theorem strictMonoOn_airyDerivModulus_div_abs_rpow :
    StrictMonoOn (fun x ↦ Real.airyDerivModulus x / |x| ^ (1 / 4 : ℝ)) (Iio 0) := by
  -- The fourth power is `N⁴/(−x)`, with derivative `N² (N² − 4 x² M M′)/x²`.
  have hd (x : ℝ) : HasDerivAt (fun t ↦ Real.airyDerivModulus t ^ 2)
      (2 * (x * (Real.airyAi x * deriv Real.airyAi x + Real.airyBi x * deriv Real.airyBi x)))
      x := by
    refine ((Real.hasDerivAt_airyDerivModulus x).pow 2).congr_deriv ?_
    have := (Real.airyDerivModulus_pos x).ne'
    field_simp
    push_cast
    ring
  have h4 : StrictMonoOn (fun x ↦ (Real.airyDerivModulus x ^ 2) ^ 2 / -x) (Iio 0) := by
    refine strictMonoOn_of_hasDerivAt_pos (convex_Iio 0)
      (fun x hx ↦ ((hd x).pow 2).div (hasDerivAt_neg x) (neg_ne_zero.2 (ne_of_lt hx)))
      fun x hx ↦ ?_
    have hx : x < 0 := interior_subset hx
    refine div_pos ?_ (pow_pos (neg_pos.2 hx) 2)
    have h1 := airyDerivModulus_sq_add_pos x
    have h2 := mul_pos (neg_pos.2 hx) (airyModulus_sq_add_pos x)
    have h3 := mul_pos (pow_pos (Real.airyDerivModulus_pos x) 2) (add_pos h1 h2)
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
    linarith
  intro x hx y hy hxy
  refine lt_of_pow_lt_pow_left₀ 4 (div_nonneg (Real.airyDerivModulus_pos y).le (by positivity)) ?_
  have h := h4 hx hy hxy
  simp only [← pow_mul] at h
  simp only [div_pow, rpow_one_div_four_pow (abs_nonneg _)]
  rwa [abs_of_neg (mem_Iio.1 hx), abs_of_neg (mem_Iio.1 hy)]

end TauCeti
