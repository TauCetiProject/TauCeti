/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Complex.SingularityAnalysis.DeltaDomain

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Analysis.Contour.Primitive

/-!
# Singular integration on Δ-domains

Let `g` be holomorphic on a Δ-domain `Δ(φ, R)`, `0 ≤ φ`, with `g(z) = O(|1 - z| ^ A)` as `z → 1`
in `Δ(φ, R)` for a real exponent `A`, and let `∫₀ᶻ g = ∫₀¹ z g(t z) dt` be its integral along the
segment `[0, z]`, which lies in `Δ(φ, R)` because the domain is star-shaped about `0`
(Flajolet–Sedgewick, Theorem VI.9).

* If `A < -1`, then `∫₀ᶻ g = O(|1 - z| ^ (A + 1))`.
* If `-1 < A`, then `∫₀ᶻ g - ∫₀¹ g = O(|1 - z| ^ (A + 1))`, and `g` is integrable on `[0, 1]`
  when `φ < π` and `1 ≤ R`.

At `A = -1` neither conclusion holds: `∫₀ᶻ (1 - w)⁻¹ dw = -log (1 - z)` is neither bounded nor
convergent as `z → 1`. This is what allows a singular expansion
`g(z) = ∑ cⱼ (1 - z) ^ αⱼ + O(|1 - z| ^ A)` to be integrated termwise, the remainder gaining one
order, just as singular differentiation (`TauCeti.deriv_isBigO_of_isBigO`) allows it to be
differentiated termwise. No continuation beyond the unit disc is needed: `R = 1` is allowed.

The proof follows Flajolet–Sedgewick. On the star-shaped open set `Δ(φ, R)` the holomorphic
function `g` has a primitive `G` (`TauCeti.Contour.isExactOn_of_starConvex`), and `∫₀ᶻ g = G z`
when `G 0 = 0`. For `z` near `1` put `r = |1 - z|`. The arc of the circle `|w - 1| = r` from `z` to
the real point `1 - r` away from the excluded sector lies in `Δ(φ, R)`
(`TauCeti.circleMap_mem_deltaDomain`); there `|g| ≤ C r ^ A`, so by the mean value inequality
`|G z - G (1 - r)| ≤ 2π C r ^ (A + 1)`. On the real segment, `G` is the integral of `g` and
`|g(x)| ≤ C (1 - x) ^ A`. For `A < -1`, integrating from a fixed point `1 - δ` to `1 - r` gives
`O(r ^ (A + 1))`, which also absorbs the constant `G (1 - δ)`. For `-1 < A`, the bound is
integrable up to `1`, and `∫₀¹ g - G (1 - r) = ∫_{1 - r}^1 g = O(r ^ (A + 1))`.

## Main results

* `TauCeti.integral_isBigO_of_isBigO_of_lt_neg_one`: the case `A < -1`.
* `TauCeti.intervalIntegrable_of_isBigO_deltaDomain`: for `-1 < A`, `g` is integrable on
  `[0, 1]`.
* `TauCeti.integral_sub_integral_isBigO_of_isBigO`: the case `-1 < A`.
* `TauCeti.integral_isBigO_of_isBigO`: singular integration, both cases together.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Theorem VI.9, p. 420, proof pp. 421–422.
-/

public section

open Asymptotics Complex Filter Metric Set MeasureTheory
open scoped Real Topology Interval

namespace TauCeti

variable {φ R A : ℝ} {g G : ℂ → ℂ} {z : ℂ}

/-- A bound `‖g w‖ ≤ C ‖1 - w‖ ^ A` on the points of `s` near `1`. -/
private theorem exists_bound_of_isBigO {s : Set ℂ} (hO : g =O[𝓝[s] 1] fun z ↦ ‖1 - z‖ ^ A) :
    ∃ C > 0, ∃ ε > 0, ∀ w ∈ s, ‖1 - w‖ < ε → ‖g w‖ ≤ C * ‖1 - w‖ ^ A := by
  obtain ⟨C, hC, hOC⟩ := hO.exists_pos
  obtain ⟨ε, hε, hεC⟩ := Metric.mem_nhdsWithin_iff.1 hOC.bound
  refine ⟨C, hC, ε, hε, fun w hw hwε ↦ ?_⟩
  have : ‖g w‖ ≤ C * ‖‖1 - w‖ ^ A‖ := hεC ⟨by rwa [mem_ball, dist_eq_norm, norm_sub_rev], hw⟩
  rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at this

/-- The segment integral `∫₀ᶻ g` is the value at `z` of the primitive of `g` vanishing at `0`. -/
private theorem integral_mul_eq (hstar : StarConvex ℝ 0 (deltaDomain φ R))
    (hg : ContinuousOn g (deltaDomain φ R)) (hG : ∀ w ∈ deltaDomain φ R, HasDerivAt G (g w) w)
    (hG0 : G 0 = 0) (hz : z ∈ deltaDomain φ R) :
    ∫ t in (0 : ℝ)..1, z * g (t * z) = G z := by
  have hmem : ∀ t ∈ uIcc (0 : ℝ) 1, (t : ℂ) * z ∈ deltaDomain φ R := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    simpa [real_smul] using hstar.smul_mem hz ht.1 ht.2
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ G (t * z)) (z * g (t * z)) t := fun t ht ↦ by
    rw [mul_comm z]
    exact ((hG _ (hmem t ht)).comp (t : ℂ) (hasDerivAt_mul_const z)).comp_ofReal
  have hcont : ContinuousOn (fun t : ℝ ↦ z * g (t * z)) (uIcc 0 1) :=
    continuousOn_const.mul (hg.comp (by fun_prop) hmem)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp [hG0]

/-- On a real segment in `Δ(φ, R)`, `G` is the integral of its derivative `g`. -/
private theorem sub_eq_integral (hg : ContinuousOn g (deltaDomain φ R))
    (hG : ∀ w ∈ deltaDomain φ R, HasDerivAt G (g w) w) {a b : ℝ}
    (hab : ∀ x ∈ uIcc a b, (x : ℂ) ∈ deltaDomain φ R) :
    G b - G a = ∫ x in a..b, g x :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ (hG _ (hab x hx)).comp_ofReal)
    (hg.comp (by fun_prop) hab).intervalIntegrable).symm

/-- `‖1 - x‖ = 1 - x` for real `x ≤ 1`. -/
private theorem norm_one_sub_ofReal {x : ℝ} (hx : x ≤ 1) : ‖1 - (x : ℂ)‖ = 1 - x := by
  rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg (by linarith)]

/-- Real points of `[0, 1 - ‖1 - z‖]` lie in `Δ(φ, R)` with `z`. -/
private theorem ofReal_mem_deltaDomain_of_le (hz : z ∈ deltaDomain φ R) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ 1 - ‖1 - z‖) : (x : ℂ) ∈ deltaDomain φ R := by
  obtain ⟨hzR, hz1, hzφ⟩ := mem_deltaDomain.1 hz
  have hr : 0 < ‖1 - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hz1.symm)
  refine ofReal_mem_deltaDomain (hzφ.trans_le (abs_arg_le_pi _)) (by linarith) ?_
  have := norm_sub_norm_le (1 : ℂ) z
  rw [norm_one] at this
  rw [abs_of_nonneg hx0]
  linarith

/-- `∫ₐᵇ (1 - x) ^ A dx` in closed form. -/
private theorem integral_one_sub_rpow {a b : ℝ} (hA : A ≠ -1) (h : -1 < A ∨ b < 1) (hab : a ≤ b) :
    ∫ x in a..b, (1 - x) ^ A = ((1 - a) ^ (A + 1) - (1 - b) ^ (A + 1)) / (A + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ A) 1, integral_rpow]
  refine h.imp_right fun hb ↦ ⟨hA, fun h0 ↦ ?_⟩
  rw [uIcc_of_le (by linarith), mem_Icc] at h0
  linarith [h0.1]

/-- The integral of `g` over a real interval `[a, b]` near `1` is bounded through the bound
`‖g w‖ ≤ C ‖1 - w‖ ^ A`. -/
private theorem norm_integral_le {C ε a b : ℝ}
    (hbd : ∀ w ∈ deltaDomain φ R, ‖1 - w‖ < ε → ‖g w‖ ≤ C * ‖1 - w‖ ^ A)
    (ha : 1 - ε < a) (hab : a ≤ b) (hb : b ≤ 1) (hsub : ∀ x ∈ Ioo a b, (x : ℂ) ∈ deltaDomain φ R)
    (hint : IntervalIntegrable (fun x ↦ (1 - x) ^ A) volume a b) :
    ‖∫ x in a..b, g x‖ ≤ C * ∫ x in a..b, (1 - x) ^ A := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le hab ?_ (hint.const_mul C)
  filter_upwards [Measure.ae_ne volume b] with x hxb hx
  have hx' : x ∈ Ioo a b := ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
  have hx1 : x ≤ 1 := hx'.2.le.trans hb
  have := hbd _ (hsub x hx') (by rw [norm_one_sub_ofReal hx1]; linarith [hx'.1])
  rwa [norm_one_sub_ofReal hx1] at this

/-- **Arc estimate.** If `G' = g` on `Δ(φ, R)` and `‖g w‖ ≤ C ‖1 - w‖ ^ A` near `1`, then for
`z ∈ Δ(φ, R)` near `1` the values `G z` and `G (1 - r)`, `r = ‖1 - z‖`, differ by at most
`2π C r ^ (A + 1)`: the two points are joined by an arc of the circle `|w - 1| = r` inside
`Δ(φ, R)`, of length at most `2π r`, on which `‖g‖ ≤ C r ^ A`. -/
private theorem norm_sub_le_of_mem_deltaDomain
    (hG : ∀ w ∈ deltaDomain φ R, HasDerivAt G (g w) w) {C ε : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ w ∈ deltaDomain φ R, ‖1 - w‖ < ε → ‖g w‖ ≤ C * ‖1 - w‖ ^ A)
    (hz : z ∈ deltaDomain φ R) (hzε : ‖1 - z‖ < ε) :
    ‖G z - G (1 - ‖1 - z‖)‖ ≤ 2 * π * C * ‖1 - z‖ ^ (A + 1) := by
  set r := ‖z - 1‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 (mem_deltaDomain.1 hz).2.1)
  rw [norm_sub_rev 1 z, ← hr] at hzε ⊢
  set θz := arg (z - 1)
  -- Follow the circle from `z` through the side away from the sector, to the angle `±π`.
  set ψ : ℝ := if 0 ≤ θz then π else -π with hψ
  have h1 := neg_pi_lt_arg (z - 1)
  have h2 := arg_le_pi (z - 1)
  have hs : ∀ θ ∈ uIcc θz ψ, |θz| ≤ |θ| ∧ |θ| ≤ π := by
    intro θ hθ
    by_cases h : 0 ≤ θz
    · rw [show ψ = π by simp [hψ, h], uIcc_of_le h2, mem_Icc] at hθ
      rw [abs_of_nonneg h, abs_of_nonneg (h.trans hθ.1)]
      exact hθ
    · rw [show ψ = -π by simp [hψ, h], uIcc_of_ge h1.le, mem_Icc] at hθ
      rw [abs_of_neg (not_le.1 h), abs_of_neg (by linarith [hθ.2])]
      exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hmem : ∀ θ ∈ uIcc θz ψ, circleMap 1 r θ ∈ deltaDomain φ R := fun θ hθ ↦
    circleMap_mem_deltaDomain hz (hs θ hθ).1 (hs θ hθ).2
  have hderiv : ∀ θ ∈ uIcc θz ψ, HasDerivWithinAt (G ∘ circleMap 1 r)
      (g (circleMap 1 r θ) * (circleMap 0 r θ * I)) (uIcc θz ψ) θ := fun θ hθ ↦
    ((hG _ (hmem θ hθ)).comp θ (hasDerivAt_circleMap 1 r θ)).hasDerivWithinAt
  have hbound : ∀ θ ∈ uIcc θz ψ,
      ‖g (circleMap 1 r θ) * (circleMap 0 r θ * I)‖ ≤ C * r ^ A * r := by
    intro θ hθ
    have hw : ‖1 - circleMap 1 r θ‖ = r := by
      rw [norm_sub_rev, circleMap_sub_center, norm_circleMap_zero, abs_norm]
    rw [norm_mul, norm_mul, norm_circleMap_zero, norm_I, mul_one, abs_norm]
    refine mul_le_mul_of_nonneg_right ?_ hr0.le
    simpa only [hw] using hbd _ (hmem θ hθ) (by rw [hw]; exact hzε)
  have hmvt := (convex_uIcc θz ψ).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    left_mem_uIcc right_mem_uIcc
  have hθz : circleMap 1 r θz = z := by rw [circleMap, norm_mul_exp_arg_mul_I]; ring
  have hψ' : circleMap 1 r ψ = 1 - r := by
    rw [hψ]
    split_ifs <;> simp only [circleMap, ofReal_neg, neg_mul, exp_pi_mul_I, exp_neg_pi_mul_I] <;>
      ring
  have hlen : ‖ψ - θz‖ ≤ 2 * π := by
    rw [Real.norm_eq_abs, abs_le, hψ]
    split_ifs <;> constructor <;> linarith
  rw [Function.comp_apply, Function.comp_apply, hθz, hψ', norm_sub_rev] at hmvt
  calc ‖G z - G (1 - r)‖ ≤ C * r ^ A * r * ‖ψ - θz‖ := hmvt
    _ ≤ C * r ^ A * r * (2 * π) := by gcongr
    _ = 2 * π * C * r ^ (A + 1) := by rw [Real.rpow_add_one hr0.ne']; ring

/-- The real segment for `A < -1`: for `0 < r ≤ δ < ε` with `δ ≤ 1`, the primitive changes by at
most `C r ^ (A + 1) / (-(A + 1))` between `1 - δ` and `1 - r`, where `r = ‖1 - z‖`. -/
private theorem norm_sub_le_of_lt_neg_one (hA : A < -1) (hg : ContinuousOn g (deltaDomain φ R))
    (hG : ∀ w ∈ deltaDomain φ R, HasDerivAt G (g w) w) {C ε δ : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ w ∈ deltaDomain φ R, ‖1 - w‖ < ε → ‖g w‖ ≤ C * ‖1 - w‖ ^ A)
    (hz : z ∈ deltaDomain φ R) (hzδ : ‖1 - z‖ ≤ δ) (hδε : δ < ε) (hδ1 : δ ≤ 1) :
    ‖G (1 - ‖1 - z‖) - G (1 - δ)‖ ≤ C / (-(A + 1)) * ‖1 - z‖ ^ (A + 1) := by
  set r := ‖1 - z‖
  have hr0 : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 (mem_deltaDomain.1 hz).2.1.symm)
  have hmem : ∀ x ∈ Icc (1 - δ) (1 - r), (x : ℂ) ∈ deltaDomain φ R := fun x hx ↦
    ofReal_mem_deltaDomain_of_le hz (by linarith [hx.1]) hx.2
  have hseg := sub_eq_integral hg hG (a := 1 - δ) (b := 1 - r) fun x hx ↦
    hmem x (by rwa [uIcc_of_le (by linarith)] at hx)
  have hcont : ContinuousOn (fun x : ℝ ↦ (1 - x) ^ A) (uIcc (1 - δ) (1 - r)) := by
    refine (continuousOn_const.sub continuousOn_id).rpow_const fun x hx ↦ Or.inl ?_
    rw [uIcc_of_le (by linarith), mem_Icc] at hx
    exact (by linarith [hx.2] : (0 : ℝ) < 1 - x).ne'
  have hnorm := norm_integral_le hbd (a := 1 - δ) (b := 1 - r) (by linarith) (by linarith)
    (by linarith) (fun x hx ↦ hmem x (Ioo_subset_Icc_self hx)) hcont.intervalIntegrable
  rw [integral_one_sub_rpow (by linarith) (Or.inr (by linarith)) (by linarith), sub_sub_cancel,
    sub_sub_cancel] at hnorm
  -- `(δ ^ (A + 1) - r ^ (A + 1)) / (A + 1) ≤ r ^ (A + 1) / (-(A + 1))`, as `A + 1 < 0`.
  have hquot : (δ ^ (A + 1) - r ^ (A + 1)) / (A + 1) ≤ r ^ (A + 1) / (-(A + 1)) := by
    rw [← neg_div_neg_eq, neg_sub]
    exact div_le_div_of_nonneg_right (by linarith [Real.rpow_pos_of_pos (hr0.trans_le hzδ) (A + 1)])
      (by linarith)
  push_cast at hseg
  rw [hseg, div_mul_eq_mul_div, mul_div_assoc]
  exact hnorm.trans (mul_le_mul_of_nonneg_left hquot hC)

/-- **Singular integration** (Flajolet–Sedgewick, Theorem VI.9), for `A < -1`. Let `0 ≤ φ`. If `g`
is holomorphic on `Δ(φ, R)` and `g(z) = O(|1 - z| ^ A)` as `z → 1` in `Δ(φ, R)` with `A < -1`,
then its integral `∫₀ᶻ g = ∫₀¹ z g(t z) dt` along the segment `[0, z]` is `O(|1 - z| ^ (A + 1))`
as `z → 1` in `Δ(φ, R)`. -/
theorem integral_isBigO_of_isBigO_of_lt_neg_one (hφ : 0 ≤ φ)
    (hg : DifferentiableOn ℂ g (deltaDomain φ R))
    (hO : g =O[𝓝[deltaDomain φ R] 1] fun z ↦ ‖1 - z‖ ^ A) (hA : A < -1) :
    (fun z : ℂ ↦ ∫ t in (0 : ℝ)..1, z * g (t * z))
      =O[𝓝[deltaDomain φ R] 1] fun z ↦ ‖1 - z‖ ^ (A + 1) := by
  obtain ⟨G, hG0, hG⟩ := (Contour.isExactOn_of_starConvex (isOpen_deltaDomain φ R)
    (starConvex_deltaDomain hφ) hg).with_val_at 0 0
  obtain ⟨C, hC, ε, hε, hbd⟩ := exists_bound_of_isBigO hO
  set δ := min (ε / 2) 1
  have hδ0 : 0 < δ := lt_min (half_pos hε) one_pos
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  refine IsBigO.of_bound (2 * π * C + C / (-(A + 1)) + ‖G (1 - δ)‖ / δ ^ (A + 1)) ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (ball_mem_nhds (1 : ℂ) hδ0)] with z hz hzb
  rw [mem_ball, dist_eq_norm, norm_sub_rev] at hzb
  set r := ‖1 - z‖
  have hr0 : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 (mem_deltaDomain.1 hz).2.1.symm)
  rw [integral_mul_eq (starConvex_deltaDomain hφ) hg.continuousOn hG hG0 hz,
    Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _)]
  -- `G (1 - δ)` is a constant, and `δ ^ (A + 1) ≤ r ^ (A + 1)` as `A + 1 < 0`.
  have hconst : ‖G (1 - δ)‖ ≤ ‖G (1 - δ)‖ / δ ^ (A + 1) * r ^ (A + 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hδ0 _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hr0 hzb.le (by linarith)) (norm_nonneg _)
  calc ‖G z‖ = ‖(G z - G (1 - r)) + (G (1 - r) - G (1 - δ)) + G (1 - δ)‖ := by
        congr 1; ring
    _ ≤ ‖G z - G (1 - r)‖ + ‖G (1 - r) - G (1 - δ)‖ + ‖G (1 - δ)‖ := norm_add₃_le
    _ ≤ 2 * π * C * r ^ (A + 1) + C / (-(A + 1)) * r ^ (A + 1)
        + ‖G (1 - δ)‖ / δ ^ (A + 1) * r ^ (A + 1) := by
      gcongr
      · exact norm_sub_le_of_mem_deltaDomain hG hC.le hbd hz (hzb.trans hδε)
      · exact norm_sub_le_of_lt_neg_one hA hg.continuousOn hG hC.le hbd hz hzb.le hδε
          (min_le_right _ _)
    _ = (2 * π * C + C / (-(A + 1)) + ‖G (1 - δ)‖ / δ ^ (A + 1)) * r ^ (A + 1) := by ring

/-- For `-1 < A`, a function `g` continuous on `Δ(φ, R)` with `g(z) = O(|1 - z| ^ A)` as `z → 1`
in `Δ(φ, R)` is integrable on `[0, 1]`, when `φ < π` and `1 ≤ R` so that `[0, 1)` lies in
`Δ(φ, R)`: near `1` it is dominated by the integrable `C (1 - x) ^ A`. -/
theorem intervalIntegrable_of_isBigO_deltaDomain (hφπ : φ < π) (hR : 1 ≤ R)
    (hg : ContinuousOn g (deltaDomain φ R))
    (hO : g =O[𝓝[deltaDomain φ R] 1] fun z ↦ ‖1 - z‖ ^ A) (hA : -1 < A) :
    IntervalIntegrable (fun t : ℝ ↦ g t) volume 0 1 := by
  obtain ⟨C, -, ε, hε, hbd⟩ := exists_bound_of_isBigO hO
  have hreal : ∀ x : ℝ, 0 ≤ x → x < 1 → (x : ℂ) ∈ deltaDomain φ R := fun x h0 h1 ↦
    ofReal_mem_deltaDomain hφπ h1 (by rw [abs_of_nonneg h0]; linarith)
  -- Split `[0, 1]` at a point `a` with `1 - ε < a < 1`.
  set a := max 0 (1 - ε / 2)
  have ha0 : 0 ≤ a := le_max_left _ _
  have ha1 : a < 1 := max_lt one_pos (by linarith)
  have haε : 1 - ε < a := (by linarith : 1 - ε < 1 - ε / 2).trans_le (le_max_right _ _)
  refine IntervalIntegrable.trans (b := a) ?_ ?_
  · refine ContinuousOn.intervalIntegrable (hg.comp (by fun_prop) fun x hx ↦ ?_)
    rw [uIcc_of_le ha0, mem_Icc] at hx
    exact hreal x hx.1 (by linarith [hx.2])
  · have hbI : IntervalIntegrable (fun x : ℝ ↦ C * (1 - x) ^ A) volume a 1 := by
      have := (intervalIntegral.intervalIntegrable_rpow' hA (a := 0) (b := 1 - a)).comp_sub_left 1
      rw [sub_zero, sub_sub_cancel] at this
      exact this.symm.const_mul C
    refine hbI.mono_fun' ?_ ?_
    · rw [uIoc_of_le ha1.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact (hg.comp (by fun_prop) fun x (hx : x ∈ Ioo a 1) ↦
        hreal x (by linarith [hx.1]) hx.2).aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_uIoc,
        ae_restrict_of_ae (Measure.ae_ne volume 1)] with x hx hx1
      rw [uIoc_of_le ha1.le] at hx
      have hx' : x < 1 := lt_of_le_of_ne hx.2 hx1
      have := hbd _ (hreal x (by linarith [hx.1]) hx')
        (by rw [norm_one_sub_ofReal hx'.le]; linarith [hx.1])
      rwa [norm_one_sub_ofReal hx'.le] at this

/-- The real segment for `-1 < A`: if `g` is integrable on `[0, 1]` and `G' = g` on `Δ(φ, R)`
with `G 0 = 0`, then `∫₀¹ g` and `G (1 - r)`, `r = ‖1 - z‖ < ε`, differ by at most
`C r ^ (A + 1) / (A + 1)`, the bound on the tail `∫_{1 - r}^1 g`. -/
private theorem norm_integral_sub_le_of_neg_one_lt (hA : -1 < A) (hφπ : φ < π) (hR : 1 ≤ R)
    (hg : ContinuousOn g (deltaDomain φ R)) (hint : IntervalIntegrable (fun t : ℝ ↦ g t) volume 0 1)
    (hG : ∀ w ∈ deltaDomain φ R, HasDerivAt G (g w) w) (hG0 : G 0 = 0) {C ε : ℝ}
    (hbd : ∀ w ∈ deltaDomain φ R, ‖1 - w‖ < ε → ‖g w‖ ≤ C * ‖1 - w‖ ^ A)
    (hz : z ∈ deltaDomain φ R) (hzε : ‖1 - z‖ < ε) (hz1 : ‖1 - z‖ ≤ 1) :
    ‖(∫ t in (0 : ℝ)..1, g t) - G (1 - ‖1 - z‖)‖ ≤ C / (A + 1) * ‖1 - z‖ ^ (A + 1) := by
  set r := ‖1 - z‖
  have hr0 : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 (mem_deltaDomain.1 hz).2.1.symm)
  have hseg := sub_eq_integral hg hG (a := 0) (b := 1 - r) fun x hx ↦ by
    rw [uIcc_of_le (by linarith), mem_Icc] at hx
    exact ofReal_mem_deltaDomain_of_le hz hx.1 hx.2
  push_cast at hseg
  rw [hG0, sub_zero] at hseg
  have htail : (∫ x in (0 : ℝ)..1, g x) - ∫ x in (0 : ℝ)..(1 - r), g x =
      ∫ x in (1 - r)..1, g x :=
    intervalIntegral.integral_interval_sub_left hint (hint.mono_set (uIcc_subset_uIcc
      left_mem_uIcc (by rw [uIcc_of_le zero_le_one]; exact ⟨by linarith, by linarith⟩)))
  have hbI : IntervalIntegrable (fun x : ℝ ↦ (1 - x) ^ A) volume (1 - r) 1 := by
    have := (intervalIntegral.intervalIntegrable_rpow' hA (a := 0) (b := r)).comp_sub_left 1
    rw [sub_zero] at this
    exact this.symm
  have hnorm := norm_integral_le hbd (a := 1 - r) (b := 1) (by linarith) (by linarith) le_rfl
    (fun x hx ↦ ofReal_mem_deltaDomain hφπ hx.2
      (by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2])) hbI
  rw [integral_one_sub_rpow (by linarith) (Or.inl hA) (by linarith), sub_sub_cancel, sub_self,
    Real.zero_rpow (by linarith), sub_zero] at hnorm
  rw [hseg, htail, div_mul_eq_mul_div, mul_div_assoc]
  exact hnorm

/-- **Singular integration** (Flajolet–Sedgewick, Theorem VI.9), for `-1 < A`. Let `0 ≤ φ`. If
`g` is holomorphic on `Δ(φ, R)` and `g(z) = O(|1 - z| ^ A)` as `z → 1` in `Δ(φ, R)` with
`-1 < A`, then its integral `∫₀ᶻ g = ∫₀¹ z g(t z) dt` along the segment `[0, z]` satisfies
`∫₀ᶻ g - ∫₀¹ g = O(|1 - z| ^ (A + 1))` as `z → 1` in `Δ(φ, R)`. When `1` is in the closure of
`Δ(φ, R)`, that is for `φ < π` and `1 ≤ R`, the function `g` is integrable on `[0, 1]`
(`TauCeti.intervalIntegrable_of_isBigO_deltaDomain`); otherwise the filter is trivial and the
statement holds vacuously. -/
theorem integral_sub_integral_isBigO_of_isBigO (hφ : 0 ≤ φ)
    (hg : DifferentiableOn ℂ g (deltaDomain φ R))
    (hO : g =O[𝓝[deltaDomain φ R] 1] fun z ↦ ‖1 - z‖ ^ A) (hA : -1 < A) :
    (fun z : ℂ ↦ (∫ t in (0 : ℝ)..1, z * g (t * z)) - ∫ t in (0 : ℝ)..1, g t)
      =O[𝓝[deltaDomain φ R] 1] fun z ↦ ‖1 - z‖ ^ (A + 1) := by
  -- For `π ≤ φ` the domain is empty, and for `R < 1` it stays away from `1`.
  by_cases hφR : φ < π ∧ 1 ≤ R
  swap
  · refine IsBigO.of_bound 0 ?_
    rcases not_and_or.1 hφR with hφπ | hR
    · rw [deltaDomain_eq_empty (not_lt.1 hφπ), nhdsWithin_empty]
      exact eventually_bot
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (ball_mem_nhds (1 : ℂ) (sub_pos.2 (not_le.1 hR)))] with z hz hzb
    rw [mem_ball, dist_eq_norm, norm_sub_rev] at hzb
    have := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one] at this
    linarith [(mem_deltaDomain.1 hz).1]
  obtain ⟨hφπ, hR⟩ := hφR
  obtain ⟨G, hG0, hG⟩ := (Contour.isExactOn_of_starConvex (isOpen_deltaDomain φ R)
    (starConvex_deltaDomain hφ) hg).with_val_at 0 0
  obtain ⟨C, hC, ε, hε, hbd⟩ := exists_bound_of_isBigO hO
  have hint := intervalIntegrable_of_isBigO_deltaDomain hφπ hR hg.continuousOn hO hA
  set δ := min ε 1
  have hδ0 : 0 < δ := lt_min hε one_pos
  refine IsBigO.of_bound (2 * π * C + C / (A + 1)) ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (ball_mem_nhds (1 : ℂ) hδ0)] with z hz hzb
  rw [mem_ball, dist_eq_norm, norm_sub_rev, lt_min_iff] at hzb
  set r := ‖1 - z‖
  have hr0 : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 (mem_deltaDomain.1 hz).2.1.symm)
  rw [integral_mul_eq (starConvex_deltaDomain hφ) hg.continuousOn hG hG0 hz,
    Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _)]
  calc ‖G z - ∫ t in (0 : ℝ)..1, g t‖
        = ‖(G z - G (1 - r)) - ((∫ t in (0 : ℝ)..1, g t) - G (1 - r))‖ := by
        congr 1; ring
    _ ≤ ‖G z - G (1 - r)‖ + ‖(∫ t in (0 : ℝ)..1, g t) - G (1 - r)‖ := norm_sub_le _ _
    _ ≤ 2 * π * C * r ^ (A + 1) + C / (A + 1) * r ^ (A + 1) := by
      gcongr
      · exact norm_sub_le_of_mem_deltaDomain hG hC.le hbd hz hzb.1
      · exact norm_integral_sub_le_of_neg_one_lt hA hφπ hR hg.continuousOn hint hG hG0 hbd hz
          hzb.1 hzb.2.le
    _ = (2 * π * C + C / (A + 1)) * r ^ (A + 1) := by ring

/-- **Singular integration** (Flajolet–Sedgewick, Theorem VI.9). Let `0 ≤ φ < π` and `1 ≤ R`,
and let `g` be holomorphic on `Δ(φ, R)` with `g(z) = O(|1 - z| ^ A)` as `z → 1` in `Δ(φ, R)`,
and write `∫₀ᶻ g = ∫₀¹ z g(t z) dt` for its integral along the segment `[0, z]`.
* If `A < -1`, then `∫₀ᶻ g = O(|1 - z| ^ (A + 1))`.
* If `-1 < A`, then `g` is integrable on `[0, 1]` and `∫₀ᶻ g - ∫₀¹ g = O(|1 - z| ^ (A + 1))`.

Both as `z → 1` in `Δ(φ, R)`. This bundles `TauCeti.integral_isBigO_of_isBigO_of_lt_neg_one`,
`TauCeti.intervalIntegrable_of_isBigO_deltaDomain` and
`TauCeti.integral_sub_integral_isBigO_of_isBigO`. -/
theorem integral_isBigO_of_isBigO (hφ : 0 ≤ φ) (hφπ : φ < π) (hR : 1 ≤ R)
    (hg : DifferentiableOn ℂ g (deltaDomain φ R))
    (hO : g =O[𝓝[deltaDomain φ R] 1] fun z ↦ ‖1 - z‖ ^ A) :
    (A < -1 → (fun z : ℂ ↦ ∫ t in (0 : ℝ)..1, z * g (t * z))
        =O[𝓝[deltaDomain φ R] 1] fun z ↦ ‖1 - z‖ ^ (A + 1)) ∧
    (-1 < A → IntervalIntegrable (fun t : ℝ ↦ g t) volume 0 1 ∧
      (fun z : ℂ ↦ (∫ t in (0 : ℝ)..1, z * g (t * z)) - ∫ t in (0 : ℝ)..1, g t)
        =O[𝓝[deltaDomain φ R] 1] fun z ↦ ‖1 - z‖ ^ (A + 1)) :=
  ⟨integral_isBigO_of_isBigO_of_lt_neg_one hφ hg hO, fun hA ↦
    ⟨intervalIntegrable_of_isBigO_deltaDomain hφπ hR hg.continuousOn hO hA,
      integral_sub_integral_isBigO_of_isBigO hφ hg hO hA⟩⟩

end TauCeti
