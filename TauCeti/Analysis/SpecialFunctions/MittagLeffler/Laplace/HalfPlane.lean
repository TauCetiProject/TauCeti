/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Basic
public import TauCeti.Analysis.SpecialFunctions.MittagLeffler.Basic
import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.LaplaceTransform.Elementary
import TauCeti.Analysis.SpecialFunctions.MittagLeffler.CompletelyMonotone
import TauCeti.Analysis.SpecialFunctions.MittagLeffler.Laplace.Basic

/-!
# The Laplace transform of the relaxation functions on the right half-plane

For `0 < α ≤ 1`, `β > 0` and `c ≥ 0` the Laplace transform

`∫₀^∞ e^(-st) t^(β-1) E_{α,β}(-c t^α) dt = s^(α-β) / (s^α + c)`

converges absolutely and holds on the whole half-plane `Re s > 0`. For a general coefficient `λ` in
place of `-c` the integral converges only for `Re s > |λ|^(1/α)`
(`TauCeti.hasLaplace_rpow_mul_mittagLeffler`).

## Main results

* `TauCeti.norm_mittagLeffler_neg_le_inv_Gamma`: `|E_{α,β}(-x)| ≤ 1 / Γ(β)` for `0 < α ≤ 1`,
  `β ≥ α` and `x ≥ 0`.
* `TauCeti.hasLaplace_rpow_mul_mittagLeffler_neg`: the transform on `Re s > 0`.

## References

* K. Diethelm, *The Analysis of Fractional Differential Equations*, Lecture Notes in Mathematics
  2004, Springer, Berlin, 2010, Theorem 4.5, p. 72 (the formula for `β = 1`).
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace TauCeti

/-- For `0 < α ≤ 1`, `β ≥ α` and `x ≥ 0`, the modulus of `E_{α,β}(-x)` is at most its value
`1 / Γ(β)` at `x = 0`. -/
theorem norm_mittagLeffler_neg_le_inv_Gamma {α β x : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hαβ : α ≤ β)
    (hx : 0 ≤ x) : ‖mittagLeffler α β (-(x : ℂ))‖ ≤ (Real.Gamma β)⁻¹ := by
  have hpos := re_mittagLeffler_pos hα hα1 hαβ (-x)
  rw [Complex.ofReal_neg] at hpos
  rw [← ofReal_re_mittagLeffler α (Complex.ofReal_im β) (by simp : (-(x : ℂ)).im = 0),
    Complex.norm_real, Real.norm_of_nonneg hpos.le]
  exact re_mittagLeffler_neg_le_inv_Gamma hα hα1 hαβ hx

/-- For `0 < α ≤ 1`, `β > 0`, `c ≥ 0` and `Re s > 0`, the Laplace integrand of
`t^(β-1) E_{α,β}(-c t^α)` is integrable on `(0, ∞)`. -/
private theorem integrable_cexp_mul_rpow_mul_mittagLeffler_neg {α β c : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (hβ : 0 < β) (hc : 0 ≤ c) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) •
      ((t : ℂ) ^ ((β : ℂ) - 1) * mittagLeffler α β (-(c * ((t ^ α : ℝ) : ℂ))))) (Ioi 0) := by
  have hpow {w : ℝ} (hw : 0 < w) := (hasLaplace_cpow_sub_one (w := w) (by simpa) hs).integrable
  have hE : Measurable fun t : ℝ ↦ mittagLeffler α ((α + β : ℝ) : ℂ) (-(c * ((t ^ α : ℝ) : ℂ))) :=
    (differentiable_mittagLeffler hα _).continuous.measurable.comp (by fun_prop)
  -- after the first recurrence the Mittag-Leffler factor is bounded
  have h2 := (hpow (add_pos hα hβ)).mul_bdd (c := (Real.Gamma (α + β))⁻¹)
    hE.aestronglyMeasurable <| (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by
      have hx : 0 ≤ c * t ^ α := by positivity
      simpa using norm_mittagLeffler_neg_le_inv_Gamma hα hα1 (by linarith : α ≤ α + β) hx
  refine (((hpow hβ).const_mul (Complex.Gamma β)⁻¹).sub (h2.const_mul (c : ℂ))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hexp : (t : ℂ) ^ (((α + β : ℝ) : ℂ) - 1) = ((t ^ α : ℝ) : ℂ) * (t : ℂ) ^ ((β : ℂ) - 1) := by
    rw [Complex.ofReal_cpow ht.le, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 ht.ne')]
    push_cast
    ring_nf
  simp only [Pi.sub_apply, smul_eq_mul, hexp]
  rw [mittagLeffler_eq_inv_Gamma_add_mul hα (β : ℂ), Complex.ofReal_add]
  ring

/-- For `0 < α ≤ 1`, `β > 0`, `c ≥ 0` and every `s` with `Re s > 0`,
`∫₀^∞ e^(-st) t^(β-1) E_{α,β}(-c t^α) dt = s^(α-β) / (s^α + c)`, and the integral converges
absolutely. -/
theorem hasLaplace_rpow_mul_mittagLeffler_neg {α β c : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β)
    (hc : 0 ≤ c) {s : ℂ} (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ (t : ℂ) ^ ((β : ℂ) - 1) *
      mittagLeffler α β (-(c * ((t ^ α : ℝ) : ℂ)))) s
        (s ^ ((α : ℂ) - β) / (s ^ (α : ℂ) + c)) := by
  set U : Set ℂ := {z | 0 < z.re}
  have hL (z : ℂ) (hz : z ∈ U) :=
    (integrable_cexp_mul_rpow_mul_mittagLeffler_neg hα hα1 hβ hc hz).hasLaplace
  have hslit {z : ℂ} (hz : z ∈ U) : z ∈ Complex.slitPlane := Or.inl hz
  have hne {z : ℂ} (hz : z ∈ U) : z ^ (α : ℂ) + c ≠ 0 := by
    have harg : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (.inl hz)
    have hre : 0 < (z ^ (α : ℂ)).re := by
      rw [Complex.cpow_ofReal_re]
      refine mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 (Complex.slitPlane_ne_zero
        (hslit hz))) _) (Real.cos_pos_of_mem_Ioo (abs_lt.1 ?_))
      rw [abs_mul, abs_of_pos hα]
      exact (mul_le_of_le_one_right (abs_nonneg _) hα1).trans_lt harg
    intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
    linarith
  have hG : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ ((α : ℂ) - β) / (z ^ (α : ℂ) + c)) U :=
    (differentiableOn_id.cpow_const fun _ ↦ hslit).div
      ((differentiableOn_id.cpow_const fun _ ↦ hslit).add_const _) fun _ ↦ hne
  have hconn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  set σ : ℝ := c ^ α⁻¹
  have hσ : 0 ≤ σ := Real.rpow_nonneg hc _
  -- both sides are holomorphic on `Re s > 0` and agree at large real points
  have heq := (differentiableOn_of_hasLaplace_re_gt hL).eqOn_of_frequently_ofReal_eq hG
    (isOpen_lt continuous_const Complex.continuous_re) hconn (t₀ := σ + 1)
    (by simpa [U] using by linarith) (Eventually.frequently ?_)
  · exact HasLaplace.intro (hL s hs).integrable (heq hs)
  filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (lt_add_one σ))] with x hx
  have h := hasLaplace_rpow_mul_mittagLeffler hα (β := β) (by simpa) (-(c : ℂ)) (s := x)
    (by simpa [abs_of_nonneg hc] using hx)
  simp only [neg_mul, sub_neg_eq_add] at h
  exact h.integral_eq

end TauCeti
