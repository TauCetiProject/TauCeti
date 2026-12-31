/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff

/-!
# Differentiating a power series in a parameter

Let `F(t, x) = ∑ xⁿ cₙ(t)` be the sum of a power series in `x` whose coefficients are holomorphic
functions of a parameter `t`. If `F` is jointly continuous, then the series may be differentiated
term by term in `t`: `∂ₜ F(t, x) = ∑ xⁿ cₙ′(t)` on the whole disc of convergence in `x`. No bound
on the coefficients has to be supplied: on a compact set of parameters, Cauchy's estimate on a
circle in `x` bounds all of them geometrically.

This is what computes the parameter derivatives of hypergeometric series, whose sums are known to
be jointly holomorphic, and so the logarithmic solutions of their differential equations.

## Main results

* `TauCeti.hasSum_pow_smul_deriv_of_continuousOn`: term-by-term differentiation in the parameter.
-/

public section

open Filter Metric Set
open scoped Real Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Term-by-term differentiation of a power series in a parameter.** Let `cₙ` be holomorphic on
an open set `U` of parameters, and let `F t x = ∑ xⁿ cₙ(t)` for `t ∈ U` and `‖x‖ < R`. If `F` is
jointly continuous there, then `∑ xⁿ cₙ′(t₀)` converges to the derivative of `t ↦ F t x` at `t₀`,
for every `t₀ ∈ U` and `‖x‖ < R`. -/
theorem hasSum_pow_smul_deriv_of_continuousOn {c : ℕ → ℂ → E} {F : ℂ → ℂ → E} {U : Set ℂ}
    {R : ℝ} (hU : IsOpen U) (hc : ∀ n, DifferentiableOn ℂ (c n) U)
    (hF : ContinuousOn (Function.uncurry F) (U ×ˢ ball 0 R))
    (hsum : ∀ t ∈ U, ∀ x ∈ ball (0 : ℂ) R, HasSum (fun n ↦ x ^ n • c n t) (F t x))
    {t₀ x : ℂ} (ht₀ : t₀ ∈ U) (hx : x ∈ ball (0 : ℂ) R) :
    HasSum (fun n ↦ x ^ n • deriv (c n) t₀) (deriv (fun t ↦ F t x) t₀) := by
  obtain ⟨r, hxr, hrR⟩ := exists_between (mem_ball_zero_iff.1 hx)
  have hr : 0 < r := (norm_nonneg x).trans_lt hxr
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds ht₀)
  -- `F` is bounded on a compact product, so Cauchy's estimate bounds the coefficients uniformly.
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t₀ ε).prod (isCompact_sphere (0 : ℂ) r)
    ).exists_bound_of_continuousOn (hF.mono (prod_mono hεU
      (sphere_subset_closedBall.trans (closedBall_subset_ball hrR))))
  have hbound (n : ℕ) (t : ℂ) (ht : t ∈ ball t₀ ε) :
      ‖x ^ n • c n t‖ ≤ C * (‖x‖ / r) ^ n := by
    have ht' : t ∈ closedBall t₀ ε := ball_subset_closedBall ht
    have h := norm_mul_abs_pow_le_integral_norm_circleMap (by rwa [abs_of_pos hr])
      (hsum t (hεU ht')) n
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π)
      (f := fun θ ↦ ‖F t (circleMap 0 r θ)‖) (C := C) fun θ _ ↦ by
        simpa only [norm_norm, Function.uncurry_apply_pair] using
          hC (t, circleMap 0 r θ) ⟨ht', circleMap_mem_sphere 0 hr.le θ⟩
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at hint
    have hcn : ‖c n t‖ * r ^ n ≤ C := by
      rw [abs_of_pos hr] at h
      calc ‖c n t‖ * r ^ n ≤ (2 * π)⁻¹ * (C * (2 * π)) :=
            h.trans (by gcongr; exact (Real.le_norm_self _).trans hint)
        _ = C := by field_simp
    calc ‖x ^ n • c n t‖ = ‖c n t‖ * r ^ n * (‖x‖ / r) ^ n := by
          rw [norm_smul, norm_pow, div_pow]
          field_simp
      _ ≤ C * (‖x‖ / r) ^ n := by gcongr
  have hgeom : Summable fun n ↦ C * (‖x‖ / r) ^ n :=
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hr).2 hxr)).mul_left C
  have h := Complex.hasSum_deriv_of_summable_norm hgeom
    (fun n ↦ ((hc n).mono (ball_subset_closedBall.trans hεU)).const_smul (x ^ n)) isOpen_ball
    hbound (mem_ball_self hε)
  have hev : (fun t ↦ ∑' n, x ^ n • c n t) =ᶠ[𝓝 t₀] fun t ↦ F t x :=
    eventually_of_mem (hU.mem_nhds ht₀) fun t ht ↦ (hsum t ht x hx).tsum_eq
  simpa only [Pi.smul_def, hev.deriv_eq, deriv_fun_const_smul_field] using h

end TauCeti
