/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Sqrt

/-!
# Analytic functions that are even in one variable

An entire function `f` of `(p, t) ∈ V × ℂ`, with `V` a finite-dimensional complex normed space,
that is even in `t` is an entire function of `(p, t²)`: there is an entire `g` on `V × ℂ` with
`g (p, t ^ 2) = f (p, t)`.

## Main results

* `DiffContOnCl.circleIntegral_div_sq_sub_sq_smul`: for `f` holomorphic on the disc `|t| < R` and
  continuous on its closure, and `|r| < R`,
  `∮ t in C(0, R), (t / (t ^ 2 - r ^ 2)) • f t = π i • (f r + f (-r))`.
* `AnalyticOnNhd.exists_comp_sq_eq_of_even`: the factorization through the square.

The function `g` is `(p, s) ↦ f (p, √s)` for any choice of the square root. Near a point with
`|s| < R ^ 2` it is the contour integral `(2 π i)⁻¹ • ∮ t in C(0, R), (t / (t ^ 2 - s)) • f (p, t)`
by the first result, and this integral depends analytically on `(p, s)`.
-/

public section

open Complex Metric Set Filter Topology
open scoped Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Cauchy's formula for the kernel `t / (t ^ 2 - r ^ 2)`.** For `f` holomorphic on the open disc
of radius `R` about `0` and continuous on its closure, and `r` in the open disc,
`∮ t in C(0, R), (t / (t ^ 2 - r ^ 2)) • f t = π i • (f r + f (-r))`. -/
theorem DiffContOnCl.circleIntegral_div_sq_sub_sq_smul {f : ℂ → E} {R : ℝ} {r : ℂ}
    (hf : DiffContOnCl ℂ f (ball 0 R)) (hr : r ∈ ball (0 : ℂ) R) :
    (∮ t in C(0, R), (t / (t ^ 2 - r ^ 2)) • f t) = (π * I : ℂ) • (f r + f (-r)) := by
  have hR : 0 < R := pos_of_mem_ball hr
  have hr' : -r ∈ ball (0 : ℂ) R := by simpa using hr
  have hne : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) R → ∀ t ∈ sphere (0 : ℂ) R, t - w ≠ 0 :=
    fun hw t ht h ↦ (mem_ball.mp hw).ne (sub_eq_zero.mp h ▸ mem_sphere.mp ht)
  have hint : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) R →
      CircleIntegrable (fun t ↦ (t - w)⁻¹ • f t) 0 R := fun hw ↦
    (((continuousOn_id.sub continuousOn_const).inv₀ (hne hw)).smul (hf.continuousOn.mono
      (closure_ball (0 : ℂ) hR.ne' ▸ sphere_subset_closedBall))).circleIntegrable hR.le
  calc (∮ t in C(0, R), (t / (t ^ 2 - r ^ 2)) • f t)
      = ∮ t in C(0, R), (2⁻¹ : ℂ) • ((t - r)⁻¹ • f t + (t - -r)⁻¹ • f t) := by
        refine circleIntegral.integral_congr hR.le fun t ht ↦ ?_
        have h₁ := hne hr t ht
        have h₂ := hne hr' t ht
        have h₃ : t ^ 2 - r ^ 2 ≠ 0 := by
          rw [sq_sub_sq, ← sub_neg_eq_add]
          exact mul_ne_zero h₂ h₁
        rw [← add_smul, smul_smul]
        congr 1
        rw [sub_neg_eq_add] at h₂ ⊢
        field_simp
        ring
    _ = (2⁻¹ : ℂ) • ((2 * π * I : ℂ) • f r + (2 * π * I : ℂ) • f (-r)) := by
        rw [circleIntegral.integral_smul, circleIntegral.integral_add (hint hr) (hint hr'),
          hf.circleIntegral_sub_inv_smul hr, hf.circleIntegral_sub_inv_smul hr']
    _ = (π * I : ℂ) • (f r + f (-r)) := by
        rw [← smul_add, smul_smul]
        congr 1
        ring

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- **An entire function even in one variable is an entire function of its square.** If
`f : V × ℂ → E` is analytic on `V × ℂ` and `f (p, -t) = f (p, t)` for all `p` and `t`, then there
is `g`, analytic on `V × ℂ`, with `g (p, t ^ 2) = f (p, t)` for all `p` and `t`. -/
theorem AnalyticOnNhd.exists_comp_sq_eq_of_even {f : V × ℂ → E} (hf : AnalyticOnNhd ℂ f univ)
    (heven : ∀ p t, f (p, -t) = f (p, t)) :
    ∃ g : V × ℂ → E, AnalyticOnNhd ℂ g univ ∧ ∀ p t, g (p, t ^ 2) = f (p, t) := by
  refine ⟨fun x ↦ f (x.1, sqrt x.2), fun x₀ _ ↦ ?_, fun p t ↦ ?_⟩
  · -- near `x₀`, the function is a contour integral over a circle of radius `R = ‖x₀.2‖ + 1`
    have hR : 0 < ‖x₀.2‖ + 1 := by positivity
    have hx₀ : ‖x₀.2‖ < (‖x₀.2‖ + 1) ^ 2 := by nlinarith [norm_nonneg x₀.2]
    have hU : {x : V × ℂ | ‖x.2‖ < (‖x₀.2‖ + 1) ^ 2} ∈ 𝓝 x₀ :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds hx₀
    have hJ : AnalyticAt ℂ (fun x : V × ℂ ↦ (2 * π * I : ℂ)⁻¹ •
        ∮ t in C(0, ‖x₀.2‖ + 1), (t / (t ^ 2 - x.2)) • f (x.1, t)) x₀ := by
      refine (TauCeti.analyticAt_circleIntegral (c := 0) (R := ‖x₀.2‖ + 1)
        (f := fun y : (V × ℂ) × ℂ ↦ (y.2 / (y.2 ^ 2 - y.1.2)) • f (y.1.1, y.2))
        fun t ht ↦ ?_).const_smul
      have hne : t ^ 2 - x₀.2 ≠ 0 := fun h ↦ hx₀.ne <|
        (congrArg norm (sub_eq_zero.mp h)).symm.trans <| by
          rw [norm_pow, mem_sphere_zero_iff_norm.mp ht, sq_abs]
      have hlin : AnalyticAt ℂ (fun y : (V × ℂ) × ℂ ↦ (y.1.1, y.2)) (x₀, t) :=
        AnalyticAt.prod (f := fun y : (V × ℂ) × ℂ ↦ y.1.1) (analyticAt_fst.comp analyticAt_fst)
          analyticAt_snd
      exact (analyticAt_snd.div ((analyticAt_snd.pow 2).sub (analyticAt_snd.comp analyticAt_fst))
        hne).smul (AnalyticAt.comp (g := f) (f := fun y : (V × ℂ) × ℂ ↦ (y.1.1, y.2))
          (hf _ (mem_univ _)) hlin)
    refine hJ.congr ?_
    filter_upwards [hU] with x hx
    have hr : sqrt x.2 ∈ ball (0 : ℂ) (‖x₀.2‖ + 1) := by
      rw [mem_ball_zero_iff, ← pow_lt_pow_iff_left₀ (norm_nonneg _) hR.le two_ne_zero, ← norm_pow,
        sq_sqrt]
      exact hx
    have hd : DiffContOnCl ℂ (fun t ↦ f (x.1, t)) (ball 0 (‖x₀.2‖ + 1)) :=
      (hf.differentiableOn.comp (f := fun t : ℂ ↦ (x.1, t)) (by fun_prop)
        fun _ _ ↦ mem_univ _).diffContOnCl
    have h := hd.circleIntegral_div_sq_sub_sq_smul hr
    rw [sq_sqrt, heven, ← two_smul ℂ] at h
    have hc : (2 * π * I : ℂ)⁻¹ * (π * I) * 2 = 1 := by
      field_simp
    rw [h, smul_smul, smul_smul, hc, one_smul]
  · dsimp only
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sq_sqrt (t ^ 2)) with h | h
    · rw [h]
    · rw [h, heven]
