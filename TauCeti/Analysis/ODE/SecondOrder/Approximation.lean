/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.SecondOrder.Operator
import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Analysis.ODE.ScalarLinear.TerminalValue

/-!
# Approximation by solutions of a second-order equation

For continuous `a` and `ψ`, `exists_contDiff_two_and_abs_deriv_le` solves the mixed boundary
problem `ε U'' + a U' = a ψ` with prescribed `U 1` and `U' 0 = 0` for `ε > 0`.
Taking `ψ = v'`, `exists_forall_exists_contDiff_two_approx` gives a uniform approximation
of a `C¹` function `v` on `[0, 1]` when `a` is positive there with bounded interior derivative.
-/

public section

open Set

namespace TauCeti

/-- For continuous `a` and `ψ` and `ε > 0`, there is a `C²` solution `U` of `ε U'' + a U' = a ψ`
with `U 1 = y` and `U' 0 = 0`. Its derivative `p`
is bounded on `[0, 1]` by any bound of `ψ` there, when `a ≥ 0` on `[0, 1]`. -/
theorem exists_contDiff_two_and_abs_deriv_le {ε S : ℝ} {a ψ : ℝ → ℝ} (hε : 0 < ε)
    (ha : Continuous a) (ha0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ a x) (hψ : Continuous ψ)
    (hS : ∀ x ∈ Icc (0 : ℝ) 1, |ψ x| ≤ S) (y : ℝ) :
    ∃ U p : ℝ → ℝ, ContDiff ℝ 2 U ∧ U 1 = y ∧ p 0 = 0 ∧ (∀ x, HasDerivAt U (p x) x) ∧
      (∀ x, HasDerivAt p (a x * (ψ x - p x) / ε) x) ∧ ∀ x ∈ Icc (0 : ℝ) 1, |p x| ≤ S := by
  obtain ⟨p, hp0, hp⟩ : ∃ p : ℝ → ℝ, p 0 = 0 ∧ ∀ x, HasDerivAt p (a x * (ψ x - p x) / ε) x :=
    ⟨fun x ↦ Real.exp (∫ s in x..0, a s / ε) • (0 : ℝ) -
        ∫ r in x..0, Real.exp (∫ s in x..r, a s / ε) • (a r * ψ r / ε), by simp, fun x ↦
      (hasDerivAt_exp_integral_smul_sub_integral ordConnected_univ
        (ha.div_const ε).continuousOn ((ha.fun_mul hψ).div_const ε).continuousOn (mem_univ 0) 0
        Filter.univ_mem).congr_deriv (by rw [smul_eq_mul]; ring)⟩
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun x ↦ (hp x).continuousAt
  have hU (x : ℝ) : HasDerivAt (fun x ↦ y + ∫ s in (1 : ℝ)..x, p s) (p x) x :=
    (hpc.integral_hasStrictDerivAt 1 x).hasDerivAt.const_add _
  refine ⟨_, p, ?_, by simp, hp0, hU, hp, fun x hx ↦ ?_⟩
  · have hp1 : ContDiff ℝ 1 p := contDiff_one_iff_deriv.2 ⟨fun x ↦ (hp x).differentiableAt, by
      rw [funext fun x ↦ (hp x).deriv]; fun_prop⟩
    rw [← one_add_one_eq_two, contDiff_succ_iff_deriv, funext fun x ↦ (hU x).deriv]
    exact ⟨fun x ↦ (hU x).differentiableAt, by simp, hp1⟩
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS x hx)
  have hsub : Ioo 0 x ⊆ Icc (0 : ℝ) 1 := fun t ht ↦ ⟨ht.1.le, ht.2.le.trans hx.2⟩
  have h := abs_sub_mul_exp_le_of_abs_mul_deriv_add_mul_le hε hx.1 (w := p) (v := fun _ ↦ S)
    hpc.continuousOn continuousOn_const ha.continuousOn
    (ha.intervalIntegrable 0 x) (fun t _ ↦ hp t) (fun t _ ↦ hasDerivAt_const t S) fun t ht ↦ by
      have heq : ε * (a t * (ψ t - p t) / ε) + a t * p t = a t * ψ t := by field_simp; ring
      rw [heq, abs_mul, abs_of_nonneg (ha0 t (hsub ht)), mul_zero, zero_add]
      exact mul_le_mul_of_nonneg_left (hS t (hsub ht)) (ha0 t (hsub ht))
  rw [hp0, zero_mul, sub_zero] at h
  exact h.trans (sub_le_self _ (by positivity))

/-- **A `C²` approximation of a `C¹` function.** Let `v` be `C¹`, and let `a` be continuous with
`a > 0` on `[0, 1]` and bounded derivative on `(0, 1)`. There is a constant `H` such that for every
`ε > 0` some `C²` function `U` satisfies `ε U'' + a U' = a v'` on `ℝ` and `|U - v| ≤ ε H` on
`[0, 1]`. -/
theorem exists_forall_exists_contDiff_two_approx {a v : ℝ → ℝ} (ha : Continuous a)
    (ha0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 < a x)
    (ha' : ∃ D, ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ a x ∧ |deriv a x| ≤ D)
    (hv : ContDiff ℝ 1 v) :
    ∃ H : ℝ, ∀ ε : ℝ, 0 < ε → ∃ U : ℝ → ℝ, ContDiff ℝ 2 U ∧
      (∀ (b : ℝ → ℝ) (x : ℝ), bvpOperator ε a b U x = a x * deriv v x + b x * U x) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, |U x - v x| ≤ ε * H := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨1, h1⟩ ha.continuousOn
  have hβ := ha0 x₀ hx₀
  set β := a x₀
  obtain ⟨D, ha'⟩ := ha'
  have hD : 0 ≤ D := (abs_nonneg _).trans (ha' 2⁻¹ ⟨by norm_num, by norm_num⟩).2
  obtain ⟨S, hS⟩ := isCompact_Icc.exists_bound_of_continuousOn hv.continuous_deriv_one.continuousOn
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 1 h1)
  refine ⟨S / β + S * D / β ^ 2 + S / β, fun ε hε ↦ ?_⟩
  obtain ⟨U, p, hU2, hU1, -, hU, hp, hpS⟩ := exists_contDiff_two_and_abs_deriv_le hε ha
    (fun x hx ↦ (ha0 x hx).le) hv.continuous_deriv_one
    (by simpa only [Real.norm_eq_abs] using hS) (v 1)
  refine ⟨U, hU2, fun b x ↦ ?_, fun x hx ↦ ?_⟩
  · rw [bvpOperator_eq_of_hasDerivAt (.of_forall hU) (hp x)]
    field_simp
    ring
  have hpa (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : |ε * (p y / a y)| ≤ ε * (S / β) := by
    rw [abs_mul, abs_of_pos hε, abs_div, abs_of_pos (ha0 y hy)]
    exact mul_le_mul_of_nonneg_left (div_le_div₀ hS0 (hpS y hy) hβ (hmin hy)) hε.le
  -- `U - v + ε p / a` has the derivative `-ε p a' / a²`, of order `ε`.
  obtain ⟨d, hd, hdx⟩ := exists_mem_sub_eq_mul_sub_of_hasDerivAt
    (f := fun y ↦ U y - v y + ε * (p y / a y))
    (nonempty_Icc.2 (neg_le_self (by positivity : 0 ≤ ε * (S * D / β ^ 2))))
    ((hU2.continuous.sub hv.continuous).continuousOn.add
      (((HasDerivAt.continuousOn fun y _ ↦ hp y).div ha.continuousOn
        fun y hy ↦ (ha0 y hy).ne').const_mul ε))
    (fun y hy ↦ by
      have hy' := Ioo_subset_Icc_self hy
      have hay := ha0 y hy'
      have hq : HasDerivAt (fun y ↦ p y / a y) _ y := (hp y).div (ha' y hy).1.hasDerivAt hay.ne'
      refine ⟨-(ε * (p y * deriv a y / a y ^ 2)), abs_le.1 ?_,
        (((hU y).fun_sub (hv.differentiable one_ne_zero y).hasDerivAt).fun_add
          (hq.const_mul ε)).congr_deriv (by field_simp; ring)⟩
      rw [abs_neg, abs_mul, abs_of_pos hε, abs_div, abs_mul, abs_of_pos (pow_pos hay 2)]
      gcongr
      exacts [hpS y hy', (ha' y hy).2, hmin hy']) hx h1
  have hd' : |d * (1 - x)| ≤ ε * (S * D / β ^ 2) := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hx.2)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith [hx.1])).trans (abs_le.2 hd)
  have heq : U x - v x = ε * (p 1 / a 1) - d * (1 - x) - ε * (p x / a x) := by linarith
  rw [heq, mul_add, mul_add]
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (hpa 1 h1) hd'))
    (hpa x hx))

end TauCeti
