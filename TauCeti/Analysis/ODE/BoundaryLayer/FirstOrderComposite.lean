/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.BoundaryLayer.OuterExpansion
public import TauCeti.Analysis.ODE.SecondOrder.Operator
import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Analysis.ODE.ScalarLinear.TerminalValue
import TauCeti.Analysis.ODE.SecondOrder.Comparison
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Topology.Order.ProjIcc

/-!
# The first-order composite approximation of a two-point boundary value problem

Consider `ε u'' + a u' + b u = f` on `(0, 1)`, `u 0 = A₀`, `u 1 = A₁`, with `a > 0` on `[0, 1]`, so
that the boundary layer sits at `0`. The outer solution `u₀ = outerCoeff a b f A₁ 0` solves the
reduced equation `a u₀' + b u₀ = f` with `u₀ 1 = A₁`, and in general misses the value `A₀` at `0`.
The composite approximation adds the leading inner term:

`u₀ x + (A₀ - u₀ 0) e^{-a(0) x/ε}`.

We prove that it is within `K ε` of every solution, uniformly on `[0, 1]`, for all sufficiently
small `ε > 0`, with `K` depending on the data only. The coefficient `b` may have either sign, and
`b` and `f` are only assumed continuous on `[0, 1]`; `a` is continuous on `[0, 1]` with a bounded
derivative on `(0, 1)`.

## Main results

* `TauCeti.abs_sub_firstOrderComposite_le`: the uniform `O(ε)` bound.

## References

* R. E. O'Malley, Jr., *Singular Perturbation Methods for Ordinary Differential Equations*, Applied
  Mathematical Sciences 89, Springer, 1991, §3A, pp. 93–98 (for smooth data).
* M. H. Holmes, *Introduction to Perturbation Methods*, 2nd ed., Texts in Applied Mathematics 20,
  Springer, 2013, §2.2, (2.16), p. 63 (an example).
* H.-G. Roos, M. Stynes and L. Tobiska, *Robust Numerical Methods for Singularly Perturbed
  Differential Equations*, 2nd ed., Springer, 2008, Part I, §1.1.1, Theorem 1.4, pp. 14–15.
-/

public section

open Set

namespace TauCeti

/-- The `C²` solution `U` of `ε U'' + a U' = a ψ` with `U 1 = y` and `U' 0 = 0`. Its derivative `p`
is bounded on `[0, 1]` by any bound of `ψ` there, when `a ≥ 0` on `[0, 1]`. -/
private theorem exists_contDiff_two_and_abs_deriv_le {ε S : ℝ} {a ψ : ℝ → ℝ} (hε : 0 < ε)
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
private theorem exists_forall_exists_contDiff_two_approx {a v : ℝ → ℝ} (ha : Continuous a)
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
    (fun x hx ↦ (ha0 x hx).le) hv.continuous_deriv_one hS (v 1)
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

/-- There is a constant `H` such that for every `ε > 0` some `C²` function `U` is within `ε H` of
the outer solution `u₀` on `[0, 1]` and satisfies `ε U'' + a U' + b U = f + b (U - u₀)` on
`(0, 1)`. -/
private theorem exists_forall_exists_approx_outerCoeff {a b f : ℝ → ℝ}
    (ha : ContinuousOn a (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1)) (hf : ContinuousOn f (Icc 0 1))
    (ha' : ∃ D, ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ a x ∧ |deriv a x| ≤ D)
    (ha0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 < a x) (β : ℝ) :
    ∃ H : ℝ, ∀ ε : ℝ, 0 < ε → ∃ U : ℝ → ℝ, ContDiff ℝ 2 U ∧
      (∀ x ∈ Ioo (0 : ℝ) 1,
        bvpOperator ε a b U x = f x + b x * (U x - outerCoeff a b f β 0 x)) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, |U x - outerCoeff a b f β 0 x| ≤ ε * H := by
  -- Extend the data continuously to the line; this does not change the outer solution on `[0, 1]`.
  obtain ⟨r, hr, hrI, hfix⟩ := exists_continuous_retraction_Icc (zero_le_one' ℝ)
  have hae : Continuous (a ∘ r) := ha.comp_continuous hr hrI
  have hbe : Continuous (b ∘ r) := hb.comp_continuous hr hrI
  have hfe : Continuous (f ∘ r) := hf.comp_continuous hr hrI
  have heq (g : ℝ → ℝ) : EqOn g (g ∘ r) (Icc 0 1) := fun x hx ↦ by
    rw [Function.comp_apply, hfix hx]
  have hne (x : ℝ) (_ : x ∈ univ) : (a ∘ r) x ≠ 0 := (ha0 _ (hrI x)).ne'
  have hv : EqOn (outerCoeff a b f β 0) (outerCoeff (a ∘ r) (b ∘ r) (f ∘ r) β 0) (Icc 0 1) :=
    outerCoeff_zero_congr ordConnected_Icc (right_mem_Icc.2 zero_le_one) (heq a) (heq b) (heq f) β
  have hvC : ContDiff ℝ 1 (outerCoeff (a ∘ r) (b ∘ r) (f ∘ r) β 0) := by
    have := contDiffOn_outerCoeff (β := β) (m := 0) (k := 0) isOpen_univ ordConnected_univ
      (mem_univ 1) hne (by simpa using hae) (by simpa using hbe) (by simpa using hfe)
    simpa [contDiffOn_univ] using this
  obtain ⟨D, ha'⟩ := ha'
  obtain ⟨H, hH⟩ := exists_forall_exists_contDiff_two_approx hae (fun x _ ↦ ha0 _ (hrI x))
    ⟨D, fun x hx ↦ by
      have h := (heq a).eventuallyEq_of_mem (Icc_mem_nhds hx.1 hx.2)
      exact ⟨(ha' x hx).1.congr_of_eventuallyEq h.symm, h.deriv_eq ▸ (ha' x hx).2⟩⟩ hvC
  refine ⟨H, fun ε hε ↦ ?_⟩
  obtain ⟨U, hU, hLU, hUv⟩ := hH ε hε
  refine ⟨U, hU, fun x hx ↦ ?_, fun x hx ↦ by rw [hv hx]; exact hUv x hx⟩
  have hx' := Ioo_subset_Icc_self hx
  have h := hLU b x
  have h₂ := mul_deriv_outerCoeff_zero_add (β := β) ordConnected_univ (mem_univ 1) hne
    hae.continuousOn hbe.continuousOn hfe.continuousOn (x := x) Filter.univ_mem
  rw [bvpOperator_def, ← heq a hx'] at h
  rw [← heq a hx', ← heq b hx', ← heq f hx'] at h₂
  rw [bvpOperator_def, h, hv hx']
  linear_combination h₂

/-- The residual of the leading inner term `e^{-a(0) x/ε}` is `O(1)` with a layer factor: if
`a 0 ≥ β > 0`, `|a x - a 0| ≤ D x` and `|b x| ≤ B` at a point `x > 0`, it is at most
`(2 a(0) D / β + B) e^{-β x/(2 ε)}`. -/
private theorem abs_bvpOperator_exp_neg_mul_div_le {ε β B D x : ℝ} {a b : ℝ → ℝ} (hε : 0 < ε)
    (hβ : 0 < β) (h0 : β ≤ a 0) (hx : 0 < x) (hax : |a x - a 0| ≤ D * x) (hbx : |b x| ≤ B) :
    |bvpOperator ε a b (fun y ↦ Real.exp (-(a 0) * y / ε)) x| ≤
      (2 * a 0 * D / β + B) * Real.exp (-(β / (2 * ε)) * x) := by
  have ha0 : 0 < a 0 := hβ.trans_le h0
  have hB : 0 ≤ B := (abs_nonneg _).trans hbx
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hax) hx
  set e := Real.exp (-(β / (2 * ε)) * x)
  have he : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (by
    rw [neg_mul]; exact neg_nonpos.2 (by positivity))
  have hz : Real.exp (-(a 0) / ε * x + 0) ≤ e * e := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_right h0 (show 0 ≤ x / ε by positivity)
    linear_combination this
  -- `t e^{-t} ≤ 1` at `t = β x / (2 ε)`.
  have ht : β / (2 * ε) * x * e ≤ 1 := by
    have := (Real.mul_exp_neg_le_exp_neg_one (β / (2 * ε) * x)).trans
      (Real.exp_le_one_iff.2 (by norm_num))
    rwa [← neg_mul] at this
  have hcoef : ε * (-(a 0) / ε) ^ 2 + a x * (-(a 0) / ε) + b x =
      b x - a 0 / ε * (a x - a 0) := by field_simp; ring
  rw [funext fun y ↦ show Real.exp (-(a 0) * y / ε) = Real.exp (-(a 0) / ε * y + 0) by ring_nf,
    bvpOperator_exp, hcoef, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h₁ : |b x - a 0 / ε * (a x - a 0)| ≤ B + a 0 / ε * (D * x) := by
    refine (abs_sub _ _).trans (add_le_add hbx ?_)
    rw [abs_mul, abs_of_pos (div_pos ha0 hε)]
    gcongr
  calc |b x - a 0 / ε * (a x - a 0)| * Real.exp (-(a 0) / ε * x + 0)
      ≤ (B + a 0 / ε * (D * x)) * (e * e) := by gcongr
    _ = B * e * e + 2 * a 0 * D / β * (β / (2 * ε) * x * e) * e := by field_simp
    _ ≤ B * e * 1 + 2 * a 0 * D / β * 1 * e := by gcongr
    _ = _ := by ring

/-- The residual of the error `u - U - c e^{-a(0) x/ε}`, where `u` solves the equation and `U`
solves it up to a term of size `|b| δ`. -/
private theorem abs_bvpOperator_error_le {ε β B D δ c x : ℝ} {a b f u v U : ℝ → ℝ} (hε : 0 < ε)
    (hβ : 0 < β) (h0 : β ≤ a 0) (hx : 0 < x) (hax : |a x - a 0| ≤ D * x)
    (hbx : |b x| ≤ B) (hU : ContDiffAt ℝ 2 U x) (hUv : |U x - v x| ≤ δ)
    (hLU : bvpOperator ε a b U x = f x + b x * (U x - v x)) (hu : ContDiffAt ℝ 2 u x)
    (hLu : bvpOperator ε a b u x = f x) :
    |bvpOperator ε a b (u - U - c • fun y ↦ Real.exp (-(a 0) * y / ε)) x| ≤
      B * δ + |c| * (2 * a 0 * D / β + B) * Real.exp (-(β / (2 * ε)) * x) := by
  have huU : ContDiffAt ℝ 2 (u - U) x := hu.sub hU
  have hres : bvpOperator ε a b (u - U - c • fun y ↦ Real.exp (-(a 0) * y / ε)) x =
      -(b x * (U x - v x)) - c * bvpOperator ε a b (fun y ↦ Real.exp (-(a 0) * y / ε)) x := by
    rw [bvpOperator_sub huU (by fun_prop), bvpOperator_sub hu hU, bvpOperator_const_smul, hLu, hLU]
    ring
  rw [hres, mul_assoc]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_neg, abs_mul]
    exact mul_le_mul hbx hUv (abs_nonneg _) ((abs_nonneg _).trans hbx)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_bvpOperator_exp_neg_mul_div_le hε hβ h0 hx hax hbx) (abs_nonneg _)

/-- The composite estimate for one value of `ε`, through a `C²` function `U` that is within `δ` of
the outer solution `v` and solves the equation up to the term `b (U - v)`. -/
private theorem abs_sub_composite_le {ε β B D δ : ℝ} {a b f u v U : ℝ → ℝ} (hε : 0 < ε)
    (hβ : 0 < β) (hsmall : ε ≤ β ^ 2 / (2 * (B + 1) ^ 2))
    (haβ : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ a x) (haD : ∀ x ∈ Icc (0 : ℝ) 1, |a x - a 0| ≤ D * x)
    (hbB : ∀ x ∈ Icc (0 : ℝ) 1, |b x| ≤ B) (hU : ContDiff ℝ 2 U)
    (hUv : ∀ x ∈ Icc (0 : ℝ) 1, |U x - v x| ≤ δ)
    (hLU : ∀ x ∈ Ioo (0 : ℝ) 1, bvpOperator ε a b U x = f x + b x * (U x - v x))
    (hu : ContinuousOn u (Icc 0 1)) (hu' : ∀ x ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 u x)
    (hLu : ∀ x ∈ Ioo (0 : ℝ) 1, bvpOperator ε a b u x = f x) (h1 : u 1 = v 1) :
    ∀ x ∈ Icc (0 : ℝ) 1, |u x - v x - (u 0 - v 0) * Real.exp (-(a 0) * x / ε)| ≤
      δ + (Real.exp ((B + 1) / β) * (δ + |u 0 - v 0| * (ε / β) + 2 * (B * δ)) +
        8 * ε / β ^ 2 * (|u 0 - v 0| * (2 * a 0 * D / β + B))) := by
  set c := u 0 - v 0 with hc
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hUv 0 h0I)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hbB 0 h0I)
  have hD : 0 ≤ D := by simpa using (abs_nonneg _).trans (haD 1 h1I)
  have ha0 : 0 < a 0 := hβ.trans_le (haβ 0 h0I)
  let z : ℝ → ℝ := fun y ↦ Real.exp (-(a 0) * y / ε)
  have hcz : ContDiff ℝ 2 (c • z) := by fun_prop
  -- The error `w` against `U` and its boundary values.
  let w : ℝ → ℝ := u - U - c • z
  have hw (y : ℝ) : w y = u y - U y - c * z y := by
    simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hw0 : |w 0| ≤ δ + |c| * (ε / β) := by
    rw [hw, show u 0 - U 0 - c * z 0 = -(U 0 - v 0) by simp [z, hc], abs_neg]
    exact (hUv 0 h0I).trans (le_add_of_nonneg_right (by positivity))
  have hw1 : |w 1| ≤ δ + |c| * (ε / β) := by
    have hz1 : z 1 ≤ ε / β := by
      have := exp_neg_le_factorial_div_pow (div_pos ha0 hε) 1
      simp only [Nat.factorial_one, Nat.cast_one, pow_one, one_div_div] at this
      simp only [z, mul_one, neg_div]
      exact this.trans (div_le_div_of_nonneg_left hε.le hβ (haβ 0 h0I))
    rw [hw, h1]
    refine (abs_sub _ _).trans (add_le_add (abs_sub_comm (U 1) _ ▸ hUv 1 h1I) ?_)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left hz1 (abs_nonneg _)
  intro x hx
  have h := abs_le_of_convection_of_small_of_layer (w := w) (P := B * δ)
    (Q := |c| * (2 * a 0 * D / β + B)) hε hβ
    (fun y hy ↦ haβ y (Ioo_subset_Icc_self hy)) hB
    (fun y hy ↦ (le_abs_self _).trans (hbB y (Ioo_subset_Icc_self hy))) hsmall
    (by positivity) (by positivity) ((hu.sub hU.continuous.continuousOn).sub
      hcz.continuous.continuousOn)
    (fun y hy ↦ ((hu' y hy).sub hU.contDiffAt).sub hcz.contDiffAt)
    (fun y hy ↦ by
      have hy' := Ioo_subset_Icc_self hy
      rw [sub_zero]
      exact abs_bvpOperator_error_le hε hβ (haβ 0 h0I) hy.1 (haD y hy') (hbB y hy')
        hU.contDiffAt (hUv y hy') (hLU y hy) (hu' y hy) (hLu y hy)) x hx
  have hE : Real.exp ((B + 1) / β * (1 - x)) ≤ Real.exp ((B + 1) / β) :=
    Real.exp_le_exp.2 (mul_le_of_le_one_right (by positivity) (by linarith [hx.1]))
  have hL1 : Real.exp (-(β / (2 * ε)) * (x - 0)) ≤ 1 := Real.exp_le_one_iff.2 (by
    rw [sub_zero, neg_mul]; exact neg_nonpos.2 (mul_nonneg (by positivity) hx.1))
  have heq : u x - v x - c * Real.exp (-(a 0) * x / ε) = U x - v x + w x := by
    rw [hw]; ring
  rw [heq]
  refine (abs_add_le _ _).trans (add_le_add (hUv x hx) (h.trans (add_le_add ?_ ?_)))
  · have := max_le hw0 hw1
    gcongr
  · exact mul_le_of_le_one_right (by positivity) hL1

/-- **The first-order composite approximation.** Let `a`, `b`, `f` be continuous on `[0, 1]`, with
`a > 0` on `[0, 1]` and `a` differentiable on `(0, 1)` with bounded derivative, and let
`u₀ = outerCoeff a b f A₁ 0` be the outer solution. There are `K` and `ε₀ > 0` such that for
`0 < ε < ε₀` every `u`, continuous on `[0, 1]` and `C²` on `(0, 1)`, with
`ε u'' + a u' + b u = f` on `(0, 1)`, `u 0 = A₀` and `u 1 = A₁` satisfies
`|u x - u₀ x - (A₀ - u₀ 0) e^{-a(0) x/ε}| ≤ K ε` on `[0, 1]`. -/
theorem abs_sub_firstOrderComposite_le {A₀ A₁ : ℝ} {a b f : ℝ → ℝ}
    (ha : ContinuousOn a (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1)) (hf : ContinuousOn f (Icc 0 1))
    (ha' : ∃ D, ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ a x ∧ |deriv a x| ≤ D)
    (ha0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 < a x) :
    ∃ K ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ u : ℝ → ℝ, ContinuousOn u (Icc 0 1) →
      (∀ x ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 u x) →
      (∀ x ∈ Ioo (0 : ℝ) 1, bvpOperator ε a b u x = f x) → u 0 = A₀ → u 1 = A₁ →
      ∀ x ∈ Icc (0 : ℝ) 1, |u x - outerCoeff a b f A₁ 0 x -
        (A₀ - outerCoeff a b f A₁ 0 0) * Real.exp (-(a 0) * x / ε)| ≤ K * ε := by
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨H, hH⟩ := exists_forall_exists_approx_outerCoeff ha hb hf ha' ha0 A₁
  obtain ⟨D, ha'⟩ := ha'
  have hD : 0 ≤ D := (abs_nonneg _).trans (ha' 2⁻¹ ⟨by norm_num, by norm_num⟩).2
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, h0I⟩ ha
  have hβ : 0 < a x₀ := ha0 x₀ hx₀
  obtain ⟨B, hbB⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  simp only [Real.norm_eq_abs] at hbB
  have hB : 0 ≤ B := (abs_nonneg _).trans (hbB 0 h0I)
  have haD (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |a x - a 0| ≤ D * x := by
    obtain ⟨d, hd, hdx⟩ := exists_mem_sub_eq_mul_sub_of_hasDerivAt (nonempty_Icc.2 (neg_le_self hD))
      ha (fun y hy ↦ ⟨_, abs_le.1 (ha' y hy).2, (ha' y hy).1.hasDerivAt⟩) h0I hx
    rw [hdx, sub_zero, abs_mul, abs_of_nonneg hx.1]
    exact mul_le_mul_of_nonneg_right (abs_le.2 hd) hx.1
  set β := a x₀
  set c := A₀ - outerCoeff a b f A₁ 0 0 with hc
  refine ⟨H + (Real.exp ((B + 1) / β) * (H + |c| * (1 / β) + 2 * (B * H)) +
    8 / β ^ 2 * (|c| * (2 * a 0 * D / β + B))), β ^ 2 / (2 * (B + 1) ^ 2), by positivity,
    fun ε hε u hu hu' hL hu0 hu1 x hx ↦ ?_⟩
  obtain ⟨U, hU, hLU, hUv⟩ := hH ε hε.1
  have h := abs_sub_composite_le hε.1 hβ hε.2.le (fun y hy ↦ hmin hy) haD hbB hU hUv hLU
    hu hu' hL (by rw [hu1, outerCoeff_zero_apply_one]) x hx
  rw [hu0, ← hc] at h
  exact h.trans_eq (by ring)

end TauCeti
