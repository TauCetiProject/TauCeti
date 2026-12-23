/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Robin.Form
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive
import TauCeti.Analysis.ODE.Sturm
import TauCeti.Analysis.PDE.Neumann.Interval
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.L2Space.Integral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Eigenfunctions of the Robin problem on an interval

A Robin eigensolution on `[0, L]` for the data `μ, ν` and the eigenvalue `lam` is a `C²` function
`u : ℝ → ℝ` with

`-u'' = lam u` on `[0, L]`, `u'(0) = μ u(0)` and `u'(L) = ν u(L)`.

This file shows that these are exactly the solutions of the weak eigenvalue problem for the Robin
form `TauCeti.robinForm`: a class `U ∈ H¹(0, L)` satisfies `q(U, w) = lam ⟪U, w⟫` for every
`w ∈ H¹(0, L)` if and only if its value is almost everywhere equal to a Robin eigensolution
(`TauCeti.exists_isRobinEigensolution_iff`).

From classical to weak, one integration gives `u'(x) = μ u(0) - ∫₀ˣ lam u`, and the integration by
parts `TauCeti.W1p.setIntegral_sub_intervalIntegral_mul_gradient_eq` applies to this flux.
Conversely, the weak equation for `U` is a weak Neumann problem with right-hand side `lam U` and
boundary data given by the values of `U`; its solutions are the double primitives of
`TauCeti.PDE.forall_setIntegral_gradient_mul_gradient_eq_iff_Ioo`, and these are `C²`.

## Main declarations

* `TauCeti.IsRobinEigensolution`: the classical eigenvalue problem.
* `TauCeti.IsRobinEigensolution.robinForm_eq`, `TauCeti.exists_isRobinEigensolution_iff`: the weak
  form of the problem.
* `TauCeti.IsRobinEigensolution.integral_mul_eq_zero`: eigensolutions with distinct eigenvalues are
  orthogonal in `L²(0, L)`.
* `TauCeti.IsRobinEigensolution.apply_zero_mul_eq`: the eigenvalues are simple, since the value at
  `0` and the condition there determine an eigensolution on `[0, L]`.
* `TauCeti.isRobinEigensolution_exp`: for `μ = ν = c`, the function `exp (c x)` is an eigensolution
  with eigenvalue `-c²`.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Sections 8.4 and 8.6 (weak and classical solutions on an interval, Sturm–Liouville
  eigenfunctions).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {L μ ν lam : ℝ}

/-- A classical solution of the Robin eigenvalue problem on `[0, L]`: a `C²` function `u` on `ℝ`
with `-u'' = lam u` on `[0, L]`, `u'(0) = μ u(0)` and `u'(L) = ν u(L)`. The zero function is
allowed, so `lam` is an eigenvalue only if there is an eigensolution that is nonzero on `[0, L]`. -/
structure IsRobinEigensolution (L μ ν lam : ℝ) (u : ℝ → ℝ) : Prop where
  /-- The function is twice continuously differentiable on the whole line. -/
  contDiff : ContDiff ℝ 2 u
  /-- The differential equation `u'' = -lam u` on `[0, L]`. -/
  iteratedDeriv_two : ∀ x ∈ Icc 0 L, iteratedDeriv 2 u x = -(lam * u x)
  /-- The Robin condition at the left end. -/
  deriv_zero : deriv u 0 = μ * u 0
  /-- The Robin condition at the right end. -/
  deriv_right : deriv u L = ν * u L

namespace IsRobinEigensolution

variable {u v : ℝ → ℝ} {lam' : ℝ}

/-- A constant multiple of a Robin eigensolution is a Robin eigensolution. -/
theorem const_mul (h : IsRobinEigensolution L μ ν lam u) (a : ℝ) :
    IsRobinEigensolution L μ ν lam fun x ↦ a * u x := by
  refine ⟨contDiff_const.mul h.contDiff, fun x hx ↦ ?_, ?_, ?_⟩
  · rw [iteratedDeriv_const_mul_field, h.iteratedDeriv_two x hx]
    ring
  · rw [deriv_const_mul_field, h.deriv_zero]
    ring
  · rw [deriv_const_mul_field, h.deriv_right]
    ring

/-- The sum of two Robin eigensolutions with the same eigenvalue is a Robin eigensolution. -/
theorem add (h : IsRobinEigensolution L μ ν lam u) (h' : IsRobinEigensolution L μ ν lam v) :
    IsRobinEigensolution L μ ν lam fun x ↦ u x + v x := by
  have hd (x : ℝ) : deriv (fun x ↦ u x + v x) x = deriv u x + deriv v x :=
    deriv_fun_add (h.contDiff.differentiable two_ne_zero x)
      (h'.contDiff.differentiable two_ne_zero x)
  refine ⟨h.contDiff.add h'.contDiff, fun x hx ↦ ?_, ?_, ?_⟩
  · rw [iteratedDeriv_fun_add h.contDiff.contDiffAt h'.contDiff.contDiffAt,
      h.iteratedDeriv_two x hx, h'.iteratedDeriv_two x hx]
    ring
  · rw [hd, h.deriv_zero, h'.deriv_zero]
    ring
  · rw [hd, h.deriv_right, h'.deriv_right]
    ring

/-- A Robin eigensolution that vanishes at `0` vanishes on `[0, L]`: by the condition at `0` its
derivative vanishes there too, and the initial value problem has a unique solution. -/
theorem eqOn_zero (h : IsRobinEigensolution L μ ν lam u) (h0 : u 0 = 0) :
    EqOn u 0 (Icc 0 L) := by
  intro x hx
  have hd : ContDiff ℝ 1 (deriv u) := h.contDiff.deriv'
  refine eqOn_zero_of_sturmLiouville (p := fun _ ↦ 1) (p' := fun _ ↦ 0) (q := fun _ ↦ lam)
    ordConnected_Icc (fun y _ ↦ hasDerivAt_const y 1) (fun _ _ ↦ one_ne_zero) continuousOn_const
    (fun y _ ↦ h.contDiff.differentiable two_ne_zero y) (fun y _ ↦ hd.differentiable one_ne_zero y)
    (fun y hy ↦ ?_) (left_mem_Icc.2 (hx.1.trans hx.2)) h0 (by rw [h.deriv_zero, h0, mul_zero]) hx
  have hy2 := h.iteratedDeriv_two y hy
  rw [iteratedDeriv_succ, iteratedDeriv_one] at hy2
  linear_combination hy2

/-- **Robin eigenvalues are simple.** Two Robin eigensolutions with the same eigenvalue are
proportional on `[0, L]`, with ratio given by their values at `0`. -/
theorem apply_zero_mul_eq (h : IsRobinEigensolution L μ ν lam u)
    (h' : IsRobinEigensolution L μ ν lam v) {x : ℝ} (hx : x ∈ Icc 0 L) :
    u 0 * v x = v 0 * u x := by
  have := ((h.const_mul (-v 0)).add (h'.const_mul (u 0))).eqOn_zero (by ring) hx
  simp only [Pi.zero_apply] at this
  linarith

/-- The equation integrated once from the left end. -/
private theorem deriv_eq_sub (h : IsRobinEigensolution L μ ν lam u) {x : ℝ} (hx : x ∈ Icc 0 L) :
    deriv u x = μ * u 0 - ∫ s in (0 : ℝ)..x, lam * u s := by
  have hd : ContDiff ℝ 1 (deriv u) := h.contDiff.deriv'
  have hint := intervalIntegral.integral_deriv_eq_sub' (a := 0) (b := x) (deriv u) rfl
    (fun y _ ↦ hd.differentiable one_ne_zero y) (hd.continuous_deriv le_rfl).continuousOn
  have hcongr : ∫ y in (0 : ℝ)..x, deriv (deriv u) y = ∫ y in (0 : ℝ)..x, -(lam * u y) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hx.1] at hy
    rw [← h.iteratedDeriv_two y ⟨hy.1, hy.2.trans hx.2⟩, iteratedDeriv_succ, iteratedDeriv_one]
  rw [hcongr, intervalIntegral.integral_neg, h.deriv_zero] at hint
  linarith

/-- **The weak form of the Robin eigenvalue problem.** If the class `U ∈ H¹(0, L)` has a Robin
eigensolution as its value, then `q(U, w) = lam ⟪U, w⟫` for every `w ∈ H¹(0, L)`. -/
theorem robinForm_eq (h : IsRobinEigensolution L μ ν lam u) (hL : 0 < L)
    {U : W1p volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2} (hU : W1p.value U =ᵐ[volume.restrict (Ioo 0 L)] u)
    (w : W1p volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2) :
    robinForm hL μ ν U w = lam * ⟪W1p.value U, W1p.value w⟫_ℝ := by
  have hcont : Continuous u := h.contDiff.continuous
  have hf : IntegrableOn (fun s ↦ lam * u s) (Ioo 0 L) :=
    ((hcont.const_mul lam).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  obtain ⟨U', -, hU', hgU'⟩ := W1p.exists_intervalRepresentativeL_eq_of_contDiff (p := 2) hL
    (h.contDiff.of_le one_le_two)
  obtain rfl : U = U' := W1p.ext_value_ae (hU.trans hU'.symm)
  have hflux := W1p.setIntegral_sub_intervalIntegral_mul_gradient_eq hL hf (μ * u 0) w
  have hgrad : ⟪W1p.gradient U, W1p.gradient w⟫_ℝ =
      ∫ t in Ioo 0 L, (μ * u 0 - ∫ s in (0 : ℝ)..t, lam * u s) * W1p.gradient w t := by
    rw [real_inner_comm, L2.inner_eq_integral_mul (g := deriv u) hgU']
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [h.deriv_eq_sub (Ioo_subset_Icc_self ht), mul_comm]
  have hval : ∫ t in Ioo 0 L, lam * u t * W1p.value w t = lam * ⟪W1p.value U, W1p.value w⟫_ℝ := by
    rw [real_inner_comm, L2.inner_eq_integral_mul (g := u) hU, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by ring)
  have hend := h.deriv_eq_sub (right_mem_Icc.2 hL.le)
  rw [h.deriv_right, intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo] at hend
  rw [robinForm_apply, hgrad, hflux, hval, ← hend,
    W1p.intervalTraceL_eq_of_value_ae_eq hL hcont.continuousOn hU]
  ring

/-- **Orthogonality.** Robin eigensolutions with the same boundary data and distinct eigenvalues are
orthogonal in `L²(0, L)`. -/
theorem integral_mul_eq_zero (h : IsRobinEigensolution L μ ν lam u)
    (h' : IsRobinEigensolution L μ ν lam' v) (hL : 0 ≤ L) (hne : lam ≠ lam') :
    ∫ x in (0 : ℝ)..L, u x * v x = 0 := by
  rcases hL.eq_or_lt with rfl | hL
  · exact intervalIntegral.integral_same
  obtain ⟨U, -, hU, -⟩ := W1p.exists_intervalRepresentativeL_eq_of_contDiff (p := 2) hL
    (h.contDiff.of_le one_le_two)
  obtain ⟨V, -, hV, -⟩ := W1p.exists_intervalRepresentativeL_eq_of_contDiff (p := 2) hL
    (h'.contDiff.of_le one_le_two)
  have hzero := CompactFormPair.inner_inclusion_eq_zero_of_mem_formEigenspace hne
    (mem_formEigenspace_robinFormPair_iff.2 (h.robinForm_eq hL hU))
    (mem_formEigenspace_robinFormPair_iff.2 (h'.robinForm_eq hL hV))
  rw [robinFormPair_inclusion, L2.inner_eq_integral_mul hV] at hzero
  rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
  exact (integral_congr_ae (hU.mono fun x hx ↦ by simp only [hx])).trans hzero

end IsRobinEigensolution

/-- For `μ = ν = c`, the exponential `exp (c x)` is a Robin eigensolution with the eigenvalue `-c²`,
which is negative for `c ≠ 0`. -/
theorem isRobinEigensolution_exp (L c : ℝ) :
    IsRobinEigensolution L c c (-c ^ 2) fun x ↦ Real.exp (c * x) := by
  have hd : deriv (fun x ↦ Real.exp (c * x)) = fun x ↦ c * Real.exp (c * x) := by
    rw [← iteratedDeriv_one, iteratedDeriv_exp_const_mul, pow_one]
  refine ⟨by fun_prop, fun x _ ↦ ?_, by rw [hd], by rw [hd]⟩
  rw [iteratedDeriv_exp_const_mul]
  ring

/-- The double primitive of a solution of the integrated equation is a Robin eigensolution. -/
private theorem isRobinEigensolution_of_eq_integral (hL : 0 ≤ L) {r : ℝ → ℝ} (hr : Continuous r)
    (h : ∀ t ∈ Icc 0 L,
      r t = r 0 - ∫ s in (0 : ℝ)..t, (-(μ * r 0) + ∫ x in (0 : ℝ)..s, lam * r x))
    (hend : (∫ x in (0 : ℝ)..L, lam * r x) + -(μ * r 0) + ν * r L = 0) :
    IsRobinEigensolution L μ ν lam
      fun t ↦ r 0 - ∫ s in (0 : ℝ)..t, (-(μ * r 0) + ∫ x in (0 : ℝ)..s, lam * r x) := by
  set g : ℝ → ℝ := fun s ↦ -(μ * r 0) + ∫ x in (0 : ℝ)..s, lam * r x
  have hrl : Continuous fun x ↦ lam * r x := hr.const_mul lam
  have hg : ContDiff ℝ 1 g := contDiff_const.add (hrl.contDiff_primitive 0)
  have hgd (t : ℝ) : deriv g t = lam * r t :=
    ((hrl.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _).deriv
  have hderiv : deriv (fun t ↦ r 0 - ∫ s in (0 : ℝ)..t, g s) = fun t ↦ -g t :=
    funext fun t ↦ ((hg.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt.const_sub _).deriv
  refine ⟨?_, fun x hx ↦ ?_, ?_, ?_⟩
  · rw [← one_add_one_eq_two]
    exact contDiff_const.sub (intervalIntegral.contDiff_primitive_of_contDiff (n := 1) hg 0)
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv, deriv.fun_neg, hgd, ← h x hx]
  · rw [hderiv, intervalIntegral.integral_same, sub_zero]
    simp only [g, intervalIntegral.integral_same, add_zero, neg_neg]
  · rw [hderiv, ← h L (right_mem_Icc.2 hL)]
    simp only [g]
    linarith

/-- Regularity of weak solutions: a class satisfying the weak form of the Robin eigenvalue problem
has a Robin eigensolution as its value. With the boundary values of `U` as data, the weak equation
is a Neumann problem, whose solutions are explicit. -/
private theorem exists_isRobinEigensolution_of_robinForm_eq (hL : 0 < L)
    {U : W1p volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2}
    (hU : ∀ w, robinForm hL μ ν U w = lam * ⟪W1p.value U, W1p.value w⟫_ℝ) :
    ∃ u, IsRobinEigensolution L μ ν lam u ∧ W1p.value U =ᵐ[volume.restrict (Ioo 0 L)] u := by
  set r : ℝ → ℝ := fun t ↦ W1p.intervalRepresentativeL hL U (projIcc 0 L hL.le t) with hr
  have hrc : Continuous r := W1p.continuous_intervalRepresentativeL_projIcc hL U
  have hUr : W1p.value U =ᵐ[volume.restrict (Ioo 0 L)] r :=
    W1p.value_ae_eq_intervalRepresentativeL hL U
  have hf : IntegrableOn (fun s ↦ lam * r s) (Ioo 0 L) :=
    ((hrc.const_mul lam).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hN (w : W1p volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2) :
      ∫ t in Ioo 0 L, W1p.gradient U t * W1p.gradient w t =
        (∫ t in Ioo 0 L, lam * r t * W1p.value w t) +
          -(μ * r 0) * (W1p.intervalTraceL hL w).1 + ν * r L * (W1p.intervalTraceL hL w).2 := by
    have h1 := hU w
    have hval : ∫ t in Ioo 0 L, lam * r t * W1p.value w t =
        lam * ⟪W1p.value U, W1p.value w⟫_ℝ := by
      rw [real_inner_comm, L2.inner_eq_integral_mul (g := r) hUr, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by ring)
    rw [robinForm_apply, W1p.intervalTraceL_eq_of_value_ae_eq hL hrc.continuousOn hUr] at h1
    refine (W1p.setIntegral_gradient_mul_gradient_eq_inner U w).trans ?_
    rw [hval]
    linear_combination h1
  have hend := (PDE.exists_forall_setIntegral_gradient_mul_gradient_eq_iff_Ioo hL hf _ _).1 ⟨U, hN⟩
  obtain ⟨C, hC⟩ := (PDE.forall_setIntegral_gradient_mul_gradient_eq_iff_Ioo hL hf hend U).1 hN
  have hrC (t : ℝ) (ht : t ∈ Icc 0 L) :
      r t = C - ∫ s in (0 : ℝ)..t, (-(μ * r 0) + ∫ x in (0 : ℝ)..s, lam * r x) := by
    rw [← hC ⟨t, ht⟩]
    simp only [hr, projIcc_of_mem hL.le ht]
  have hC0 : r 0 = C := by
    rw [hrC 0 (left_mem_Icc.2 hL.le), intervalIntegral.integral_same, sub_zero]
  rw [← hC0] at hrC
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le] at hend
  refine ⟨_, isRobinEigensolution_of_eq_integral hL.le hrc hrC hend, ?_⟩
  filter_upwards [hUr, ae_restrict_mem measurableSet_Ioo] with t ht hmem
  rw [ht, ← hrC t (Ioo_subset_Icc_self hmem)]

/-- **Weak and classical Robin eigenfunctions agree.** A class `U ∈ H¹(0, L)` satisfies
`q(U, w) = lam ⟪U, w⟫` for every `w ∈ H¹(0, L)` if and only if its value is almost everywhere equal
to a Robin eigensolution with eigenvalue `lam`. -/
theorem exists_isRobinEigensolution_iff (hL : 0 < L) {U : W1p volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2} :
    (∃ u, IsRobinEigensolution L μ ν lam u ∧ W1p.value U =ᵐ[volume.restrict (Ioo 0 L)] u) ↔
      ∀ w, robinForm hL μ ν U w = lam * ⟪W1p.value U, W1p.value w⟫_ℝ :=
  ⟨fun ⟨_, hu, hUu⟩ w ↦ hu.robinForm_eq hL hUu w, exists_isRobinEigensolution_of_robinForm_eq hL⟩

end TauCeti
