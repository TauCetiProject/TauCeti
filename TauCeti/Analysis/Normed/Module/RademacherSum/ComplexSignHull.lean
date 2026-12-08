/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.Pi

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Analysis.SpecialFunctions.Integrals.AbsSin.Basic

/-!
# Complex polydiscs and the absolutely convex hull of the real sign cube

Every vector `a : ι → ℂ` with `‖a i‖ ≤ 1` for all `i` is a complex combination
`a = ∑ ε, w ε • ε` of real sign vectors `ε : ι → ℤˣ` with total mass `∑ ε, ‖w ε‖ ≤ π / 2`
(`TauCeti.exists_sum_units_smul_eq_of_norm_le_one`). In other words, the complex polydisc lies in
`π / 2` times the complex absolutely convex hull of the real sign cube. The constant `π / 2` is
optimal uniformly over the dimension (`TauCeti.forall_exists_sum_units_smul_eq_iff`).

For a unit complex number the representation comes from averaging over a phase:
`exp (α i) = (1 / 4) ∫₀^{2π} sgn (cos (φ - α)) exp (φ i) dφ`. Using the same phase `φ` for every
coordinate makes `φ ↦ (sgn (cos (φ - αᵢ)))ᵢ` a finitely valued map into the sign cube, whose level
sets carry the weights; this treats the torus (`TauCeti.exists_sum_units_smul_eq_exp`). A point
`a = ‖a‖ exp (θ i)` of the closed unit disc is the midpoint of `exp ((θ ± δ) i)` for
`δ = arccos ‖a‖`, which costs no extra mass.

Optimality is tested on the `n`-th roots of unity `aⱼ = exp (2πj i / n)`. Pairing a
representation with `conj aⱼ` gives `n ≤ (∑ ε, ‖w ε‖) · max_ε ‖∑ⱼ εⱼ conj aⱼ‖`, and the maximum is
at most `sup_φ ∑ⱼ |sin (φ + 2πj / n)|`, a Riemann sum of `|sin|`, so it is at most
`2n / π + 2π` (`TauCeti.norm_sum_units_smul_exp_le`).

This is the deterministic step behind the complex contraction principle for real Rademacher sums
with constant `π / 2`.

## Main declarations

* `TauCeti.exists_sum_units_smul_eq_exp`: the torus lies in `π / 2` times the absolutely convex
  hull of the real sign cube.
* `TauCeti.exists_sum_units_smul_eq_of_norm_le_one`: so does the polydisc.
* `TauCeti.norm_sum_units_smul_exp_le`: real sign sums of the `n`-th roots of unity have norm at
  most `2n / π + 2π`.
* `TauCeti.pi_div_two_le_of_forall_exists_sum_units_smul_eq`: no smaller dilation works in every
  dimension.
* `TauCeti.forall_exists_sum_units_smul_eq_iff`: the dilation `C` works in every dimension if and
  only if `π / 2 ≤ C`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, §3.2, pp. 181–186 (contraction principles with real and complex coefficients).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Real Topology

namespace TauCeti

section SignOfCos

/-- The sign of a real number as an element of `ℤˣ`, with `0` counted as positive. -/
private def realSign (x : ℝ) : ℤˣ := if 0 ≤ x then 1 else -1

private theorem intCast_realSign (x : ℝ) :
    (((realSign x : ℤˣ) : ℤ) : ℂ) = if 0 ≤ x then 1 else -1 := by
  unfold realSign
  split_ifs <;> simp

private theorem realSign_eq_one_iff (x : ℝ) : realSign x = 1 ↔ 0 ≤ x := by
  unfold realSign
  split_ifs with h <;> simp [h]

private theorem realSign_eq_neg_one_iff (x : ℝ) : realSign x = -1 ↔ x < 0 := by
  unfold realSign
  split_ifs with h <;> simp [h, not_le.1]

private theorem measurableSet_realSign_eq {f : ℝ → ℝ} (hf : Measurable f) (u : ℤˣ) :
    MeasurableSet {φ | realSign (f φ) = u} := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp_rw [realSign_eq_one_iff]
    exact measurableSet_le measurable_const hf
  · simp_rw [realSign_eq_neg_one_iff]
    exact measurableSet_lt hf measurable_const

/-- The function `φ ↦ sgn (f φ) · g φ` is interval integrable for measurable `f` and
continuous `g`. -/
private theorem intervalIntegrable_realSign_mul {f : ℝ → ℝ} (hf : Measurable f) {g : ℝ → ℂ}
    (hg : Continuous g) (a b : ℝ) :
    IntervalIntegrable (fun φ ↦ (((realSign (f φ) : ℤˣ) : ℤ) : ℂ) * g φ) volume a b := by
  refine (hg.norm.intervalIntegrable a b).mono_fun' ?_ (Eventually.of_forall fun φ ↦ ?_)
  · simp_rw [intCast_realSign]
    exact ((Measurable.ite (measurableSet_le measurable_const hf) measurable_const
      measurable_const).mul hg.measurable).aestronglyMeasurable
  · simp [intCast_realSign, apply_ite]

/-- `∫ ψ in -π/2..π/2 + π, sgn (cos ψ) exp (ψ i) dψ = 4`. -/
private theorem integral_realSign_cos_mul_exp :
    ∫ ψ in -(π / 2)..π + π / 2,
      (((realSign (Real.cos ψ) : ℤˣ) : ℤ) : ℂ) * Complex.exp (ψ * Complex.I) = 4 := by
  have hcont : Continuous fun ψ : ℝ ↦ Complex.exp (ψ * Complex.I) := by fun_prop
  have hint (a b : ℝ) := intervalIntegrable_realSign_mul Real.continuous_cos.measurable hcont a b
  have hexp (a b : ℝ) : ∫ ψ in a..b, Complex.exp (ψ * Complex.I) =
      (Complex.exp (b * Complex.I) - Complex.exp (a * Complex.I)) / Complex.I := by
    simp_rw [mul_comm _ Complex.I]
    exact integral_exp_mul_complex Complex.I_ne_zero
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 2) (hint _ _) (hint _ _)]
  -- on `[-π/2, π/2]` the cosine is nonnegative
  have h₁ : ∫ ψ in -(π / 2)..π / 2,
      (((realSign (Real.cos ψ) : ℤˣ) : ℤ) : ℂ) * Complex.exp (ψ * Complex.I) =
        ∫ ψ in -(π / 2)..π / 2, Complex.exp (ψ * Complex.I) := by
    refine intervalIntegral.integral_congr fun ψ hψ ↦ ?_
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hψ
    simp [intCast_realSign, Real.cos_nonneg_of_neg_pi_div_two_le_of_le hψ.1 hψ.2]
  -- on `(π/2, 3π/2)` the cosine is negative; the endpoint `3π/2` is null
  have h₂ : ∫ ψ in π / 2..π + π / 2,
      (((realSign (Real.cos ψ) : ℤˣ) : ℤ) : ℂ) * Complex.exp (ψ * Complex.I) =
        ∫ ψ in π / 2..π + π / 2, -Complex.exp (ψ * Complex.I) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(Set.countable_singleton (π + π / 2)).ae_notMem volume] with ψ hne hψ
    rw [uIoc_of_le (by linarith [Real.pi_pos])] at hψ
    have hlt : ψ < π + π / 2 := lt_of_le_of_ne hψ.2 hne
    simp [intCast_realSign, (Real.cos_neg_of_pi_div_two_lt_of_lt hψ.1 hlt).not_ge]
  rw [h₁, h₂, intervalIntegral.integral_neg, hexp, hexp]
  push_cast
  simp only [add_mul, neg_mul, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
  rw [Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  field_simp
  ring

/-- **Averaging the sign of a cosine.** For every phase `α`,
`∫₀^{2π} sgn (cos (φ - α)) exp (φ i) dφ = 4 exp (α i)`. -/
private theorem integral_realSign_cos_sub_mul_exp (α : ℝ) :
    ∫ φ in (0 : ℝ)..2 * π,
      (((realSign (Real.cos (φ - α)) : ℤˣ) : ℤ) : ℂ) * Complex.exp (φ * Complex.I) =
        4 * Complex.exp (α * Complex.I) := by
  set g : ℝ → ℂ := fun φ ↦
    (((realSign (Real.cos (φ - α)) : ℤˣ) : ℤ) : ℂ) * Complex.exp (φ * Complex.I) with hg
  have hper : Function.Periodic g (2 * π) := fun φ ↦ by
    simp only [hg, show φ + 2 * π - α = φ - α + 2 * π by ring, Real.cos_add_two_pi]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hshift := hper.intervalIntegral_add_eq 0 (-(π / 2) + α)
  rw [zero_add] at hshift
  rw [hshift, show -(π / 2) + α + 2 * π = π + π / 2 + α by ring,
    ← intervalIntegral.integral_comp_add_right g α]
  have hfun : (fun ψ ↦ g (ψ + α)) = fun ψ ↦
      (((realSign (Real.cos ψ) : ℤˣ) : ℤ) : ℂ) * Complex.exp (ψ * Complex.I) *
        Complex.exp (α * Complex.I) := by
    ext ψ
    simp only [hg, add_sub_cancel_right]
    push_cast
    rw [add_mul, Complex.exp_add, mul_assoc]
  rw [hfun, intervalIntegral.integral_mul_const, integral_realSign_cos_mul_exp]

end SignOfCos

section LevelSets

variable {κ : Type*} [Fintype κ] {a b : ℝ} {E : ℝ → κ} {g : ℝ → ℂ}

/-- Splitting an interval integral along the level sets of a finitely valued map `E`. -/
private theorem sum_mul_integral_indicator (hE : ∀ e, MeasurableSet {φ | E φ = e})
    (hg : IntervalIntegrable g volume a b) (c : κ → ℂ) :
    ∑ e, c e * ∫ φ in a..b, {φ | E φ = e}.indicator g φ = ∫ φ in a..b, c (E φ) * g φ := by
  classical
  have hint (e : κ) : IntervalIntegrable ({φ | E φ = e}.indicator g) volume a b :=
    intervalIntegrable_iff.2 ((intervalIntegrable_iff.1 hg).indicator (hE e))
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum fun e _ ↦ (hint e).const_mul (c e)]
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  rw [Finset.sum_eq_single (E φ) (fun e _ he ↦ by simp [Set.indicator, Ne.symm he])
    (by simp)]
  simp [Set.indicator]

/-- The level-set pieces of an interval integral have total mass at most `∫ ‖g‖`. -/
private theorem sum_norm_integral_indicator_le (hab : a ≤ b)
    (hE : ∀ e, MeasurableSet {φ | E φ = e}) (hg : IntervalIntegrable g volume a b) :
    ∑ e, ‖∫ φ in a..b, {φ | E φ = e}.indicator g φ‖ ≤ ∫ φ in a..b, ‖g φ‖ := by
  classical
  have hint (e : κ) : IntervalIntegrable (fun φ ↦ ‖{φ | E φ = e}.indicator g φ‖) volume a b :=
    (intervalIntegrable_iff.2 ((intervalIntegrable_iff.1 hg).indicator (hE e))).norm
  calc ∑ e, ‖∫ φ in a..b, {φ | E φ = e}.indicator g φ‖
      ≤ ∑ e, ∫ φ in a..b, ‖{φ | E φ = e}.indicator g φ‖ :=
        Finset.sum_le_sum fun e _ ↦ intervalIntegral.norm_integral_le_integral_norm hab
    _ = ∫ φ in a..b, ∑ e, ‖{φ | E φ = e}.indicator g φ‖ :=
        (intervalIntegral.integral_finsetSum fun e _ ↦ hint e).symm
    _ = ∫ φ in a..b, ‖g φ‖ := by
        refine intervalIntegral.integral_congr fun φ _ ↦ ?_
        rw [Finset.sum_eq_single (E φ) (fun e _ he ↦ by simp [Set.indicator, Ne.symm he])
          (by simp)]
        simp [Set.indicator]

end LevelSets

/-- **Points of the torus.** Every vector `i ↦ exp (β i i)` of unit complex numbers is a
combination `∑ ε, w ε • ε` of the real sign vectors `ε : ι → ℤˣ` with complex weights of total mass
`∑ ε, ‖w ε‖ ≤ π / 2`. -/
theorem exists_sum_units_smul_eq_exp {ι : Type*} [Fintype ι] [DecidableEq ι] (β : ι → ℝ) :
    ∃ w : (ι → ℤˣ) → ℂ, ∑ ε, ‖w ε‖ ≤ π / 2 ∧
      ∀ i, ∑ ε, ε i • w ε = Complex.exp (β i * Complex.I) := by
  -- the sign pattern of the phase `φ` relative to the angles `β`
  let E (φ : ℝ) : ι → ℤˣ := fun i ↦ realSign (Real.cos (φ - β i))
  have hE (e : ι → ℤˣ) : MeasurableSet {φ | E φ = e} := by
    have : {φ | E φ = e} = ⋂ i, {φ | realSign (Real.cos (φ - β i)) = e i} := by
      ext φ
      simp [E, funext_iff]
    rw [this]
    exact MeasurableSet.iInter fun i ↦ measurableSet_realSign_eq (by fun_prop) _
  let g : ℝ → ℂ := fun φ ↦ Complex.exp (φ * Complex.I)
  have hg : IntervalIntegrable g volume 0 (2 * π) :=
    (by fun_prop : Continuous g).intervalIntegrable _ _
  -- the weight of a sign vector is the integral of `exp (φ i)` over the phases producing it
  let W (e : ι → ℤˣ) : ℂ := ∫ φ in (0 : ℝ)..2 * π, {φ | E φ = e}.indicator g φ
  refine ⟨fun e ↦ W e / 4, ?_, fun i ↦ ?_⟩
  · have hW : ∑ e, ‖W e‖ ≤ 2 * π := by
      refine (sum_norm_integral_indicator_le Real.two_pi_pos.le hE hg).trans_eq ?_
      simp [g, Complex.norm_exp_ofReal_mul_I]
    simp_rw [norm_div, Complex.norm_ofNat, ← Finset.sum_div]
    linarith
  · have hW : ∑ e, e i • W e = 4 * Complex.exp (β i * Complex.I) := by
      simp_rw [Int.units_smul_eq_cast_mul]
      rw [sum_mul_integral_indicator hE hg fun e ↦ ((e i : ℤ) : ℂ)]
      exact integral_realSign_cos_sub_mul_exp (β i)
    simp_rw [Int.units_smul_eq_cast_mul, mul_div_assoc', ← Finset.sum_div,
      ← Int.units_smul_eq_cast_mul, hW]
    ring

/-- **The complex polydisc lies in `π / 2` times the absolutely convex hull of the real sign
cube.** Every `a : ι → ℂ` with `‖a i‖ ≤ 1` for all `i` is a combination `a = ∑ ε, w ε • ε` of the
real sign vectors `ε : ι → ℤˣ` with complex weights of total mass `∑ ε, ‖w ε‖ ≤ π / 2`. -/
theorem exists_sum_units_smul_eq_of_norm_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) :
    ∃ w : (ι → ℤˣ) → ℂ, ∑ ε, ‖w ε‖ ≤ π / 2 ∧ ∀ i, ∑ ε, ε i • w ε = a i := by
  -- `a i = ‖a i‖ exp (θ i)` is the midpoint of `exp ((θ ± δ) i)` for `δ = arccos ‖a i‖`
  obtain ⟨wp, hwp, hp⟩ := exists_sum_units_smul_eq_exp fun i ↦
    Complex.arg (a i) + Real.arccos ‖a i‖
  obtain ⟨wm, hwm, hm⟩ := exists_sum_units_smul_eq_exp fun i ↦
    Complex.arg (a i) - Real.arccos ‖a i‖
  refine ⟨fun e ↦ (wp e + wm e) / 2, ?_, fun i ↦ ?_⟩
  · calc ∑ e, ‖(wp e + wm e) / 2‖
        ≤ ∑ e, (‖wp e‖ + ‖wm e‖) / 2 := Finset.sum_le_sum fun e _ ↦ by
          rw [norm_div, Complex.norm_ofNat]
          gcongr
          exact norm_add_le _ _
      _ = ((∑ e, ‖wp e‖) + ∑ e, ‖wm e‖) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ π / 2 := by linarith
  · have hsplit : ∑ e, e i • ((wp e + wm e) / 2) =
        ((∑ e, e i • wp e) + ∑ e, e i • wm e) / 2 := by
      simp_rw [Int.units_smul_eq_cast_mul]
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun e _ ↦ by ring
    have hcos : Complex.cos (Real.arccos ‖a i‖) = ‖a i‖ := by
      rw [← Complex.ofReal_cos, Real.cos_arccos (by linarith [norm_nonneg (a i)]) (ha i)]
    have hmid : Complex.exp (((Complex.arg (a i) + Real.arccos ‖a i‖ : ℝ) : ℂ) * Complex.I) +
        Complex.exp (((Complex.arg (a i) - Real.arccos ‖a i‖ : ℝ) : ℂ) * Complex.I) =
          2 * Complex.cos (Real.arccos ‖a i‖) * Complex.exp (Complex.arg (a i) * Complex.I) := by
      rw [Complex.two_cos]
      push_cast
      rw [add_mul, sub_mul, Complex.exp_add, Complex.exp_sub, neg_mul, Complex.exp_neg,
        div_eq_mul_inv]
      ring
    rw [hsplit, hp, hm, hmid, hcos]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (a i)]
    ring

/-- **Sign sums of roots of unity.** For every real sign vector `ε : Fin n → ℤˣ`,
`‖∑ j, εⱼ exp (2πj i / n)‖ ≤ 2n / π + 2π`. In the direction `exp (ψ i)` of the sum, the real part
of the `j`-th term is `± cos (2πj / n - ψ)`, and an equally spaced Riemann sum of `|cos|` over a
period is at most `2n / π + 2π` (`TauCeti.mul_sum_abs_sin_add_le`). -/
theorem norm_sum_units_smul_exp_le {n : ℕ} (ε : Fin n → ℤˣ) :
    ‖∑ j, ε j • Complex.exp ((2 * π * j / n : ℝ) * Complex.I)‖ ≤ 2 * n / π + 2 * π := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [Real.pi_pos.le]
  set T := ∑ j, ε j • Complex.exp ((2 * π * j / n : ℝ) * Complex.I) with hT
  set ψ := Complex.arg T
  -- the norm of `T` is the real part of `exp (-ψ i) T`
  have hre : ‖T‖ = ∑ j : Fin n,
      ((ε j : ℤ) : ℝ) * Real.sin (-ψ + π / 2 + (j : ℕ) * (2 * π / n)) := by
    have h1 : (‖T‖ : ℂ) = Complex.exp (-(ψ * Complex.I)) * T := by
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I T]
      rw [mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    have h2 := congrArg Complex.re h1
    rw [Complex.ofReal_re] at h2
    rw [h2, hT, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Int.units_smul_eq_cast_mul, mul_left_comm, ← Complex.exp_add,
      show -(↑ψ * Complex.I) + ↑(2 * π * ↑↑j / ↑n) * Complex.I =
        ((-ψ + (j : ℕ) * (2 * π / n) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_intCast]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    rw [show -ψ + π / 2 + (j : ℕ) * (2 * π / n) = -ψ + (j : ℕ) * (2 * π / n) + π / 2 by ring,
      Real.sin_add_pi_div_two]
    ring
  have hbound := mul_sum_abs_sin_add_le n (-ψ + π / 2)
  rw [hre]
  calc ∑ j : Fin n, ((ε j : ℤ) : ℝ) * Real.sin (-ψ + π / 2 + (j : ℕ) * (2 * π / n))
      ≤ ∑ j : Fin n, |Real.sin (-ψ + π / 2 + (j : ℕ) * (2 * π / n))| := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rcases Int.units_eq_one_or (ε j) with h | h <;> simp [h, le_abs_self, neg_le_abs]
    _ = ∑ j ∈ Finset.range n, |Real.sin (-ψ + π / 2 + j * (2 * π / n))| :=
        Fin.sum_univ_eq_sum_range (fun j ↦ |Real.sin (-ψ + π / 2 + j * (2 * π / n))|) n
    _ ≤ 2 * n / π + 2 * π := by
        rw [← le_div_iff₀' (by positivity)] at hbound
        refine hbound.trans_eq ?_
        field_simp
        ring

/-- The `n`-th roots of unity are expensive to represent: every complex combination of real sign
vectors equal to `j ↦ exp (2πj i / n)` has total mass at least `n / (2n / π + 2π)`. -/
private theorem le_mul_sum_norm_of_sum_units_smul_eq_exp {n : ℕ} (w : (Fin n → ℤˣ) → ℂ)
    (hw : ∀ j : Fin n, ∑ ε, ε j • w ε = Complex.exp ((2 * π * j / n : ℝ) * Complex.I)) :
    (n : ℝ) ≤ (∑ ε, ‖w ε‖) * (2 * n / π + 2 * π) := by
  set a : Fin n → ℂ := fun j ↦ Complex.exp ((2 * π * j / n : ℝ) * Complex.I) with ha
  -- pair the representation with `conj a`
  have hpair : (n : ℂ) = ∑ ε, w ε * (starRingEnd ℂ) (∑ j, ε j • a j) := by
    have h1 : (n : ℂ) = ∑ j, (starRingEnd ℂ) (a j) * a j := by
      simp only [ha, Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]
      simp
    rw [h1]
    calc ∑ j, (starRingEnd ℂ) (a j) * a j
        = ∑ j, ∑ ε, (starRingEnd ℂ) (a j) * (((ε j : ℤ) : ℂ) * w ε) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum]
          congr 1
          simp only [ha]
          rw [← hw j]
          simp_rw [Int.units_smul_eq_cast_mul]
      _ = ∑ ε, w ε * (starRingEnd ℂ) (∑ j, ε j • a j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ε _ ↦ ?_
          simp_rw [map_sum, Int.units_smul_eq_cast_mul, map_mul, map_intCast, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  calc (n : ℝ) = ‖(n : ℂ)‖ := by simp
    _ = ‖∑ ε, w ε * (starRingEnd ℂ) (∑ j, ε j • a j)‖ := by rw [hpair]
    _ ≤ ∑ ε, ‖w ε‖ * ‖∑ j, ε j • a j‖ :=
        (norm_sum_le _ _).trans_eq (by simp_rw [norm_mul, Complex.norm_conj])
    _ ≤ ∑ ε, ‖w ε‖ * (2 * n / π + 2 * π) :=
        Finset.sum_le_sum fun ε _ ↦
          mul_le_mul_of_nonneg_left (norm_sum_units_smul_exp_le ε) (norm_nonneg _)
    _ = (∑ ε, ‖w ε‖) * (2 * n / π + 2 * π) := (Finset.sum_mul _ _ _).symm

/-- **Optimality of `π / 2`.** If every point of every complex polydisc is a complex combination
of real sign vectors of total mass at most `C`, then `π / 2 ≤ C`. -/
theorem pi_div_two_le_of_forall_exists_sum_units_smul_eq (C : ℝ)
    (hC : ∀ (n : ℕ) (a : Fin n → ℂ), (∀ i, ‖a i‖ ≤ 1) →
      ∃ w : (Fin n → ℤˣ) → ℂ, ∑ ε, ‖w ε‖ ≤ C ∧ ∀ i, ∑ ε, ε i • w ε = a i) :
    π / 2 ≤ C := by
  have hn (n : ℕ) (hn : 0 < n) : 1 ≤ C * (2 / π + 2 * π / n) := by
    obtain ⟨w, hwC, hw⟩ := hC n (fun j ↦ Complex.exp ((2 * π * j / n : ℝ) * Complex.I))
      fun j ↦ by rw [Complex.norm_exp_ofReal_mul_I]
    have h := le_mul_sum_norm_of_sum_units_smul_eq_exp w hw
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h' : (n : ℝ) ≤ C * (2 * n / π + 2 * π) :=
      h.trans (mul_le_mul_of_nonneg_right hwC (by positivity))
    rw [show 2 * (n : ℝ) / π + 2 * π = n * (2 / π + 2 * π / n) by field_simp] at h'
    nlinarith
  have hlim : Tendsto (fun n : ℕ ↦ C * (2 / π + 2 * π / n)) atTop (𝓝 (C * (2 / π + 0))) :=
    (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)).const_mul C
  have := ge_of_tendsto hlim (eventually_gt_atTop 0 |>.mono hn)
  rw [add_zero] at this
  rw [div_le_iff₀ two_pos]
  have := Real.pi_pos
  calc π = π * 1 := (mul_one _).symm
    _ ≤ π * (C * (2 / π)) := by gcongr
    _ = C * 2 := by field_simp

/-- **The sharp dilation of the sign-cube hull containing the polydisc.** A constant `C` bounds the
total mass of some representation of every point of every complex polydisc `{a : Fin n → ℂ | ∀ i,
‖a i‖ ≤ 1}` as a complex combination of real sign vectors if and only if `π / 2 ≤ C`. -/
theorem forall_exists_sum_units_smul_eq_iff (C : ℝ) :
    (∀ (n : ℕ) (a : Fin n → ℂ), (∀ i, ‖a i‖ ≤ 1) →
      ∃ w : (Fin n → ℤˣ) → ℂ, ∑ ε, ‖w ε‖ ≤ C ∧ ∀ i, ∑ ε, ε i • w ε = a i) ↔ π / 2 ≤ C := by
  refine ⟨pi_div_two_le_of_forall_exists_sum_units_smul_eq C, fun hC n a ha ↦ ?_⟩
  obtain ⟨w, hw, hwa⟩ := exists_sum_units_smul_eq_of_norm_le_one a ha
  exact ⟨w, hw.trans hC, hwa⟩

end TauCeti
