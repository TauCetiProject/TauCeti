/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.MaassForms.Fourier.Whittaker
import Mathlib.NumberTheory.ModularForms.Bounds
import TauCeti.Analysis.SpecialFunctions.Bessel.LargeArgument.K
import TauCeti.Analysis.SpecialFunctions.Exp.LatticeSum
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic

/-!
# Decay of Maass forms at the cusps, and the trivial bound for the coefficients

Let `f` be a Maass form of level `N` and nebentypus `χ`, let `σ ∈ SL₂(ℤ)`, and let
`w = cuspWidthGamma0 N σ` be the width of the cusp `σ ∞`. By the Fourier–Whittaker expansion, `f`
minus its constant term is near the cusp a sum of the terms
`2 a(ν) √y K_μ(2π|ν|y/w) e(νx/w)` over the allowed frequencies `ν ≠ 0`, the solutions of
`e(ν) = cuspMultiplier χ σ`. Each term decays like `e^{-2π|ν|y/w}`, and so does the sum, at the rate
of the smallest `|ν|`: uniformly in `x`, as `y → ∞`,

* `f(σ(x + iy)) - c(y) = O(e^{-2πy/w})` at a regular cusp with constant term `c`, where the allowed
  frequencies are the integers;
* `f(σ(x + iy)) = O(e^{-2πδy/w})` at an irregular cusp, where `δ > 0` is the distance from the
  allowed frequencies to the nearest integer.

A Maass cusp form has no constant term, so it decays exponentially at every cusp. Since `Γ₀(N)` has
finite index in `SL₂(ℤ)`, it is bounded on `ℍ`; hence it lies in `Lᵖ(Γ₀(N) \ ℍ)` for every `p`, and
its Fourier modes are bounded uniformly in the height. The mode of frequency `ν` at a height
proportional to `1/|ν|` gives the **trivial bound** `|a(ν)| ≤ C √(|ν|/w)`, that is
`|a(n)| ≤ C √|n|` at `∞`.

By the expansion at `∞`, a Maass form is determined by its coefficients and its constant term there,
and a Maass cusp form by its coefficients.

## Main results

* `TauCeti.MaassForms.IsMaassForm.isBigO_sub_constantTerm_atImInfty`,
  `TauCeti.MaassForms.IsMaassForm.isBigO_atImInfty_of_not_isRegularCusp`: decay at a regular and at
  an irregular cusp.
* `TauCeti.MaassForms.IsMaassCuspForm.isBigO_atImInfty_of_isRegularCusp`,
  `TauCeti.MaassForms.IsMaassCuspForm.isBigO_atImInfty`: decay of a cusp form at a regular cusp and
  at `∞`.
* `TauCeti.MaassForms.IsMaassCuspForm.isZeroAtImInfty`: a cusp form tends to `0` at every cusp.
* `TauCeti.MaassForms.IsMaassCuspForm.exists_norm_le`,
  `TauCeti.MaassForms.IsMaassCuspForm.memLp`: a cusp form is bounded, and `Lᵖ` on the quotient.
* `TauCeti.MaassForms.IsMaassCuspForm.exists_norm_fourierCoefficientAt_le`,
  `TauCeti.MaassForms.IsMaassCuspForm.exists_norm_fourierCoefficient_le`: the trivial bound.
* `TauCeti.MaassForms.IsMaassForm.eq_of_fourierCoefficient_eq`,
  `TauCeti.MaassForms.IsMaassCuspForm.eq_of_fourierCoefficient_eq`,
  `TauCeti.MaassForms.injOn_fourierCoefficient`: the coefficients at `∞` determine the form.

## References

* H. Iwaniec, *Spectral Methods of Automorphic Forms*, 2nd ed., Graduate Studies in Mathematics
  **53**, AMS, 2002, §3.4 (decay in the cusps) and Chapter 8 (bounds for the Fourier coefficients).
-/

public section

open Complex UpperHalfPlane CongruenceSubgroup Set Filter Topology Asymptotics MeasureTheory
open TauCeti.UpperHalfPlane TauCeti.CongruenceSubgroup
open scoped MatrixGroups Real ENNReal

namespace TauCeti.MaassForms

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {σ : SL(2, ℤ)} {f g : ℍ → ℂ} {lam ν : ℝ}

/-! ### Decay at the cusps -/

/-- The modes of a Maass form whose frequencies are bounded away from `0` decay exponentially beyond
a common height, with a common constant. -/
private theorem IsMaassForm.exists_norm_fourierModeAt_le [NeZero N] (hf : IsMaassForm N χ lam f)
    (σ : SL(2, ℤ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C y₀ : ℝ, ∀ ν : ℝ, cexp (2 * π * I * ν) = cuspMultiplier χ σ → δ ≤ |ν| →
      ∀ y : ℝ, y₀ ≤ y → ‖fourierModeAt N σ f ν y‖ ≤
        C * Real.exp (-(2 * π * |ν| / cuspWidthGamma0 N σ * (y - y₀))) := by
  have hw : (0 : ℝ) < cuspWidthGamma0 N σ := Nat.cast_pos.mpr (cuspWidthGamma0_pos N σ)
  obtain ⟨U, C, hU, hC, hK⟩ := exists_sqrt_mul_norm_positiveAxisBesselK_le (besselOrder lam)
  set y₀ : ℝ := U / (2 * π * δ / cuspWidthGamma0 N σ) with hy₀
  have hy₀0 : 0 < y₀ := by positivity
  obtain ⟨S, hS⟩ := hf.isAutomorphic.exists_norm_smul_pt_le hf.continuous σ y₀
  refine ⟨C * S, y₀, fun ν hν hδν y hy ↦ ?_⟩
  have hν0 : ν ≠ 0 := abs_pos.mp (hδ.trans_le hδν)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * π * |ν| / cuspWidthGamma0 N σ := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hUc : U ≤ c * y₀ := by
    rw [hy₀, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm c, hc]
    gcongr
  rw [← hc]
  -- the mode at height `y` in terms of `√u K(u)` at `u = c y`
  have hmode {y : ℝ} (hy : 0 < y) : ‖fourierModeAt N σ f ν y‖ =
      2 * ‖fourierCoefficientAt N σ f ν‖ / √c *
        (√(c * y) * ‖positiveAxisBesselK (besselOrder lam) (c * y)‖) := by
    have hs : √c ≠ 0 := (Real.sqrt_pos.mpr hc0).ne'
    rw [hf.fourierModeAt_eq hν hν0 hy, ← hc, Real.sqrt_mul hc0.le, norm_mul, norm_mul, norm_mul,
      norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg y), norm_ofNat]
    field_simp
  have h := hK (c * y₀) (c * y) hUc (by gcongr)
  rw [← mul_sub] at h
  calc ‖fourierModeAt N σ f ν y‖
      ≤ C * Real.exp (-(c * (y - y₀))) * ‖fourierModeAt N σ f ν y₀‖ := by
        rw [hmode (hy₀0.trans_le hy), hmode hy₀0, mul_left_comm (C * _)]
        exact mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ C * Real.exp (-(c * (y - y₀))) * S := by
        gcongr
        exact norm_fourierModeAt_le hS
    _ = _ := by ring

/-- The term of frequency `ν` of the Fourier–Whittaker expansion beyond the height `y₀ + w`, bounded
by the decay of its mode: the factor `e^{-2πδ(y - y₀)/w}` is common to all frequencies with
`|ν| ≥ δ`, and the factor `e^{-2π(|ν| - δ)}` is summable. -/
private theorem IsMaassForm.norm_whittaker_term_le [NeZero N] (hf : IsMaassForm N χ lam f)
    (hν : cexp (2 * π * I * ν) = cuspMultiplier χ σ) {C δ y y₀ : ℝ} (hδν : ν ≠ 0 → δ ≤ |ν|)
    (hmode : δ ≤ |ν| → ∀ y : ℝ, y₀ ≤ y → ‖fourierModeAt N σ f ν y‖ ≤
      C * Real.exp (-(2 * π * |ν| / cuspWidthGamma0 N σ * (y - y₀))))
    (hy : y₀ + cuspWidthGamma0 N σ ≤ y) (hy0 : 0 < y) (x : ℝ) :
    ‖2 * fourierCoefficientAt N σ f ν * √y *
      positiveAxisBesselK (besselOrder lam) (2 * π * |ν| / cuspWidthGamma0 N σ * y) *
        cexp (2 * π * I * ν * x / cuspWidthGamma0 N σ)‖ ≤
      |C| * Real.exp (-(2 * π * δ / cuspWidthGamma0 N σ * (y - y₀))) *
        Real.exp (-(2 * π * (|ν| - δ))) := by
  rcases eq_or_ne ν 0 with rfl | h0
  · rw [fourierCoefficientAt_zero_right]
    simp only [mul_zero, zero_mul, norm_zero]
    positivity
  have hδ := hδν h0
  have he : ‖cexp (2 * π * I * ν * x / cuspWidthGamma0 N σ)‖ = 1 := by
    rw [show 2 * π * I * ν * x / cuspWidthGamma0 N σ =
      ((2 * π * ν * x / cuspWidthGamma0 N σ : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  rw [norm_mul, he, mul_one, ← hf.fourierModeAt_eq hν h0 hy0]
  have hw : (0 : ℝ) < cuspWidthGamma0 N σ := Nat.cast_pos.mpr (cuspWidthGamma0_pos N σ)
  set w : ℝ := (cuspWidthGamma0 N σ : ℝ)
  refine (hmode hδ _ (by linarith)).trans ?_
  rw [mul_assoc |C|, ← Real.exp_add]
  have h1 : 2 * π * (|ν| - δ) ≤ 2 * π * (|ν| - δ) / w * (y - y₀) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hw]
    gcongr
    linarith
  gcongr
  · exact le_abs_self C
  · calc _ = -(2 * π * δ / w * (y - y₀)) - 2 * π * (|ν| - δ) / w * (y - y₀) := by ring
      _ ≤ _ := by linarith

open scoped Classical in
/-- Exponential decay of a Maass form minus its constant term, at the rate of a lower bound `δ` for
the absolute values of the nonzero allowed frequencies. -/
private theorem IsMaassForm.isBigO_sub_ite_constantTerm [NeZero N] (hf : IsMaassForm N χ lam f)
    (hν : cexp (2 * π * I * ν) = cuspMultiplier χ σ) {δ : ℝ} (hδ : 0 < δ)
    (hδν : ∀ n : ℤ, ν + n ≠ 0 → δ ≤ |ν + n|) :
    (fun z : ℍ ↦ f (σ • z) - if IsRegularCusp χ σ then constantTerm N σ f z.im else 0)
      =O[atImInfty] fun z ↦ Real.exp (-(2 * π * δ / cuspWidthGamma0 N σ * z.im)) := by
  have hw : (0 : ℝ) < cuspWidthGamma0 N σ := Nat.cast_pos.mpr (cuspWidthGamma0_pos N σ)
  set w : ℝ := (cuspWidthGamma0 N σ : ℝ)
  obtain ⟨C, y₀, hmode⟩ := hf.exists_norm_fourierModeAt_le σ hδ
  have hνn (n : ℤ) : cexp (2 * π * I * ((ν + n : ℝ) : ℂ)) = cuspMultiplier χ σ := by
    rw [ofReal_add, ofReal_intCast, exp_two_pi_mul_I_mul_add_intCast, hν]
  -- the frequencies contribute a convergent series
  have hsum : Summable fun n : ℤ ↦ Real.exp (-(2 * π * (|ν + n| - δ))) := by
    refine .of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ ?_)
      ((summable_exp_neg_mul_abs_int Real.two_pi_pos).mul_left (Real.exp (2 * π * (|ν| + δ))))
    rw [← Real.exp_add, Real.exp_le_exp]
    have h : |(n : ℝ)| ≤ |ν + n| + |ν| := by simpa using abs_sub (ν + n) ν
    nlinarith [Real.pi_pos]
  refine .of_bound (|C| * (∑' n : ℤ, Real.exp (-(2 * π * (|ν + n| - δ)))) *
    Real.exp (2 * π * δ / w * y₀)) ?_
  filter_upwards [(tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop).eventually_ge_atTop
    (y₀ + w)] with z hz
  have hexp := hf.hasSum_fourierCoefficientAt hν z.re z.im_pos
  rw [show pt z.re z.im = z by rw [pt_def, UpperHalfPlane.re_add_im, ofComplex_apply]] at hexp
  have h := tsum_of_norm_bounded (hsum.hasSum.mul_left _) fun n ↦ by
    simpa only [ofReal_add, ofReal_intCast] using
      hf.norm_whittaker_term_le (hνn n) (hδν n) (hmode _ (hνn n)) hz z.im_pos z.re
  rw [hexp.tsum_eq] at h
  refine h.trans_eq ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,
    show -(2 * π * δ / w * (z.im - y₀)) = 2 * π * δ / w * y₀ + -(2 * π * δ / w * z.im) by ring,
    Real.exp_add]
  ring

/-- **Decay of a Maass form at a regular cusp**: `f(σ(x + iy)) - c(y) = O(e^{-2πy/w})` as `y → ∞`,
uniformly in `x`, where `c` is the constant term of `f` at the cusp `σ ∞` and `w` is its width. -/
theorem IsMaassForm.isBigO_sub_constantTerm_atImInfty [NeZero N] (hf : IsMaassForm N χ lam f)
    (hσ : IsRegularCusp χ σ) :
    (fun z : ℍ ↦ f (σ • z) - constantTerm N σ f z.im)
      =O[atImInfty] fun z ↦ Real.exp (-(2 * π / cuspWidthGamma0 N σ * z.im)) := by
  have h := hf.isBigO_sub_ite_constantTerm (ν := 0)
    (by simpa using hσ.exp_two_pi_mul_I_mul_intCast_eq_cuspMultiplier 0) one_pos fun n hn ↦ by
      rw [zero_add] at hn ⊢
      exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.mp hn)
  simpa only [ite_eq_left hσ, mul_one] using h

/-- An allowed frequency at an irregular cusp is at positive distance from the integers. -/
private theorem abs_sub_round_pos_of_not_isRegularCusp (hσ : ¬IsRegularCusp χ σ)
    (hν : cexp (2 * π * I * ν) = cuspMultiplier χ σ) : 0 < |ν - round ν| :=
  abs_pos.mpr fun h ↦ hσ <| by
    rw [isRegularCusp_iff, ← hν, exp_two_pi_mul_I_mul_ofReal_eq_one_iff]
    exact ⟨round ν, sub_eq_zero.mp h⟩

/-- **Decay of a Maass form at an irregular cusp**: if `e(ν) = cuspMultiplier χ σ ≠ 1`, then
`f(σ(x + iy)) = O(e^{-2πδy/w})` as `y → ∞`, uniformly in `x`, where `δ = |ν - round ν| > 0` is the
distance from `ν` to the nearest integer, and `w` is the width of the cusp. -/
theorem IsMaassForm.isBigO_atImInfty_of_not_isRegularCusp [NeZero N] (hf : IsMaassForm N χ lam f)
    (hσ : ¬IsRegularCusp χ σ) (hν : cexp (2 * π * I * ν) = cuspMultiplier χ σ) :
    (fun z : ℍ ↦ f (σ • z))
      =O[atImInfty] fun z ↦ Real.exp (-(2 * π * |ν - round ν| / cuspWidthGamma0 N σ * z.im)) := by
  have h := hf.isBigO_sub_ite_constantTerm hν (abs_sub_round_pos_of_not_isRegularCusp hσ hν)
    fun n _ ↦ by simpa using round_le ν (-n)
  simpa only [ite_eq_right hσ, sub_zero] using h

/-- **Decay of a Maass cusp form at a regular cusp** of width `w`: `f(σ(x + iy)) = O(e^{-2πy/w})`
as `y → ∞`, uniformly in `x`. -/
theorem IsMaassCuspForm.isBigO_atImInfty_of_isRegularCusp [NeZero N]
    (hf : IsMaassCuspForm N χ lam f) (hσ : IsRegularCusp χ σ) :
    (fun z : ℍ ↦ f (σ • z))
      =O[atImInfty] fun z ↦ Real.exp (-(2 * π / cuspWidthGamma0 N σ * z.im)) := by
  simpa only [hf.constantTerm_eq_zero hσ (UpperHalfPlane.im_pos _), sub_zero] using
    hf.toIsMaassForm.isBigO_sub_constantTerm_atImInfty hσ

/-- **Decay of a Maass cusp form at `∞`**: `f(x + iy) = O(e^{-2πy})` as `y → ∞`, uniformly in
`x`. -/
theorem IsMaassCuspForm.isBigO_atImInfty [NeZero N] (hf : IsMaassCuspForm N χ lam f) :
    f =O[atImInfty] fun z ↦ Real.exp (-(2 * π * z.im)) := by
  simpa [cuspWidthGamma0_one] using hf.isBigO_atImInfty_of_isRegularCusp (isRegularCusp_one_right χ)

/-- **A Maass cusp form tends to `0` at every cusp.** -/
theorem IsMaassCuspForm.isZeroAtImInfty [NeZero N] (hf : IsMaassCuspForm N χ lam f)
    (σ : SL(2, ℤ)) : IsZeroAtImInfty fun z ↦ f (σ • z) := by
  have hw : (0 : ℝ) < cuspWidthGamma0 N σ := Nat.cast_pos.mpr (cuspWidthGamma0_pos N σ)
  have hexp {c : ℝ} (hc : 0 < c) : Tendsto (fun z : ℍ ↦ Real.exp (-(c * z.im))) atImInfty (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop).const_mul_atTop hc)
  by_cases hσ : IsRegularCusp χ σ
  · exact (hf.isBigO_atImInfty_of_isRegularCusp hσ).trans_tendsto (hexp (by positivity))
  · obtain ⟨ν, hν⟩ := exists_exp_two_pi_mul_I_mul_eq_cuspMultiplier χ σ
    have hδ := abs_sub_round_pos_of_not_isRegularCusp hσ hν
    exact (hf.isBigO_atImInfty_of_not_isRegularCusp hσ hν).trans_tendsto (hexp (by positivity))

/-! ### Boundedness -/

/-- **A Maass cusp form is bounded on `ℍ`.** -/
theorem IsMaassCuspForm.exists_norm_le [NeZero N] (hf : IsMaassCuspForm N χ lam f) :
    ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C := by
  have hinv : ∀ γ ∈ Gamma0 N, ∀ z, ‖f (γ • z)‖ = ‖f z‖ := fun γ hγ z ↦ by
    rw [hf.isAutomorphic.apply_smul hγ, norm_mul, χ.norm_apply_one_one_of_mem_Gamma0 hγ, one_mul]
  have hbdd (σ : SL(2, ℤ)) :
      (fun z ↦ ‖f (σ • z)‖) =O[atImInfty] fun z ↦ UpperHalfPlane.im z ^ (0 : ℝ) := by
    simpa only [Real.rpow_zero, Pi.one_def] using
      (hf.isZeroAtImInfty σ).isBoundedAtImInfty.norm_left
  obtain ⟨C, hC⟩ := ModularGroup.exists_bound_of_subgroup_invariant_of_isBigO hf.continuous.norm
    le_rfl hbdd hinv
  exact ⟨C, by simpa using hC⟩

/-- **A Maass cusp form lies in `Lᵖ(Γ₀(N) \ ℍ)` for every `p`**, including `p = ∞`: it is `Lᵖ` on
every fundamental domain of `PΓ₀(N)`. -/
theorem IsMaassCuspForm.memLp [NeZero N] (hf : IsMaassCuspForm N χ lam f) {F : Set ℍ}
    (hF : IsFundamentalDomain (gamma0PSL N) F) (p : ℝ≥0∞) : MemLp f p (volume.restrict F) := by
  obtain ⟨C, hC⟩ := hf.exists_norm_le
  have : IsFiniteMeasure (volume.restrict F) :=
    isFiniteMeasure_restrict.mpr (volume_ne_top_of_isFundamentalDomain_gamma0PSL hF)
  exact .of_bound hf.continuous.aestronglyMeasurable C (.of_forall hC)

/-! ### The trivial bound for the coefficients -/

/-- **The trivial bound for the Fourier coefficients of a Maass cusp form**, at all cusps at once:
there is `C` with `|a(ν)| ≤ C √(|ν|/w)` at every cusp `σ ∞`, of width `w`, and every frequency `ν`
with `e(ν) = cuspMultiplier χ σ`. -/
theorem IsMaassCuspForm.exists_norm_fourierCoefficientAt_le [NeZero N]
    (hf : IsMaassCuspForm N χ lam f) :
    ∃ C : ℝ, ∀ (σ : SL(2, ℤ)) (ν : ℝ), cexp (2 * π * I * ν) = cuspMultiplier χ σ →
      ‖fourierCoefficientAt N σ f ν‖ ≤ C * √(|ν| / cuspWidthGamma0 N σ) := by
  obtain ⟨S, hS⟩ := hf.exists_norm_le
  -- a point `A > 0` at which the Bessel function does not vanish
  obtain ⟨A, hA0, hA⟩ : ∃ A : ℝ, 0 < A ∧ positiveAxisBesselK (besselOrder lam) A ≠ 0 := by
    have h := (tendsto_sqrt_mul_exp_mul_positiveAxisBesselK (besselOrder lam)
      one_pos).eventually_ne one_ne_zero
    obtain ⟨A, hA, hA0⟩ := (h.and (eventually_gt_atTop 0)).exists
    exact ⟨A, hA0, by simpa using right_ne_zero_of_mul hA⟩
  set K := ‖positiveAxisBesselK (besselOrder lam) A‖
  have hK : 0 < K := norm_pos_iff.mpr hA
  refine ⟨S * √(2 * π) / (2 * √A * K), fun σ ν hν ↦ ?_⟩
  rcases eq_or_ne ν 0 with rfl | hν0
  · simp
  have hw : (0 : ℝ) < cuspWidthGamma0 N σ := Nat.cast_pos.mpr (cuspWidthGamma0_pos N σ)
  set q : ℝ := |ν| / cuspWidthGamma0 N σ with hq
  have hq0 : 0 < q := by positivity
  -- the mode at the height `y` with `2π|ν|y/w = A`
  have hy : 0 < A / (2 * π * q) := by positivity
  have hmode : ‖fourierModeAt N σ f ν (A / (2 * π * q))‖ =
      2 * ‖fourierCoefficientAt N σ f ν‖ * (√A / (√(2 * π) * √q)) * K := by
    rw [hf.fourierModeAt_eq hν hν0 hy, mul_div_assoc (2 * π), ← hq,
      mul_div_cancel₀ A (by positivity), ← Real.sqrt_mul (by positivity), ← Real.sqrt_div hA0.le]
    simp [K, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h : ‖fourierModeAt N σ f ν (A / (2 * π * q))‖ ≤ S := norm_fourierModeAt_le fun x ↦ hS _
  rw [hmode] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc ‖fourierCoefficientAt N σ f ν‖ * (2 * √A * K)
      = 2 * ‖fourierCoefficientAt N σ f ν‖ * (√A / (√(2 * π) * √q)) * K * (√(2 * π) * √q) := by
        field_simp
    _ ≤ S * (√(2 * π) * √q) := by gcongr
    _ = _ := by ring

/-- **The trivial bound for the Fourier coefficients at `∞` of a Maass cusp form**:
`|a(n)| ≤ C √|n|` for every integer `n`. -/
theorem IsMaassCuspForm.exists_norm_fourierCoefficient_le [NeZero N]
    (hf : IsMaassCuspForm N χ lam f) :
    ∃ C : ℝ, ∀ n : ℤ, ‖fourierCoefficient f n‖ ≤ C * √|(n : ℝ)| := by
  obtain ⟨C, hC⟩ := hf.exists_norm_fourierCoefficientAt_le
  refine ⟨C, fun n ↦ ?_⟩
  simpa [cuspWidthGamma0_one] using
    hC 1 n ((isRegularCusp_one_right χ).exp_two_pi_mul_I_mul_intCast_eq_cuspMultiplier n)

/-! ### The coefficients determine the form -/

/-- **A Maass form is determined by its Fourier coefficients and its constant term at `∞`**, among
the Maass forms of the same eigenvalue, of any level and nebentypus. -/
theorem IsMaassForm.eq_of_fourierCoefficient_eq [NeZero N] {M : ℕ} [NeZero M]
    {χ' : DirichletCharacter ℂ M} (hf : IsMaassForm N χ lam f) (hg : IsMaassForm M χ' lam g)
    (h : fourierCoefficient f = fourierCoefficient g)
    (h₀ : ∀ y : ℝ, 0 < y → constantTerm N 1 f y = constantTerm M 1 g y) : f = g := by
  funext z
  have hfz := hf.hasSum_fourierCoefficient z.re z.im_pos
  have hgz := hg.hasSum_fourierCoefficient z.re z.im_pos
  rw [← h, ← h₀ z.im z.im_pos] at hgz
  simpa [pt_def, UpperHalfPlane.re_add_im] using hfz.unique hgz

/-- **A Maass cusp form is determined by its Fourier coefficients at `∞`**, among the Maass cusp
forms of the same eigenvalue, of any level and nebentypus. -/
theorem IsMaassCuspForm.eq_of_fourierCoefficient_eq [NeZero N] {M : ℕ} [NeZero M]
    {χ' : DirichletCharacter ℂ M} (hf : IsMaassCuspForm N χ lam f) (hg : IsMaassCuspForm M χ' lam g)
    (h : fourierCoefficient f = fourierCoefficient g) : f = g :=
  hf.toIsMaassForm.eq_of_fourierCoefficient_eq hg.toIsMaassForm h fun y hy ↦ by
    rw [hf.constantTerm_eq_zero (isRegularCusp_one_right χ) hy,
      hg.constantTerm_eq_zero (isRegularCusp_one_right χ') hy]

variable (N χ lam) in
/-- **The Fourier coefficients at `∞` are injective on `S(N, χ, λ)`.** -/
theorem injOn_fourierCoefficient [NeZero N] :
    InjOn fourierCoefficient (maassCuspSpace N χ lam : Set (ℍ → ℂ)) :=
  fun _ hf _ hg h ↦ (mem_maassCuspSpace.mp hf).eq_of_fourierCoefficient_eq
    (mem_maassCuspSpace.mp hg) h

end TauCeti.MaassForms
