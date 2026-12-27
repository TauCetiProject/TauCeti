/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Order
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Confluence
import TauCeti.Analysis.Calculus.Deriv.InvPow
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Confluence of Gauss's equation and the singularities of Kummer's equation

Write `ε = 1/t`. Substituting `z/t` for the argument in Gauss's equation with parameters
`a, t, c` and dividing by `t` gives the family

`z (1 - ε z) w'' + (c - (1 + (a + 1) ε) z) w' - a w = 0`.

At `ε = 0` this is Kummer's equation. For the regularized Gauss function the three
terms converge separately, locally uniformly in `z`, even at a pole of `Γ(c)`.

In the coordinate `x = 1/z`, the two points that coalesce are `0` and `ε`. For the
monic equation `v'' + P v' + Q v = 0`, the limits of `(x - p) P` and `(x - p)² Q`
give the coefficients of the indicial polynomial at a regular singular point `p`.
For all sufficiently small nonzero `ε`, the poles of `P` are simple and are precisely
`0` and `ε`. At confluence `P` acquires a double pole at zero, while `Q` has at most
a triple pole. Thus infinity becomes an irregular singular point of rank one.

## References

* G. Kristensson, *Second Order Differential Equations*, §7.1, p. 124.
* F. W. J. Olver, *Asymptotics and Special Functions*, Chapter 7, §9.1.
* NIST Digital Library of Mathematical Functions, equations 15.10.1 and 13.2.1.
-/

public section

open Filter Topology

namespace Complex

/-- Under the dilation `z ↦ z/t`, Gauss's differential operator with second parameter
`t ≠ 0` becomes `t` times the operator of the confluent family. -/
theorem hypergeometricEquation_residual_comp_div (a c : ℂ) {t : ℂ} (ht : t ≠ 0) (f : ℂ → ℂ)
    (z : ℂ) :
    let w := fun u ↦ f (u / t)
    z * (1 - t⁻¹ * z) * deriv^[2] w z + (c - (1 + (a + 1) * t⁻¹) * z) * deriv w z -
      a * w z =
    ((z / t) * (1 - z / t) * deriv^[2] f (z / t) +
      (c - (a + t + 1) * (z / t)) * deriv f (z / t) - a * t * f (z / t)) / t := by
  dsimp only
  simp only [div_eq_inv_mul, Function.iterate_succ_apply', Function.iterate_zero_apply,
    TauCeti.deriv_deriv_comp_mul_left, deriv_comp_mul_left, smul_eq_mul]
  field_simp
  ring

/-- The rescaled regularized Gauss function solves the confluent family on the disk
of radius `‖t‖`, for every complex lower parameter. -/
theorem regularizedGaussHGFun_div_ode (a c : ℂ) {t z : ℂ} (hz : ‖z‖ < ‖t‖) :
    let w := fun u ↦ regularizedGaussHGFun a t c (u / t)
    z * (1 - t⁻¹ * z) * deriv^[2] w z + (c - (1 + (a + 1) * t⁻¹) * z) * deriv w z -
      a * w z = 0 := by
  have ht := (norm_nonneg z).trans_lt hz
  have h : ‖z / t‖ < 1 := by rwa [norm_div, div_lt_one ht]
  dsimp only
  rw [hypergeometricEquation_residual_comp_div a c (norm_pos_iff.mp ht),
    regularizedGaussHGFun_ode a t c h, zero_div]

/-- **Confluence of the equations.** The three terms of the rescaled Gauss equation
converge locally uniformly to the corresponding terms of Kummer's equation as the
real upper parameter tends to positive infinity. -/
theorem tendstoLocallyUniformly_regularizedGaussHGFun_div_ode_terms_atTop (a c : ℂ) :
    TendstoLocallyUniformly (fun (t : ℝ) (z : ℂ) ↦
      let w := fun u ↦ regularizedGaussHGFun a t c (u / t)
      (z * (1 - (t : ℂ)⁻¹ * z) * deriv^[2] w z,
        (c - (1 + (a + 1) * (t : ℂ)⁻¹) * z) * deriv w z, a * w z))
      (fun z ↦ (z * deriv^[2] (regularizedHGFun {a} {c}) z,
        (c - z) * deriv (regularizedHGFun {a} {c}) z, a * regularizedHGFun {a} {c} z))
      atTop := by
  have ht : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal
  have hA := Continuous.tendstoLocallyUniformly_of_tendsto
    (Φ := fun ε z : ℂ ↦ z * (1 - ε * z)) (by unfold Function.uncurry; fun_prop) ht
  have hB := Continuous.tendstoLocallyUniformly_of_tendsto
    (Φ := fun ε z : ℂ ↦ c - (1 + (a + 1) * ε) * z) (by unfold Function.uncurry; fun_prop) ht
  simp only [mul_zero, zero_mul, sub_zero, add_zero, mul_one, one_mul] at hA hB
  have hM := differentiable_regularizedHGFun_of_card_le (a := {a}) (b := {c}) (by simp)
  have h₁ := tendstoLocallyUniformly_iteratedDeriv_regularizedGaussHGFun_div_atTop a c 1
  have h₂ := tendstoLocallyUniformly_iteratedDeriv_regularizedGaussHGFun_div_atTop a c 2
  simp only [iteratedDeriv_eq_iterate, Function.iterate_one] at h₁ h₂
  exact (hA.mul₀ h₂ continuous_id hM.deriv.deriv.continuous).prodMk
    ((hB.mul₀ h₁ (by fun_prop) hM.deriv.continuous).prodMk
      ((TauCeti.tendstoLocallyUniformly_const (fun _ : ℂ ↦ a)).mul₀
        (tendstoLocallyUniformly_regularizedGaussHGFun_div_atTop a c)
        continuous_const hM.continuous))

/-! ### The two points in the reciprocal coordinate -/

/-- The residual of the confluent family in the coordinate `x = 1/z`. The leading
coefficient becomes `x² (x - ε)`, including for Kummer's equation (`ε = 0`). -/
theorem rescaledGaussEquation_residual_comp_inv (a c ε : ℂ) {x : ℂ} (hx : x ≠ 0)
    {w : ℂ → ℂ} (hw : DifferentiableAt ℂ (deriv w) x⁻¹) :
    let v := fun u ↦ w u⁻¹
    x ^ 2 * (x - ε) * deriv^[2] v x +
      x * ((2 - c) * x + 1 + (a - 1) * ε) * deriv v x - a * v x =
    x⁻¹ * (1 - ε * x⁻¹) * deriv^[2] w x⁻¹ +
      (c - (1 + (a + 1) * ε) * x⁻¹) * deriv w x⁻¹ - a * w x⁻¹ := by
  have h₁ : deriv (fun u ↦ w u⁻¹) =ᶠ[𝓝 x] fun u ↦ -(u⁻¹ ^ 2) * deriv w u⁻¹ := by
    filter_upwards [eventually_ne_nhds hx] with u hu
    rw [TauCeti.deriv_comp_inv w hu, smul_eq_mul, inv_pow]
  have h₂ := (TauCeti.hasDerivAt_inv_pow 2 hx).neg.fun_mul
    (hw.hasDerivAt.comp x (hasDerivAt_inv hx))
  simp only [Pi.neg_apply, Function.comp_apply, Nat.cast_ofNat, Nat.reduceAdd] at h₂
  dsimp only
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h₁.deriv_eq,
    h₂.deriv, h₁.eq_of_nhds]
  field_simp
  ring

/-- At infinity the rescaled Gauss equation has indicial roots `a` and `t = 1/ε`.
The limit is taken at zero in the reciprocal coordinate. -/
theorem tendsto_rescaledGaussEquation_indicial_infinity (a c ρ : ℂ) {ε : ℂ} (hε : ε ≠ 0) :
    Tendsto (fun x : ℂ ↦ ρ * (ρ - 1) +
      ρ * x * (((2 - c) * x + 1 + (a - 1) * ε) / (x * (x - ε))) +
      x ^ 2 * (-a / (x ^ 2 * (x - ε)))) (𝓝[≠] 0) (𝓝 ((ρ - a) * (ρ - ε⁻¹))) := by
  let g := fun x : ℂ ↦ ρ * (ρ - 1) +
    (ρ * ((2 - c) * x + 1 + (a - 1) * ε) - a) / (x - ε)
  have hg : ContinuousAt g 0 := by unfold g; fun_prop (disch := simp [hε])
  have h₀ : g 0 = (ρ - a) * (ρ - ε⁻¹) := by
    unfold g
    field_simp
    ring
  rw [← h₀]
  apply hg.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx₀ : x ≠ 0 := hx
  unfold g
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp
  ring

/-- At the moving point `z = t` (or `x = ε` in reciprocal coordinates), the indicial
polynomial of the rescaled Gauss equation has roots `0` and `c - a - t`. -/
theorem tendsto_rescaledGaussEquation_indicial_moving (a c ρ : ℂ) {ε : ℂ} (hε : ε ≠ 0) :
    Tendsto (fun x : ℂ ↦ ρ * (ρ - 1) +
      ρ * (x - ε) * (((2 - c) * x + 1 + (a - 1) * ε) / (x * (x - ε))) +
      (x - ε) ^ 2 * (-a / (x ^ 2 * (x - ε)))) (𝓝[≠] ε)
      (𝓝 (ρ * (ρ - (c - a - ε⁻¹)))) := by
  let g := fun x : ℂ ↦ ρ * (ρ - 1) +
    ρ * ((2 - c) * x + 1 + (a - 1) * ε) / x - (x - ε) * a / x ^ 2
  have hg : ContinuousAt g ε := by unfold g; fun_prop (disch := simp [hε])
  have h₀ : g ε = ρ * (ρ - (c - a - ε⁻¹)) := by
    unfold g
    field_simp
    ring
  rw [← h₀]
  apply hg.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_ne_nhds hε)] with x hx hx₀
  have h : x - ε ≠ 0 := sub_ne_zero.mpr hx
  unfold g
  field_simp
  ring

/-- The indicial polynomial at the origin in the original variable has roots
`0` and `1 - c` throughout confluence, including Kummer's equation at `ε = 0`. -/
theorem tendsto_rescaledGaussEquation_indicial_zero (a c ε ρ : ℂ) :
    Tendsto (fun z : ℂ ↦ ρ * (ρ - 1) +
      ρ * z * ((c - (1 + (a + 1) * ε) * z) / (z * (1 - ε * z))) +
      z ^ 2 * (-a / (z * (1 - ε * z)))) (𝓝[≠] 0) (𝓝 (ρ * (ρ - (1 - c)))) := by
  let g := fun z : ℂ ↦ ρ * (ρ - 1) + (ρ * (c - (1 + (a + 1) * ε) * z) - a * z) / (1 - ε * z)
  have hg : ContinuousAt g 0 := by unfold g; fun_prop (disch := simp)
  have h₀ : g 0 = ρ * (ρ - (1 - c)) := by simp [g]; ring
  rw [← h₀]
  apply hg.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz₀ : z ≠ 0 := hz
  unfold g
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp
  ring

/-! ### Coalescence of the poles -/

/-- For all sufficiently small nonzero `ε`, the first-derivative coefficient in the
monic reciprocal equation has simple poles precisely at `0` and `ε`. This excludes
cancellation of either pole as the two points approach one another. -/
theorem eventually_meromorphicOrderAt_rescaledGaussEquation_firstCoeff_infinity_eq_neg_one_iff
    (a c : ℂ) :
    ∀ᶠ ε : ℂ in 𝓝[≠] 0, ∀ p : ℂ,
      meromorphicOrderAt (fun x ↦ ((2 - c) * x + 1 + (a - 1) * ε) / (x * (x - ε))) p =
        ((-1 : ℤ) : WithTop ℤ) ↔ p = 0 ∨ p = ε := by
  let N := fun ε x : ℂ ↦ (2 - c) * x + 1 + (a - 1) * ε
  have h₀ : ContinuousAt (fun ε ↦ N ε 0) 0 := by unfold N; fun_prop
  have hε : ContinuousAt (fun ε ↦ N ε ε) 0 := by unfold N; fun_prop
  have hN : N 0 0 ≠ 0 := by simp [N]
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (h₀.eventually_ne hN),
    eventually_nhdsWithin_of_eventually_nhds (hε.eventually_ne hN)]
    with ε he hn₀ hnε p
  have he' : ε ≠ 0 := he
  constructor
  · intro hp
    by_contra! h
    have ha : AnalyticAt ℂ (fun x ↦ N ε x / (x * (x - ε))) p := by
      unfold N
      fun_prop (disch := exact mul_ne_zero h.1 (sub_ne_zero.mpr h.2))
    apply ha.meromorphicOrderAt_nonneg.not_gt
    unfold N
    rw [hp]
    exact WithTop.coe_lt_coe.mpr (by decide : (-1 : ℤ) < 0)
  · intro hp
    have hn : N ε p ≠ 0 := hp.elim (fun h ↦ h.symm ▸ hn₀) (fun h ↦ h.symm ▸ hnε)
    refine TauCeti.Contour.meromorphicOrderAt_div_eq_neg_one (by fun_prop) hn (by fun_prop) ?_ ?_
    · rcases hp with h | h <;> simp [h]
    · rw [((hasDerivAt_id' p).fun_mul ((hasDerivAt_id' p).sub_const ε)).deriv]
      rcases hp with h | h <;> simp [h, he']

/-- **Rank one at infinity.** In the reciprocal coordinate the first-derivative
coefficient of the monic Kummer equation has a double pole, for every `c`. -/
theorem meromorphicOrderAt_kummerEquation_firstCoeff_infinity (c : ℂ) :
    meromorphicOrderAt (fun x : ℂ ↦ ((2 - c) * x + 1) / x ^ 2) 0 = ((-2 : ℤ) : WithTop ℤ) := by
  rw [meromorphicOrderAt_eq_int_iff (by fun_prop)]
  refine ⟨fun x ↦ (2 - c) * x + 1, by fun_prop, by simp, ?_⟩
  filter_upwards with x
  simp [smul_eq_mul, div_eq_inv_mul]

/-- The zeroth-order coefficient of the monic Kummer equation at infinity has
a triple pole unless `a = 0`, when it vanishes identically. -/
theorem meromorphicOrderAt_kummerEquation_zerothCoeff_infinity (a : ℂ) :
    meromorphicOrderAt (fun x : ℂ ↦ -a / x ^ 3) 0 =
      if a = 0 then ⊤ else ((-3 : ℤ) : WithTop ℤ) := by
  split_ifs with ha
  · simp [ha, meromorphicOrderAt_eq_top_iff]
  rw [meromorphicOrderAt_eq_int_iff (by fun_prop)]
  refine ⟨fun _ ↦ -a, by fun_prop, by simp [ha], ?_⟩
  filter_upwards with x
  simp [smul_eq_mul, div_eq_inv_mul]

end Complex
