/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
public import TauCeti.Analysis.PDE.Parabolic.TychonoffSolution
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.Taylor.OrderOne
import TauCeti.Analysis.Convex.HermiteHadamard
import TauCeti.Analysis.PDE.HeatKernel.GaussianGrowth
import TauCeti.Analysis.PDE.Parabolic.TychonoffRepresentation

/-!
# Widder's uniqueness theorem for nonnegative solutions of the heat equation

Functions `u : ℝ → ℝ → ℝ` take the time first, and the heat equation `∂ₜu = ∂ₓ²u` on the line
reads `HasDerivAt (fun s ↦ u s x) (iteratedDeriv 2 (u t) x) t`.

The Cauchy problem for the heat equation on the line has many solutions with the same initial
values. Tychonoff's theorem singles out one of them by a growth condition. Widder's theorem does
so by a sign condition: a nonnegative solution on `(0, T) × ℝ` with `∂ₓ²u` continuous there, which
is itself continuous on `[0, T) × ℝ`, is determined by its initial values. Precisely,
`y ↦ exp(-c y²) u(0, y)` is integrable for every `c > 1 / (4T)`, and
`u(t, x) = ∫ K_t(x - y) u(0, y) dy` for `0 < t < T`. No growth condition on `u` is assumed.
Nonnegativity cannot be dropped: Tychonoff's solution has zero initial values and is not zero, so
it takes negative values in every strip `(0, T) × ℝ`.

## The argument

A nonnegative supersolution dominates the heat flow of its initial values
(`TauCeti.PDE.integrable_and_heatCauchyPotential_le_of_neg_le_mul_exp`). This gives the
integrability, and shows that the difference `h` of `u` and the heat flow of `u(0, ·)` is a
nonnegative solution with zero initial values. To see that `h = 0`, consider its time primitive
`U(t, x) = ∫₀ᵗ h(r, x) dr`.

* `U` is again a solution, with `∂ₜU = ∂ₓ²U = h`. For the space derivatives, put
  `J(t, x) = ∫₀ˣ (x - y) h(t, y) dy`. By Taylor's formula
  `∂ₜJ(t, x) = h(t, x) - h(t, 0) - x ∂ₓh(t, 0)`. In `J(t, x) - x J(t, 1)` the slope `∂ₓh(t, 0)`
  cancels, so the fundamental theorem of calculus on `[0, t]` shows that `U(t, x) - J(t, x)` is an
  affine function of `x`.
* `U` lies in Tychonoff's class. Since `∂ₓ²U = h ≥ 0`, the function `U(t, ·)` is convex, so
  `U(t, x)` is at most the average of `U(t, ·)` over `[x - 1, x + 1]`; and the integrals of
  `h(r, ·)` over this interval are controlled by `∫ K_{t' - r}(y) h(r, y) dy ≤ h(t', 0)` for a fixed
  later time `t'`.

Tychonoff's comparison principle now gives `U ≤ 0`, hence `U = 0` and `h = ∂ₜU = 0`.

## Main declarations

All declarations are in the `TauCeti.PDE` namespace.

* `integrable_exp_neg_mul_sq_mul_of_nonneg`: the initial values of a nonnegative supersolution on
  `[0, T) × ℝ` are integrable against `exp(-c y²)` when `4cT > 1`.
* `eq_zero_of_hasDerivAt_iteratedDeriv_two_of_nonneg`: a nonnegative solution with zero initial
  values vanishes.
* `eq_heatCauchyPotential_of_nonneg`: **Widder's uniqueness theorem**, a nonnegative solution is
  the heat flow of its initial values.
* `eq_of_hasDerivAt_iteratedDeriv_two_of_nonneg`: two nonnegative solutions with the same initial
  values agree.
* `exists_tychonoffSolution_neg`: Tychonoff's solution takes negative values in every strip
  `(0, T) × ℝ`.

## References

* D. V. Widder, *Positive temperatures on an infinite rod*, Trans. Amer. Math. Soc. 55
  (1944), 85–95.
* N. Eldredge and L. Saloff-Coste, *Widder's representation theorem for symmetric local Dirichlet
  spaces*, arXiv:1204.1926, introduction.
-/

public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Real Set

variable {u v : ℝ → ℝ → ℝ} {c s t T : ℝ}

/-- The Gaussian weight `exp(-c y²)` is at most a multiple of the kernel `K_t(y)` when
`4ct ≥ 1`. -/
private theorem exp_neg_mul_sq_le_mul_heatKernel (ht : 0 < t) (hct : 1 ≤ 4 * c * t) (y : ℝ) :
    exp (-c * y ^ 2) ≤ (4 * π * t) ^ ((1 : ℝ) / 2) * heatKernel t y := by
  rw [heatKernel_real_apply, ← mul_assoc, ← rpow_add (by positivity), neg_div, add_neg_cancel,
    rpow_zero, one_mul, exp_le_exp, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hct (sq_nonneg y)]

/-- **Gaussian growth of the initial values.** Let `T > 0`. If `u` is a nonnegative supersolution
of the heat equation on `(0, T) × ℝ`, continuous on `[0, T) × ℝ`, then `y ↦ exp(-c y²) u(0, y)` is
integrable for every `c` with `4cT > 1`. -/
theorem integrable_exp_neg_mul_sq_mul_of_nonneg
    (hcont : ContinuousOn (Function.uncurry u) (Ico 0 T ×ˢ univ))
    (hcd : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y, ContDiffAt ℝ 2 (u r) y)
    (hdiff : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y, DifferentiableAt ℝ (fun q ↦ u q y) r)
    (hsup : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y, iteratedDeriv 2 (u r) y ≤ deriv (fun q ↦ u q y) r)
    (hnn : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y, 0 ≤ u r y)
    (hT : 0 < T) (hc : 1 < 4 * c * T) :
    Integrable fun y ↦ exp (-c * y ^ 2) * u 0 y := by
  have hc₀ : 0 < 4 * c := pos_of_mul_pos_left (one_pos.trans hc) hT.le
  obtain ⟨t, hct, htT⟩ := exists_between ((div_lt_iff₀' hc₀).mpr hc)
  have ht : 0 < t := (by positivity : 0 < 1 / (4 * c)).trans hct
  have hu₀ : Continuous (u 0) :=
    continuousOn_univ.mp (hcont.uncurry_left 0 (left_mem_Ico.mpr hT))
  have hK := (integrable_and_heatCauchyPotential_le_of_neg_le_mul_exp (a := 0) (C := 0) hcont hcd
    hdiff hsup (fun _ hr y ↦ by simpa using hnn hr y) le_rfl ht htT (by simp) 0).1
  refine (hK.const_mul ((4 * π * t) ^ ((1 : ℝ) / 2))).mono
    ((by fun_prop : Continuous fun y : ℝ ↦ exp (-c * y ^ 2)).mul hu₀).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [sub_zero, zero_sub, heatKernel_neg, ← mul_assoc, norm_mul, norm_mul _ (u 0 y)]
  gcongr
  rw [norm_of_nonneg (exp_pos _).le]
  exact (exp_neg_mul_sq_le_mul_heatKernel ht ((div_lt_iff₀' hc₀).mp hct).le y).trans
    (le_abs_self _)

section TimePrimitive

/-! ### The time primitive of a solution with zero initial values -/

variable
    (hcont : ContinuousOn (Function.uncurry u) (Ico 0 T ×ˢ univ))
    (hcd : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y, ContDiffAt ℝ 2 (u r) y)
    (hheat : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y,
      HasDerivAt (fun q ↦ u q y) (iteratedDeriv 2 (u r) y) r)
    (hreg : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (u p.1) p.2) (Ioo 0 T ×ˢ univ))

include hcont

/-- The time primitive is jointly continuous. -/
private theorem continuousOn_timePrimitive :
    ContinuousOn (Function.uncurry fun t x ↦ ∫ r in 0..t, u r x) (Ico 0 T ×ˢ univ) := by
  rcases le_or_gt T 0 with hT | hT
  · simp [Ico_eq_empty hT.not_gt]
  have h := Convex.contDiffOn_parametric_primitive (n := 0) (f := fun p : ℝ × ℝ ↦ u p.2 p.1)
    convex_univ (convex_Ico 0 T) uniqueDiffOn_univ (left_mem_Ico.mpr hT)
    (contDiffOn_zero.mpr (hcont.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩))
  exact (contDiffOn_zero.mp h).comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩

/-- The time derivative of the time primitive. -/
private theorem hasDerivAt_timePrimitive (ht : t ∈ Ioo 0 T) (x : ℝ) :
    HasDerivAt (fun s ↦ ∫ r in 0..s, u r x) (u t x) t := by
  obtain ⟨t', htt', ht'T⟩ := exists_between ht.2
  have hc := (hcont.uncurry_right x (mem_univ x)).mono (Icc_subset_Ico_right ht'T)
  have hmem : Icc 0 t' ∈ nhds t := Icc_mem_nhds ht.1 htt'
  exact intervalIntegral.integral_hasDerivAt_right
    ((hc.mono (Icc_subset_Icc_right htt'.le)).intervalIntegrable_of_Icc ht.1.le)
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t |>.filter_mono
      (by rw [nhdsWithin_eq_nhds.mpr hmem]))
    (hc.continuousAt hmem)

/-- The second primitive `∫₀ˣ (x - y) u(t, y) dy` in space is continuous in time. -/
private theorem continuousOn_integral_sub_smul (x : ℝ) :
    ContinuousOn (fun t ↦ ∫ y in 0..x, (x - y) • u t y) (Ico 0 T) := by
  have h := Convex.contDiffOn_parametric_primitive (n := 0)
    (f := fun p : ℝ × ℝ ↦ (x - p.2) • u p.1 p.2) (convex_Ico 0 T) convex_univ
    (uniqueDiffOn_Ico 0 T) (mem_univ 0) (contDiffOn_zero.mpr
      ((continuous_const.sub continuous_snd).continuousOn.smul hcont))
  exact (contDiffOn_zero.mp h).comp (Continuous.prodMk_left x).continuousOn
    fun _ ht ↦ ⟨ht, mem_univ x⟩

include hcd hheat hreg

/-- The time derivative of the second primitive `∫₀ˣ (x - y) u(t, y) dy` of a solution is the
Taylor remainder `u(t, x) - u(t, 0) - x ∂ₓu(t, 0)`. -/
private theorem hasDerivAt_integral_sub_smul (ht : t ∈ Ioo 0 T) (x : ℝ) :
    HasDerivAt (fun r ↦ ∫ y in 0..x, (x - y) • u r y)
      (u t x - u t 0 - x * deriv (u t) 0) t := by
  have hd {r : ℝ} (hr : r ∈ Ioo 0 T) (y : ℝ) :
      HasDerivAt (fun q ↦ (x - y) • u q y) ((x - y) • iteratedDeriv 2 (u r) y) r :=
    (hheat hr y).const_smul (x - y)
  have hw : Continuous fun p : ℝ × ℝ ↦ x - p.2 := by fun_prop
  have h := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ)
    (μ := volume) (f := fun r y ↦ (x - y) • u r y) (isOpen_Ioo.mem_nhds ht) (a := 0) (b := x)
    (hw.continuousOn.smul (hcont.mono (prod_mono Ioo_subset_Ico_self (subset_univ _))))
    (fun y _ r hr ↦ (hd hr y).differentiableAt.differentiableWithinAt)
    (((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp_continuousOn
      (hw.continuousOn.smul (hreg.mono (prod_mono subset_rfl (subset_univ _))))).congr
      fun p hp ↦ (hd hp.1 p.2).hasFDerivAt.fderiv)
  -- Taylor's formula evaluates the integral of `(x - y) ∂ₓ²u(t, y)`.
  have hu₂ : ContDiff ℝ 2 (u t) := contDiff_iff_contDiffAt.mpr (hcd ht)
  have hT := intervalIntegral.eq_add_sub_smul_add_integral_sub_smul (t₀ := 0) (t := x)
    (fun y _ ↦ (hu₂.differentiable two_ne_zero y).hasDerivAt)
    (fun y _ ↦ by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
        ((hu₂.differentiable_iteratedDeriv 1 (by norm_num)) y).hasDerivAt)
    (hu₂.continuous_iteratedDeriv 2 le_rfl).continuousOn
  have hi : IntervalIntegrable (fun y ↦ (x - y) • iteratedDeriv 2 (u t) y) volume 0 x :=
    ((continuous_const.sub continuous_id).smul
      (hu₂.continuous_iteratedDeriv 2 le_rfl)).intervalIntegrable 0 x
  refine h.hasDerivAt.congr_deriv ?_
  have hL : (∫ y in 0..x, ContinuousLinearMap.toSpanSingleton ℝ
      ((x - y) • iteratedDeriv 2 (u t) y)) =
        ContinuousLinearMap.toSpanSingleton ℝ (∫ y in 0..x, (x - y) • iteratedDeriv 2 (u t) y) :=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).toContinuousLinearMap
      |>.intervalIntegral_comp_comm hi
  simp only [(hd ht _).hasFDerivAt.fderiv, hL, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  simp only [sub_zero, smul_eq_mul] at hT ⊢
  linear_combination -hT

/-- **Spatial representation of the time primitive.** For a solution with zero initial values,
`U(t, x) = ∫₀ᵗ u(r, x) dr` is an affine function of `x` plus the second primitive
`∫₀ˣ (x - y) u(t, y) dy`. -/
private theorem timePrimitive_eq (hinit : ∀ y, u 0 y = 0) (ht : t ∈ Ico 0 T) (x : ℝ) :
    ∫ r in 0..t, u r x =
      (∫ r in 0..t, u r 0) + x * ((∫ r in 0..t, u r 1) - (∫ r in 0..t, u r 0) -
        ∫ y in 0..1, (1 - y) • u t y) + ∫ y in 0..x, (x - y) • u t y := by
  have hi (y : ℝ) : IntervalIntegrable (fun r ↦ u r y) volume 0 t :=
    ((hcont.uncurry_right y (mem_univ y)).mono
      (Icc_subset_Ico_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hJ (y : ℝ) := (continuousOn_integral_sub_smul hcont y).mono (Icc_subset_Ico_right ht.2)
  -- In `J(r, x) - x J(r, 1)` the slope `∂ₓu(r, 0)` cancels, so its time derivative is integrable.
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun r ↦ (∫ y in 0..x, (x - y) • u r y) - x * ∫ y in 0..1, (1 - y) • u r y)
    (f' := fun r ↦ u r x - u r 0 - x * (u r 1 - u r 0)) ht.1
    ((hJ x).sub (continuousOn_const.mul (hJ 1)))
    (fun r hr ↦ by
      have hr' : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans ht.2⟩
      exact ((hasDerivAt_integral_sub_smul hcont hcd hheat hreg hr' x).sub
        ((hasDerivAt_integral_sub_smul hcont hcd hheat hreg hr' 1).const_mul x)).congr_deriv
          (by ring))
    (((hi x).sub (hi 0)).sub (((hi 1).sub (hi 0)).const_mul x))
  rw [intervalIntegral.integral_sub ((hi x).sub (hi 0)) (((hi 1).sub (hi 0)).const_mul x),
    intervalIntegral.integral_sub (hi x) (hi 0), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hi 1) (hi 0)] at h
  simp only [hinit, smul_zero, intervalIntegral.integral_zero, mul_zero, sub_zero] at h
  linear_combination h

/-- The time primitive of a solution with zero initial values is `C²` in space, with second
derivative `∂ₓ²U(t, x) = u(t, x)`. -/
private theorem contDiff_and_iteratedDeriv_two_timePrimitive (hinit : ∀ y, u 0 y = 0)
    (ht : t ∈ Ico 0 T) :
    ContDiff ℝ 2 (fun x ↦ ∫ r in 0..t, u r x) ∧
      iteratedDeriv 2 (fun x ↦ ∫ r in 0..t, u r x) = u t := by
  have hc : Continuous (u t) := continuousOn_univ.mp (hcont.uncurry_left t ht)
  rw [show (fun x ↦ ∫ r in 0..t, u r x) = _ from
    funext (timePrimitive_eq hcont hcd hheat hreg hinit ht)]
  set A := ∫ r in 0..t, u r 0
  set B := (∫ r in 0..t, u r 1) - A - ∫ y in 0..1, (1 - y) • u t y
  have hflip : (fun x ↦ ∫ y in 0..x, (x - y) • u t y) = fun x ↦ ∫ y in x..0, (y - x) • u t y := by
    funext x
    rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    simp_rw [← neg_smul, neg_sub]
  have hJ : ContDiff ℝ 2 fun x ↦ ∫ y in 0..x, (x - y) • u t y := by
    rw [hflip]
    simpa using (contDiff_zero.mpr hc).contDiff_integral_sub_smul (n := 0) 0
  have hA : ContDiff ℝ 2 fun x ↦ A + x * B := by fun_prop
  refine ⟨hA.add hJ, funext fun x ↦ ?_⟩
  rw [iteratedDeriv_fun_add hA.contDiffAt hJ.contDiffAt, hflip]
  have hA₂ : iteratedDeriv 2 (fun x ↦ A + x * B) x = 0 :=
    congrFun (iteratedDeriv_two_const_add_smul A B) x
  rw [hA₂, zero_add, iteratedDeriv_succ, iteratedDeriv_one, hc.deriv_integral_sub_smul 0]
  exact (hc.integral_hasStrictDerivAt 0 x).hasDerivAt.deriv

end TimePrimitive

section Nonneg

variable
    (hcont : ContinuousOn (Function.uncurry u) (Ico 0 T ×ˢ univ))
    (hcd : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y, ContDiffAt ℝ 2 (u r) y)
    (hheat : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y,
      HasDerivAt (fun q ↦ u q y) (iteratedDeriv 2 (u r) y) r)
    (hreg : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (u p.1) p.2) (Ioo 0 T ×ˢ univ))
    (hnn : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y, 0 ≤ u r y)

include hcont hcd hheat hnn

/-- **Unit-interval averages of a nonnegative solution.** If `0 < s < t < T`, then the integrals
of `u(r, ·)` over `[x - 1, x + 1]` for `0 < r ≤ s` are at most a fixed multiple of
`exp(x² / (2(t - s)))`. -/
private theorem integral_slice_le {r : ℝ} (hr : r ∈ Ioc 0 s) (hst : s < t) (ht : t < T) (x : ℝ) :
    ∫ y in (x - 1)..(x + 1), u r y ≤
      (4 * π * t) ^ ((1 : ℝ) / 2) * exp ((4 * (t - s))⁻¹ * (2 * x ^ 2 + 2)) * u t 0 := by
  set b := (4 * (t - s))⁻¹
  have hts : 0 < t - s := sub_pos.mpr hst
  have hb : 0 < b := by positivity
  have hrt : r < t := hr.2.trans_lt hst
  have htr : 0 < t - r := sub_pos.mpr hrt
  have ht₀ : 0 < t := hr.1.trans hrt
  have hrT : r ∈ Ioo 0 T := ⟨hr.1, hrt.trans ht⟩
  obtain ⟨hi, hle⟩ := integrable_and_heatCauchyPotential_le_of_neg_le_mul_exp (a := 0) (C := 0)
    hcont hcd (fun _ hq y ↦ (hheat hq y).differentiableAt) (fun _ hq y ↦ (hheat hq y).deriv.ge)
    (fun _ hq y ↦ by simpa using hnn hq y) hr.1.le hrt ht (by simp) 0
  rw [heatCauchyPotential_eq_integral _ htr] at hle
  set M := (4 * π * t) ^ ((1 : ℝ) / 2) * exp (b * (2 * x ^ 2 + 2))
  have hM : 0 ≤ M := by positivity
  have hMK (y : ℝ) : 0 ≤ M * (heatKernel (t - r) (0 - y) * u r y) :=
    mul_nonneg hM (mul_nonneg (heatKernel_pos htr _).le (hnn hrT y))
  have hx : x - 1 ≤ x + 1 := by linarith
  have hu : IntervalIntegrable (u r) volume (x - 1) (x + 1) :=
    ((hcont.uncurry_left r (Ioo_subset_Ico_self hrT)).mono (subset_univ _)).intervalIntegrable
  calc ∫ y in (x - 1)..(x + 1), u r y
      ≤ ∫ y in (x - 1)..(x + 1), M * (heatKernel (t - r) (0 - y) * u r y) := by
        refine intervalIntegral.integral_mono_on hx hu
          (hi.const_mul M).intervalIntegrable fun y hy ↦ ?_
        rw [← mul_assoc]
        refine le_mul_of_one_le_left (hnn hrT y) ?_
        have hy2 : y ^ 2 ≤ 2 * x ^ 2 + 2 := by nlinarith [hy.1, hy.2, sq_nonneg (2 * x - y)]
        have hK := exp_neg_mul_sq_le_mul_heatKernel (c := b) htr
          (by simp only [b]; field_simp; linarith [hr.2]) y
        rw [zero_sub, heatKernel_neg]
        calc (1 : ℝ) ≤ exp (b * (2 * x ^ 2 + 2)) * exp (-b * y ^ 2) := by
              rw [← exp_add, one_le_exp_iff]
              nlinarith
          _ ≤ exp (b * (2 * x ^ 2 + 2)) * ((4 * π * t) ^ ((1 : ℝ) / 2) * heatKernel (t - r) y) := by
              gcongr
              refine hK.trans ?_
              gcongr
              · exact (heatKernel_pos htr y).le
              · linarith [hr.1]
          _ = M * heatKernel (t - r) y := by ring
    _ ≤ ∫ y, M * (heatKernel (t - r) (0 - y) * u r y) := by
        rw [intervalIntegral.integral_of_le hx]
        exact setIntegral_le_integral (hi.const_mul M) (ae_of_all _ hMK)
    _ ≤ M * u t 0 := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hle hM

include hreg

/-- **The mean value bound for the time primitive.** The time primitive `U(s, ·)` of a nonnegative
solution with zero initial values is convex, so `2 U(s, x)` is at most the integral of `U(s, ·)`
over `[x - 1, x + 1]`. -/
private theorem two_mul_timePrimitive_le (hinit : ∀ y, u 0 y = 0) (hs : s ∈ Ioo 0 T) (x : ℝ) :
    2 * ∫ q in 0..s, u q x ≤ ∫ q in 0..s, ∫ y in (x - 1)..(x + 1), u q y := by
  obtain ⟨hU, hU₂⟩ := contDiff_and_iteratedDeriv_two_timePrimitive hcont hcd hheat hreg hinit
    (Ioo_subset_Ico_self hs)
  -- The second derivative `u(s, ·)` is nonnegative, so the time primitive is convex in space.
  have hconv : ConvexOn ℝ univ fun x ↦ ∫ q in 0..s, u q x :=
    convexOn_of_deriv2_nonneg' convex_univ (hU.differentiable two_ne_zero).differentiableOn
      (by simpa only [iteratedDeriv_one] using
        (hU.differentiable_iteratedDeriv 1 (by norm_num)).differentiableOn)
      fun x _ ↦ by
        rw [← iteratedDeriv_eq_iterate, hU₂]
        exact hnn hs x
  have hmid := (hconv.subset (subset_univ _)
    (convex_Icc (x - 1) (x + 1))).sub_mul_le_intervalIntegral_midpoint (by linarith)
  rw [show (x - 1 + (x + 1)) / 2 = x by ring] at hmid
  have hswap : ∫ q in 0..s, ∫ y in (x - 1)..(x + 1), u q y =
      ∫ y in (x - 1)..(x + 1), ∫ q in 0..s, u q y := by
    refine intervalIntegral_intervalIntegral_swap (F := u) ?_
    rw [uIoc_of_le hs.1.le, uIoc_of_le (by linarith)]
    have hc := hcont.mono
      (prod_mono (Icc_subset_Ico_right hs.2) (subset_univ (Icc (x - 1) (x + 1))))
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  linarith

/-- **Tychonoff's bound for the time primitive** of a nonnegative solution with zero initial
values. -/
private theorem exists_timePrimitive_le (hinit : ∀ y, u 0 y = 0) (hs : 0 < s) (hsT : s < T) :
    ∃ C a, ∀ r ∈ Icc 0 s, ∀ x, ∫ q in 0..r, u q x ≤ C * exp (a * x ^ 2) := by
  obtain ⟨t, hst, ht⟩ := exists_between hsT
  have hnn' : ∀ q ∈ Icc 0 s, ∀ y, 0 ≤ u q y := fun q hq y ↦ by
    rcases hq.1.eq_or_lt with rfl | hq₀
    · exact (hinit y).ge
    · exact hnn ⟨hq₀, hq.2.trans_lt hsT⟩ y
  have hi (x : ℝ) : IntervalIntegrable (fun q ↦ u q x) volume 0 s :=
    ((hcont.uncurry_right x (mem_univ x)).mono
      (Icc_subset_Ico_right hsT)).intervalIntegrable_of_Icc hs.le
  set b := (4 * (t - s))⁻¹
  set A := (4 * π * t) ^ ((1 : ℝ) / 2)
  refine ⟨s * (A * exp (b * 2) * u t 0) / 2, b * 2, fun r hr x ↦ ?_⟩
  have hmid := two_mul_timePrimitive_le hcont hcd hheat hreg hnn hinit ⟨hs, hsT⟩ x
  have hbound : ∫ q in 0..s, ∫ y in (x - 1)..(x + 1), u q y ≤
      s * (A * exp (b * (2 * x ^ 2 + 2)) * u t 0) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s)
      (f := fun q ↦ ∫ y in (x - 1)..(x + 1), u q y)
      (C := A * exp (b * (2 * x ^ 2 + 2)) * u t 0) fun q hq ↦ ?_
    · rw [sub_zero, abs_of_pos hs, mul_comm] at h
      exact (le_abs_self _).trans h
    · rw [uIoc_of_le hs.le] at hq
      rw [norm_of_nonneg (intervalIntegral.integral_nonneg (by linarith) fun y _ ↦
        hnn' q (Ioc_subset_Icc_self hq) y)]
      exact integral_slice_le hcont hcd hheat hnn hq hst ht x
  calc ∫ q in 0..r, u q x ≤ ∫ q in 0..s, u q x := by
        refine intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2 ?_ (hi x)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
        exact hnn' q ⟨hq.1.le, hq.2⟩ x
    _ ≤ s * (A * exp (b * (2 * x ^ 2 + 2)) * u t 0) / 2 := by linarith
    _ = _ := by
        rw [show b * (2 * x ^ 2 + 2) = b * 2 + b * 2 * x ^ 2 by ring, exp_add]
        ring

/-- **Widder's uniqueness theorem for zero initial values.** Let `u` be continuous on
`[0, T) × ℝ` and, on `(0, T) × ℝ`, a nonnegative solution of `∂ₜu = ∂ₓ²u` which is `C²` in space
with `∂ₓ²u` jointly continuous. If `u(0, ·) = 0`, then `u = 0` on `[0, T) × ℝ`. -/
theorem eq_zero_of_hasDerivAt_iteratedDeriv_two_of_nonneg (hinit : ∀ y, u 0 y = 0) :
    ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ x, u t x = 0 := by
  intro t ht x
  rcases ht.1.eq_or_lt with rfl | ht₀
  · exact hinit x
  obtain ⟨s, hts, hsT⟩ := exists_between ht.2
  have hs : 0 < s := ht₀.trans hts
  obtain ⟨C, a, hC⟩ := exists_timePrimitive_le hcont hcd hheat hreg hnn hinit hs hsT
  set U : ℝ → ℝ → ℝ := fun r y ↦ ∫ q in 0..r, u q y
  have hU {r : ℝ} (hr : r ∈ Ioo 0 s) :=
    contDiff_and_iteratedDeriv_two_timePrimitive hcont hcd hheat hreg hinit
      (⟨hr.1.le, hr.2.trans hsT⟩ : r ∈ Ico 0 T)
  have hUt {r : ℝ} (hr : r ∈ Ioo 0 s) (y : ℝ) : HasDerivAt (fun q ↦ U q y) (u r y) r :=
    hasDerivAt_timePrimitive hcont ⟨hr.1, hr.2.trans hsT⟩ y
  -- Tychonoff's comparison principle for `U`, a solution with zero initial values.
  have hle := nonpos_of_deriv_le_iteratedDeriv_two_of_le_mul_exp (u := U) (T := s)
    ((continuousOn_timePrimitive hcont).mono (prod_mono (Ico_subset_Ico_right hsT.le) subset_rfl))
    (fun r hr _ ↦ (hU hr).1.contDiffAt) (fun r hr y ↦ (hUt hr y).differentiableAt)
    (fun r hr y ↦ by rw [(hUt hr y).deriv, (hU hr).2])
    (fun r hr y ↦ hC r (Ioo_subset_Icc_self hr) y) (fun y ↦ by simp [U])
  have hzero {r : ℝ} (hr : r ∈ Ioo 0 s) : U r x = 0 :=
    le_antisymm (hle (Ioo_subset_Ico_self hr) x) <|
      intervalIntegral.integral_nonneg hr.1.le fun q hq ↦ by
        rcases hq.1.eq_or_lt with rfl | hq₀
        · exact (hinit x).ge
        · exact hnn ⟨hq₀, (hq.2.trans_lt hr.2).trans hsT⟩ x
  have hev : (fun r ↦ U r x) =ᶠ[nhds t] fun _ ↦ 0 := by
    filter_upwards [Ioo_mem_nhds ht₀ hts] with r hr using hzero hr
  exact (hUt ⟨ht₀, hts⟩ x).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)

end Nonneg

/-- The second space derivative of the heat flow of data of Gaussian growth is jointly continuous
on time intervals where `4ct < 1`. -/
private theorem continuousOn_iteratedDeriv_two_heatCauchyPotential {g : ℝ → ℝ} {R : ℝ}
    (hg : Integrable fun y ↦ exp (-c * y ^ 2) * g y) (hR : ∀ r ∈ Ioo 0 R, 4 * c * r < 1) :
    ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (heatCauchyPotential g p.1) p.2)
      (Ioo 0 R ×ˢ univ) := by
  have hsm : ContDiffOn ℝ 2 (Function.uncurry (heatCauchyPotential g)) (Ioo 0 R ×ˢ univ) :=
    ((contDiffOn_heatCauchyPotential_of_integrable_exp_mul hg).of_le (by simp)).mono
      fun p hp ↦ ⟨hp.1.1, hR p.1 hp.1⟩
  simpa only [iteratedDerivWithin_univ, Function.uncurry_apply_pair] using
    hsm.continuousOn_iteratedDerivWithin_prod_right (isOpen_Ioo.prod isOpen_univ).uniqueDiffOn
      2 le_rfl

/-- **Widder's uniqueness theorem.** Let `u` be continuous on `[0, T) × ℝ` and, on `(0, T) × ℝ`, a
nonnegative solution of `∂ₜu = ∂ₓ²u` which is `C²` in space with `∂ₓ²u` jointly continuous. Then
`u(t, ·)` is the heat flow of `u(0, ·)` for every `t ∈ [0, T)`. If `u` is jointly `C²` on
`(0, T) × ℝ`, the continuity of `∂ₓ²u` is
`ContDiffOn.continuousOn_iteratedDerivWithin_prod_right`. -/
theorem eq_heatCauchyPotential_of_nonneg
    (hcont : ContinuousOn (Function.uncurry u) (Ico 0 T ×ˢ univ))
    (hcd : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y, ContDiffAt ℝ 2 (u r) y)
    (hheat : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y,
      HasDerivAt (fun q ↦ u q y) (iteratedDeriv 2 (u r) y) r)
    (hreg : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (u p.1) p.2) (Ioo 0 T ×ˢ univ))
    (hnn : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y, 0 ≤ u r y)
    (ht : t ∈ Ico 0 T) (x : ℝ) :
    u t x = heatCauchyPotential (u 0) t x := by
  have hT : 0 < T := ht.1.trans_lt ht.2
  have hdiff : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y, DifferentiableAt ℝ (fun q ↦ u q y) r :=
    fun _ hr y ↦ (hheat hr y).differentiableAt
  have hsup : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y, iteratedDeriv 2 (u r) y ≤ deriv (fun q ↦ u q y) r :=
    fun _ hr y ↦ (hheat hr y).deriv.ge
  -- Work on `[0, R)` with `t < R < T`, where the potential of `u(0, ·)` is a classical solution.
  obtain ⟨R, htR, hRT⟩ := exists_between ht.2
  have hR : 0 < R := ht.1.trans_lt htR
  obtain ⟨b, hbT, hbR⟩ := exists_between (one_div_lt_one_div_of_lt hR hRT)
  set c := b / 4
  have hcb : 4 * c = b := mul_div_cancel₀ b four_ne_zero
  have hcR : 4 * c * R < 1 := by rw [hcb]; exact (lt_div_iff₀ hR).mp hbR
  have hc : 0 < 4 * c := by rw [hcb]; exact (one_div_pos.mpr hT).trans hbT
  have hu₀ : Continuous (u 0) :=
    continuousOn_univ.mp (hcont.uncurry_left 0 (left_mem_Ico.mpr hT))
  have hg : Integrable fun y ↦ exp (-c * y ^ 2) * u 0 y :=
    integrable_exp_neg_mul_sq_mul_of_nonneg hcont hcd hdiff hsup hnn hT
      (by rw [hcb]; exact (div_lt_iff₀ hT).mp hbT)
  have htime {r : ℝ} (hr : r < R) : 4 * c * r < 1 := (mul_lt_mul_of_pos_left hr hc).trans hcR
  have hsub : Ioo 0 R ⊆ Ioo 0 T := Ioo_subset_Ioo_right hRT.le
  have hP {r : ℝ} (hr : r ∈ Ioo 0 R) : ContDiff ℝ 2 (heatCauchyPotential (u 0) r) :=
    (contDiff_heatCauchyPotential_of_integrable_exp_mul hg hr.1 (htime hr.2)).of_le (by simp)
  have hit {r : ℝ} (hr : r ∈ Ioo 0 R) (y : ℝ) :
      iteratedDeriv 2 (fun z ↦ u r z - heatCauchyPotential (u 0) r z) y =
        iteratedDeriv 2 (u r) y - iteratedDeriv 2 (heatCauchyPotential (u 0) r) y :=
    iteratedDeriv_fun_sub (hcd (hsub hr) y) (hP hr).contDiffAt
  -- The difference is a nonnegative solution with zero initial values.
  refine sub_eq_zero.mp <| eq_zero_of_hasDerivAt_iteratedDeriv_two_of_nonneg
    (u := fun r y ↦ u r y - heatCauchyPotential (u 0) r y) (T := R)
    ((hcont.mono (prod_mono (Ico_subset_Ico_right hRT.le) subset_rfl)).sub
      ((continuousOn_heatCauchyPotential_of_integrable_exp_mul hu₀ hg).mono
        fun p hp ↦ htime hp.1.2))
    (fun r hr y ↦ (hcd (hsub hr) y).sub (hP hr).contDiffAt)
    (fun r hr y ↦ ?_)
    (((hreg.mono (prod_mono hsub subset_rfl)).sub
      (continuousOn_iteratedDeriv_two_heatCauchyPotential hg fun _ hr ↦ htime hr.2)).congr
        fun p hp ↦ hit hp.1 p.2)
    (fun r hr y ↦ ?_) (fun y ↦ by simp) ⟨ht.1, htR⟩ x
  · rw [hit hr y]
    exact (hheat (hsub hr) y).sub
      (hasDerivAt_heatCauchyPotential_of_integrable_exp_mul hg hr.1 (htime hr.2) y)
  · have h := (integrable_and_heatCauchyPotential_le_of_neg_le_mul_exp (a := 0) (C := 0) hcont hcd
      hdiff hsup (fun _ hq z ↦ by simpa using hnn hq z) le_rfl hr.1 (hsub hr).2 (by simp) y).2
    rw [sub_zero] at h
    exact sub_nonneg.mpr h

/-- **Nonnegative solutions are determined by their initial values.** Two nonnegative solutions
of `∂ₜu = ∂ₓ²u` on `(0, T) × ℝ`, continuous on `[0, T) × ℝ` and `C²` in space with jointly
continuous second derivative on `(0, T) × ℝ`, which agree at time `0`, agree on `[0, T) × ℝ`. -/
theorem eq_of_hasDerivAt_iteratedDeriv_two_of_nonneg
    (hucont : ContinuousOn (Function.uncurry u) (Ico 0 T ×ˢ univ))
    (hvcont : ContinuousOn (Function.uncurry v) (Ico 0 T ×ˢ univ))
    (hucd : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y, ContDiffAt ℝ 2 (u r) y)
    (hvcd : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y, ContDiffAt ℝ 2 (v r) y)
    (huheat : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y,
      HasDerivAt (fun q ↦ u q y) (iteratedDeriv 2 (u r) y) r)
    (hvheat : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y,
      HasDerivAt (fun q ↦ v q y) (iteratedDeriv 2 (v r) y) r)
    (hureg : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (u p.1) p.2) (Ioo 0 T ×ˢ univ))
    (hvreg : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (v p.1) p.2) (Ioo 0 T ×ˢ univ))
    (hunn : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y, 0 ≤ u r y)
    (hvnn : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y, 0 ≤ v r y)
    (hinit : ∀ y, u 0 y = v 0 y) (ht : t ∈ Ico 0 T) (x : ℝ) : u t x = v t x := by
  rw [eq_heatCauchyPotential_of_nonneg hucont hucd huheat hureg hunn ht x, funext hinit,
    ← eq_heatCauchyPotential_of_nonneg hvcont hvcd hvheat hvreg hvnn ht x]

/-- **Nonnegativity cannot be dropped in Widder's theorem.** Tychonoff's solution, which has zero
initial values and is not zero, takes negative values in every strip `(0, T) × ℝ`. -/
theorem exists_tychonoffSolution_neg (hT : 0 < T) :
    ∃ t ∈ Ioo 0 T, ∃ x, tychonoffSolution t x < 0 := by
  by_contra! hnn
  have hsm := contDiff_uncurry_tychonoffSolution
  have hreg : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (tychonoffSolution p.1) p.2)
      (Ioo 0 T ×ˢ univ) := by
    simpa only [iteratedDerivWithin_univ, Function.uncurry_apply_pair] using
      hsm.contDiffOn.continuousOn_iteratedDerivWithin_prod_right
        (isOpen_Ioo.prod isOpen_univ).uniqueDiffOn 2 (by simp)
  have h := eq_zero_of_hasDerivAt_iteratedDeriv_two_of_nonneg hsm.continuous.continuousOn
    (fun r _ y ↦ ((hsm.of_le (by simp)).comp (contDiff_prodMk_right r)).contDiffAt)
    (fun r _ y ↦ hasDerivAt_tychonoffSolution r y) hreg hnn
    (tychonoffSolution_of_nonpos le_rfl) ⟨(half_pos hT).le, half_lt_self hT⟩ 0
  rw [tychonoffSolution_zero_right] at h
  exact (tychonoffProfile_pos (half_pos hT)).ne' h

end TauCeti.PDE
