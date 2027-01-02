/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Order.LeadingCoefficient
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodStrip
import TauCeti.Analysis.Complex.UpperHalfPlane.ResToImagAxis
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.NumberTheory.ModularForms.Cusps.ModularGroup

/-!
# Radial asymptotics at rational cusps

Let `σ = [a, b; c, d]` be a matrix of determinant one with `c ≠ 0`, and let `f` be a function on the
upper half-plane such that `f ∘ σ` is periodic of width `h` and meromorphic at `i∞`, of order `v`
and with leading coefficient `A`. This file describes `f` on the vertical line above the cusp
`σ ∞ = a / c`. Since `a / c + i y = σ (-d / c + i / (c ^ 2 y))`, the uniform remainder at `i∞` gives
`f (a / c + i y) = exp (-2 π v / (c ^ 2 y)) (A exp (-2 π i v d / c) + O(exp (-2 π / (h c ^ 2 y))))`
as `y → 0⁺`. So `f` decays along this line if `v > 0` and grows exponentially in `1 / y` if `v < 0`,
and a bound `f (a / c + i y) = O(exp (M / y))` is equivalent to the lower bound
`v ≥ -(M c ^ 2 / (2 π))` for the order. At the cusp `∞` the same comparison holds on any vertical
line.

The order and the leading coefficient of `f ∘ σ` are those of `UpperHalfPlane.orderAtInfty` and
`TauCeti.UpperHalfPlane.leadingCoeffAtInfty`. For `σ ∈ SL(2, ℤ)` the order depends only on the cusp
`σ ∞`, while the leading coefficient depends on `σ`.

The radial statements hold for matrices over any ring `R` with an algebra map to `ℝ`. For
`R = ℤ`, `simp` turns the algebra map into the integer cast.

## Main results

* `TauCeti.UpperHalfPlane.orderAtInfty_comp_smul_eq_of_smul_infty_eq`: the order of `f ∘ σ` depends
  only on `σ ∞`.
* `TauCeti.UpperHalfPlane.leadingCoeffAtInfty_comp_smul_mul_T_zpow`: replacing `σ` by `σ T ^ n`
  multiplies the leading coefficient by `exp (2 π i v n)`.
* `TauCeti.UpperHalfPlane.isBigO_vertical_iff_le_orderAtInfty`: the comparison rule at `∞`.
* `TauCeti.UpperHalfPlane.orderAtInfty_eq_of_tendsto_vertical`,
  `TauCeti.UpperHalfPlane.leadingCoeffAtInfty_eq_of_tendsto_vertical`: a nonzero limit along one
  vertical line determines the order and the leading coefficient.
* `TauCeti.UpperHalfPlane.eq_zero_of_tendsto_rpow_mul_exp_mul_norm`: the leading term along a
  vertical line contains no power of `t`, also for functions that are periodic up to a constant.
  `TauCeti.UpperHalfPlane.eq_zero_of_tendsto_rpow_mul_exp_mul_norm_of_meromorphicAt` is the version
  for a periodic function that is meromorphic at the cusp.
* `TauCeti.UpperHalfPlane.isBigO_exp_mul_radial_sub`: the radial expansion with its remainder.
* `TauCeti.UpperHalfPlane.isTheta_radial`: the exact radial rate.
* `TauCeti.UpperHalfPlane.isBigO_radial_iff_le_orderAtInfty`: the comparison rule at a finite cusp.
* `TauCeti.IsWeakForm.isBigO_radial_iff_le_orderAtInfty`: the comparison rule for weakly holomorphic
  modular functions on subgroups of `SL(2, ℤ)` of positive strict level.

## References

* S. Garoufalidis, D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55 (2021),
  proof of Proposition 7.1; arXiv:1812.07690.
* F. Calegari, S. Garoufalidis, D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  conjecture*, Ann. Sci. Éc. Norm. Supér. 56 (2023), proof of Theorem 7.5; arXiv:1712.04887.
-/

public section

open UpperHalfPlane Filter Function Asymptotics Complex Topology OnePoint
open Matrix.SpecialLinearGroup (mapGL)
open scoped Real MatrixGroups ModularForm Manifold

namespace TauCeti.UpperHalfPlane

/-! ### Change of representative of a cusp -/

/-- The order at the cusp `σ ∞` does not change when `σ` is multiplied on the right by a power of
`T`. -/
theorem orderAtInfty_comp_smul_mul_T_zpow {E : Type*} [Norm E] (f : ℍ → E) (σ : SL(2, ℤ)) (n : ℤ) :
    orderAtInfty (fun τ ↦ f ((σ * ModularGroup.T ^ n) • τ)) = orderAtInfty fun τ ↦ f (σ • τ) := by
  simpa only [mul_smul, modular_T_zpow_smul] using
    orderAtInfty_vadd (f := fun τ ↦ f (σ • τ)) (n : ℝ)

/-- Multiplying `σ` on the right by `T ^ n` multiplies the leading coefficient of `f ∘ σ` by
`exp (2 π i v n)`, where `v` is the order, read as `0` if it is infinite. -/
theorem leadingCoeffAtInfty_comp_smul_mul_T_zpow (f : ℍ → ℂ) (σ : SL(2, ℤ)) (n : ℤ) :
    leadingCoeffAtInfty (fun τ ↦ f ((σ * ModularGroup.T ^ n) • τ)) =
      cexp (2 * π * I * (orderAtInfty fun τ ↦ f (σ • τ)).toReal * n) *
        leadingCoeffAtInfty fun τ ↦ f (σ • τ) := by
  simpa only [mul_smul, modular_T_zpow_smul, ofReal_intCast] using
    leadingCoeffAtInfty_vadd (fun τ ↦ f (σ • τ)) (n : ℝ)

/-- **The order at a cusp does not depend on the matrix.** If `σ` and `σ'` send `∞` to the same
cusp, then `f ∘ σ` and `f ∘ σ'` have the same order at infinity. -/
theorem orderAtInfty_comp_smul_eq_of_smul_infty_eq {E : Type*} [Norm E] (f : ℍ → E)
    {σ σ' : SL(2, ℤ)} (h : mapGL ℝ σ • (∞ : OnePoint ℝ) = mapGL ℝ σ' • ∞) :
    orderAtInfty (fun τ ↦ f (σ • τ)) = orderAtInfty fun τ ↦ f (σ' • τ) := by
  obtain ⟨n, rfl | rfl⟩ := ModularGroup.mapGL_smul_infty_eq_mapGL_smul_infty_iff.mp h <;>
    simp only [ModularGroup.SL_neg_smul, orderAtInfty_comp_smul_mul_T_zpow]

/-! ### Approach to `i∞` along a vertical line -/

/-- **Comparison rule at infinity.** For a function meromorphic at the cusp, a bound
`O(exp (-2 π t s))` along a single vertical line `x + i t` already forces the order at infinity to
be at least `s`. -/
theorem isBigO_vertical_iff_le_orderAtInfty {f : ℍ → ℂ} {h : ℝ} (hh : 0 < h)
    (hper : Periodic (f ∘ ofComplex) h) (hf : MeromorphicAt (cuspFunction h f) 0) (x s : ℝ) :
    ((fun t : ℝ ↦ f (ofComplex (x + t * I))) =O[atTop] fun t ↦ Real.exp (-(2 * π * t * s))) ↔
      s ≤ orderAtInfty f := by
  have hv := tendsto_ofComplex_add_mul_I_atTop_atImInfty x
  have him : ∀ᶠ t : ℝ in atTop, (ofComplex (x + t * I)).im = t :=
    (eventually_gt_atTop 0).mono fun t ht ↦ im_ofComplex_add_mul_I ht
  refine ⟨fun hO ↦ ?_, fun hs ↦ ?_⟩
  · by_contra! hlt
    have hθ := (isTheta_exp_toReal_orderAtInfty hh hper hf hlt.ne_top).comp_tendsto hv
    rw [← EReal.coe_toReal hlt.ne_top (orderAtInfty_ne_bot hh hper hf), EReal.coe_lt_coe_iff] at hlt
    have hb := Real.isBigO_exp_comp_exp_comp.mp ((hθ.symm.isBigO.congr' (him.mono fun t ht ↦ by
      rw [comp_apply, ht]) .rfl).trans hO)
    refine not_isBoundedUnder_of_tendsto_atTop (l := atTop) ?_ hb
    refine (tendsto_id.const_mul_atTop (show 0 < 2 * π * (s - (orderAtInfty f).toReal) by
      have := sub_pos.mpr hlt; positivity)).congr fun t ↦ ?_
    simp only [id, Pi.sub_apply]
    ring
  · refine (((isBigO_exp_iff_le_orderAtInfty hh hper hf s).mpr hs).comp_tendsto hv).congr' .rfl
      (him.mono fun t ht ↦ ?_)
    rw [comp_apply, ht]

/-- **The order at infinity is detected on one vertical line.** For a function meromorphic at the
cusp, a nonzero limit of `exp (-2 π i v τ) f τ` along a single vertical line `τ = x + i t` already
shows that `f` has order `v` at infinity. -/
theorem orderAtInfty_eq_of_tendsto_vertical {f : ℍ → ℂ} {h v : ℝ} {a : ℂ} (hh : 0 < h)
    (hper : Periodic (f ∘ ofComplex) h) (hf : MeromorphicAt (cuspFunction h f) 0) (x : ℝ)
    (ha : a ≠ 0)
    (hlim : Tendsto (fun t : ℝ ↦ cexp (-(2 * π * I * v * (x + t * I))) * f (ofComplex (x + t * I)))
      atTop (𝓝 a)) : orderAtInfty f = v := by
  have hv := tendsto_ofComplex_add_mul_I_atTop_atImInfty x
  have hlim' : Tendsto ((fun τ : ℍ ↦ cexp (-(2 * π * I * v * τ)) * f τ) ∘
      fun t : ℝ ↦ ofComplex (x + t * I)) atTop (𝓝 a) :=
    hlim.congr' ((eventually_gt_atTop 0).mono fun t ht ↦ by
      rw [comp_apply, coe_ofComplex_add_mul_I ht])
  refine le_antisymm (le_of_not_gt fun hlt ↦ ha (tendsto_nhds_unique hlim'
      ((tendsto_cexp_mul_zero_of_lt_orderAtInfty hlt).comp hv)))
    ((isBigO_vertical_iff_le_orderAtInfty hh hper hf x v).mp ?_)
  refine (isBigO_map.mp (isTheta_exp_of_tendsto_cexp_mul ha
    (tendsto_map'_iff.mpr hlim')).isBigO).congr' .rfl ((eventually_gt_atTop 0).mono fun t ht ↦ ?_)
  rw [comp_apply, im_ofComplex_add_mul_I ht]

/-- For a function meromorphic at the cusp, a nonzero limit of `exp (-2 π i v τ) f τ` along a single
vertical line `τ = x + i t` is the leading coefficient of `f`. -/
theorem leadingCoeffAtInfty_eq_of_tendsto_vertical {f : ℍ → ℂ} {h v : ℝ} {a : ℂ} (hh : 0 < h)
    (hper : Periodic (f ∘ ofComplex) h) (hf : MeromorphicAt (cuspFunction h f) 0) (x : ℝ)
    (ha : a ≠ 0)
    (hlim : Tendsto (fun t : ℝ ↦ cexp (-(2 * π * I * v * (x + t * I))) * f (ofComplex (x + t * I)))
      atTop (𝓝 a)) : leadingCoeffAtInfty f = a := by
  refine tendsto_nhds_unique ((tendsto_cexp_mul_leadingCoeffAtInfty hh hper hf).comp
    (tendsto_ofComplex_add_mul_I_atTop_atImInfty x)) (hlim.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [comp_apply, orderAtInfty_eq_of_tendsto_vertical hh hper hf x ha hlim, EReal.toReal_coe,
    coe_ofComplex_add_mul_I ht]

/-- **No power of `t` occurs along a vertical line**, for periodic functions. Let `F` be
`h`-periodic and meromorphic at the cusp. If `t ^ s exp (b t) ‖F (x + i t)‖` has a nonzero limit as
`t → ∞`, then `s = 0`. -/
theorem eq_zero_of_tendsto_rpow_mul_exp_mul_norm_of_meromorphicAt {F : ℍ → ℂ} {h : ℝ}
    (hh : 0 < h) (hper : Periodic (F ∘ ofComplex) h) (hmer : MeromorphicAt (cuspFunction h F) 0)
    {x s b r : ℝ} (hr : r ≠ 0) (hlim : Tendsto (fun t : ℝ ↦ t ^ s * Real.exp (b * t) *
      ‖F (ofComplex (x + t * I))‖) atTop (𝓝 r)) : s = 0 := by
  have hline := tendsto_ofComplex_add_mul_I_atTop_atImInfty x
  have hlead := ((tendsto_cexp_mul_leadingCoeffAtInfty hh hper hmer).comp hline).norm
  set v := (orderAtInfty F).toReal
  have hL : ‖leadingCoeffAtInfty F‖ ≠ 0 := norm_ne_zero_iff.2 fun hL ↦ by
    have h0 := (orderAtInfty_eq_top_iff_eventuallyEq_zero hh hper hmer).mp
      ((leadingCoeffAtInfty_eq_zero_iff hh hper hmer).mp hL)
    refine hr (tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_))
    exact (hline.eventually h0).mono fun t ht ↦ by simp [ht]
  refine (Real.eq_zero_and_eq_zero_of_tendsto_rpow_mul_exp (b := b - 2 * π * v)
    (div_ne_zero hr hL) ((hlim.div hlead hL).congr' ?_)).1
  filter_upwards [eventually_gt_atTop 0, hlim.eventually_ne hr] with t ht hF
  have hv : ‖cexp (-(2 * π * I * v * (ofComplex (x + t * I) : ℍ)))‖ = Real.exp (2 * π * v * t) := by
    rw [coe_ofComplex_add_mul_I ht, Complex.norm_exp]
    simp
  replace hF := right_ne_zero_of_mul hF
  simp only [Pi.div_apply, comp_apply, norm_mul, hv]
  rw [show b * t = (b - 2 * π * v) * t + 2 * π * v * t by ring, Real.exp_add]
  field_simp

/-- **No power of `t` occurs along a vertical line.** Let `f` be holomorphic on the upper half-plane
with `f (τ + h) = μ f(τ)` for a constant `μ`, of at most exponential growth on the half-strip
`0 ≤ Re τ ≤ h`. If `t ^ s exp (b t) ‖f (x + i t)‖` has a nonzero limit as `t → ∞`, then `s = 0`. -/
theorem eq_zero_of_tendsto_rpow_mul_exp_mul_norm {f : ℍ → ℂ} (hhol : MDiff f) {h : ℝ} (hh : 0 < h)
    {μ : ℂ} (hμ : ∀ τ : ℍ, f (h +ᵥ τ) = μ * f τ) {A B C : ℝ}
    (hbound : ∀ τ : ℍ, 0 ≤ τ.re → τ.re ≤ h → C ≤ τ.im → ‖f τ‖ ≤ A * Real.exp (B * τ.im))
    {x s b r : ℝ} (hr : r ≠ 0) (hlim : Tendsto (fun t : ℝ ↦ t ^ s * Real.exp (b * t) *
      ‖f (ofComplex (x + t * I))‖) atTop (𝓝 r)) : s = 0 := by
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    refine hr (tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun t ↦ ?_))
    have h0 : f (ofComplex (x + t * I)) = 0 := by simpa using hμ (-h +ᵥ ofComplex (x + t * I))
    rw [h0, norm_zero, mul_zero]
  -- an exponential factor turns `f` into a periodic function `F`
  set κ : ℂ := Complex.log μ / (2 * π * I * h)
  set F : ℍ → ℂ := fun τ ↦ cexp (-(2 * π * I * κ * τ)) * f τ
  have hF (τ : ℍ) : ‖F τ‖ = Real.exp (2 * π * (κ.im * τ.re + κ.re * τ.im)) * ‖f τ‖ := by
    simp only [F, norm_mul, Complex.norm_exp]
    congr 2
    simp
    ring
  have hper : Periodic (F ∘ ofComplex) h := UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
    have hκ : 2 * π * I * κ * h = Complex.log μ := by
      have : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
      simp only [κ]
      field_simp
    simp only [F, hμ, coe_vadd]
    rw [mul_add, hκ, neg_add, Complex.exp_add, Complex.exp_neg, Complex.exp_log hμ0]
    field_simp
  have hmer : MeromorphicAt (cuspFunction h F) 0 := by
    refine meromorphicAt_cuspFunction_of_isBigO_exp hh hper (.of_forall fun τ ↦ ?_)
      (isBigO_exp_of_periodic_of_strip_bound (A := Real.exp (2 * π * (|κ.im| * h)) * A)
        (B := 2 * π * κ.re + B) (C := C) hh hper fun τ h₀ h₁ hτ ↦ ?_)
    · exact ((Complex.differentiable_exp.comp ((differentiable_id.const_mul _).neg)).mdifferentiable
        |>.comp mdifferentiable_coe).mul hhol τ
    · rw [hF, add_mul, Real.exp_add, mul_mul_mul_comm, ← Real.exp_add]
      refine mul_le_mul (Real.exp_le_exp.2 ?_) (hbound τ h₀ h₁ hτ) (norm_nonneg _)
        (Real.exp_pos _).le
      rw [mul_add, ← mul_assoc _ κ.re]
      gcongr
      exact le_abs_self _
  refine eq_zero_of_tendsto_rpow_mul_exp_mul_norm_of_meromorphicAt hh hper hmer (x := x)
    (b := b - 2 * π * κ.re) (mul_ne_zero hr (Real.exp_pos (2 * π * (κ.im * x))).ne')
    ((hlim.mul_const _).congr' ((eventually_gt_atTop 0).mono fun t ht ↦ ?_))
  have hre : (ofComplex (x + t * I) : ℍ).re = x := by
    rw [← coe_re, coe_ofComplex_add_mul_I ht]
    simp
  beta_reduce
  rw [hF, hre, im_ofComplex_add_mul_I ht,
    show b * t = (b - 2 * π * κ.re) * t + 2 * π * (κ.re * t) by ring, mul_add (2 * π),
    Real.exp_add, Real.exp_add]
  ring

/-! ### Radial approach to a cusp -/

section Radial

variable {R : Type*} [CommRing R] [Algebra R ℝ] {σ : SL(2, R)}

variable {f : ℍ → ℂ} {h : ℝ}

/-- As `y → 0⁺`, the values of `f` at `a / c + i y` are those of `f ∘ σ` high up on the vertical
line through `-d / c`. -/
private theorem eventuallyEq_radial (f : ℍ → ℂ) (hc : algebraMap R ℝ (σ 1 0) ≠ 0) :
    (fun y : ℝ ↦ f (σ • ofComplex ((-(algebraMap R ℝ (σ 1 1) / algebraMap R ℝ (σ 1 0)) : ℝ) +
        ((algebraMap R ℝ (σ 1 0) ^ 2 * y)⁻¹ : ℝ) * I))) =ᶠ[𝓝[>] 0]
      fun y ↦ f (ofComplex ((algebraMap R ℝ (σ 0 0) / algebraMap R ℝ (σ 1 0) : ℝ) + y * I)) :=
  eventually_nhdsWithin_of_forall fun _ hy ↦
    congrArg f (smul_ofComplex_neg_div_add_mul_I hc hy)

/-- **Radial expansion at a finite cusp.** Let `σ = [a, b; c, d]` with `c ≠ 0`, and suppose that
`f ∘ σ` is `h`-periodic and meromorphic at `i∞`, of order `v`, read as `0` if the order is `⊤`, and
with leading coefficient `A`. Then
`exp (2 π v / (c ^ 2 y)) f (a / c + i y) = A exp (-2 π i v d / c) + O(exp (-2 π / (h c ^ 2 y)))`
as `y → 0⁺`. -/
theorem isBigO_exp_mul_radial_sub (hc : algebraMap R ℝ (σ 1 0) ≠ 0) (hh : 0 < h)
    (hper : Periodic ((fun τ ↦ f (σ • τ)) ∘ ofComplex) h)
    (hf : MeromorphicAt (cuspFunction h fun τ ↦ f (σ • τ)) 0) :
    (fun y : ℝ ↦ (Real.exp (2 * π * (orderAtInfty fun τ ↦ f (σ • τ)).toReal /
          (algebraMap R ℝ (σ 1 0) ^ 2 * y)) : ℂ) *
        f (ofComplex ((algebraMap R ℝ (σ 0 0) / algebraMap R ℝ (σ 1 0) : ℝ) + y * I)) -
      leadingCoeffAtInfty (fun τ ↦ f (σ • τ)) *
        cexp (-(2 * π * I * (orderAtInfty fun τ ↦ f (σ • τ)).toReal *
          (algebraMap R ℝ (σ 1 1) / algebraMap R ℝ (σ 1 0) : ℝ)))) =O[𝓝[>] 0]
      fun y ↦ Real.exp (-(2 * π / (h * algebraMap R ℝ (σ 1 0) ^ 2 * y))) := by
  set v := (orderAtInfty fun τ ↦ f (σ • τ)).toReal
  set u : ℂ := cexp (-(2 * π * I * v * (algebraMap R ℝ (σ 1 1) / algebraMap R ℝ (σ 1 0) : ℝ)))
  refine (((isBigO_cexp_mul_sub_leadingCoeffAtInfty hh hper hf).comp_tendsto
    (tendsto_ofComplex_neg_div_add_mul_I_atImInfty hc)).const_mul_left u).congr' ?_ ?_
  · filter_upwards [eventuallyEq_radial f hc, self_mem_nhdsWithin] with y hfy hy
    rw [comp_apply, hfy, coe_ofComplex_add_mul_I (inv_pos.mpr (mul_pos (sq_pos_of_ne_zero hc) hy)),
      mul_sub, ← mul_assoc, mul_comm u (leadingCoeffAtInfty _), ← Complex.exp_add, ofReal_exp]
    congr 3
    push_cast
    field_simp
    linear_combination (-(v / y) : ℂ) * I_sq
  · filter_upwards [self_mem_nhdsWithin] with y hy
    rw [comp_apply, im_ofComplex_add_mul_I (inv_pos.mpr (mul_pos (sq_pos_of_ne_zero hc) hy))]
    congr 2
    field_simp

/-- **The radial rate at a finite cusp.** If `f ∘ σ` is meromorphic at `i∞` of finite order `v`,
then `f (a / c + i y)` has the exact exponential rate `exp (-2 π v / (c ^ 2 y))` as `y → 0⁺`. In
particular a pole, where `v < 0`, makes `f` grow exponentially in `1 / y`. -/
theorem isTheta_radial (hc : algebraMap R ℝ (σ 1 0) ≠ 0) (hh : 0 < h)
    (hper : Periodic ((fun τ ↦ f (σ • τ)) ∘ ofComplex) h)
    (hf : MeromorphicAt (cuspFunction h fun τ ↦ f (σ • τ)) 0)
    (hne : orderAtInfty (fun τ ↦ f (σ • τ)) ≠ ⊤) :
    (fun y : ℝ ↦ f (ofComplex
        ((algebraMap R ℝ (σ 0 0) / algebraMap R ℝ (σ 1 0) : ℝ) + y * I))) =Θ[𝓝[>] 0]
      fun y ↦ Real.exp (-(2 * π * (orderAtInfty fun τ ↦ f (σ • τ)).toReal /
        (algebraMap R ℝ (σ 1 0) ^ 2 * y))) := by
  refine ((eventuallyEq_radial f hc).symm.trans_isTheta
    ((isTheta_exp_toReal_orderAtInfty hh hper hf hne).comp_tendsto
      (tendsto_ofComplex_neg_div_add_mul_I_atImInfty hc))).trans_eventuallyEq ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [comp_apply, im_ofComplex_add_mul_I (inv_pos.mpr (mul_pos (sq_pos_of_ne_zero hc) hy))]
  congr 2
  field_simp

/-- **Comparison rule at a finite cusp.** If `f ∘ σ` is meromorphic at `i∞`, then
`f (a / c + i y) = O(exp (M / y))` as `y → 0⁺` exactly when `f ∘ σ` has order at least
`-(M c ^ 2 / (2 π))`. So a bound on the radial growth of `f` bounds its pole at the cusp. -/
theorem isBigO_radial_iff_le_orderAtInfty (hc : algebraMap R ℝ (σ 1 0) ≠ 0) (hh : 0 < h)
    (hper : Periodic ((fun τ ↦ f (σ • τ)) ∘ ofComplex) h)
    (hf : MeromorphicAt (cuspFunction h fun τ ↦ f (σ • τ)) 0) (M : ℝ) :
    ((fun y : ℝ ↦ f (ofComplex
        ((algebraMap R ℝ (σ 0 0) / algebraMap R ℝ (σ 1 0) : ℝ) + y * I))) =O[𝓝[>] 0]
      fun y ↦ Real.exp (M / y)) ↔
      ((-(M * algebraMap R ℝ (σ 1 0) ^ 2 / (2 * π)) : ℝ) : EReal) ≤
        orderAtInfty fun τ ↦ f (σ • τ) := by
  refine ⟨fun hO ↦ ?_, fun hs ↦ ?_⟩
  · rw [← isBigO_vertical_iff_le_orderAtInfty hh hper hf
      (-(algebraMap R ℝ (σ 1 1) / algebraMap R ℝ (σ 1 0)))]
    have hlim : Tendsto (fun t : ℝ ↦ (algebraMap R ℝ (σ 1 0) ^ 2 * t)⁻¹) atTop (𝓝[>] 0) :=
      tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_id.const_mul_atTop (sq_pos_of_ne_zero hc))
    refine (((eventuallyEq_radial f hc).trans_isBigO hO).comp_tendsto hlim).congr
      (fun t ↦ ?_) (fun t ↦ ?_)
    · have ht : (algebraMap R ℝ (σ 1 0) ^ 2 * (algebraMap R ℝ (σ 1 0) ^ 2 * t)⁻¹)⁻¹ = t := by
        field_simp
      rw [comp_apply, ht]
    · rw [comp_apply]
      congr 1
      field_simp
  · refine (((isBigO_exp_iff_le_orderAtInfty hh hper hf _).mpr hs).comp_tendsto
      (tendsto_ofComplex_neg_div_add_mul_I_atImInfty hc)).congr' (eventuallyEq_radial f hc) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [comp_apply, im_ofComplex_add_mul_I (inv_pos.mpr (mul_pos (sq_pos_of_ne_zero hc) hy))]
    congr 1
    field_simp

end Radial

end TauCeti.UpperHalfPlane

/-! ### Modular functions -/

namespace TauCeti.IsWeakForm

variable {Γ : Subgroup SL(2, ℤ)} {f : ℍ → ℂ}

/-- **Radial growth bounds the pole of a modular function.** Let `f` be a weakly holomorphic modular
function on a subgroup `Γ` of `SL(2, ℤ)` of positive strict level, for instance of finite index, and
let `σ = [a, b; c, d]` with `c ≠ 0`. Then
`f (a / c + i y) = O(exp (M / y))` as `y → 0⁺` exactly when `f` has order at least
`-(M c ^ 2 / (2 π))` at the cusp `σ ∞`. -/
theorem isBigO_radial_iff_le_orderAtInfty [NeZero Γ.strictLevel] (hf : IsWeakForm Γ 0 f)
    {σ : SL(2, ℤ)} (hc : σ 1 0 ≠ 0) (M : ℝ) :
    ((fun y : ℝ ↦ f (ofComplex ((σ 0 0 / σ 1 0 : ℝ) + y * I))) =O[𝓝[>] 0]
      fun y ↦ Real.exp (M / y)) ↔
      ((-(M * σ 1 0 ^ 2 / (2 * π)) : ℝ) : EReal) ≤ orderAtInfty fun τ ↦ f (σ • τ) := by
  have hper := periodic_slash_comp_ofComplex hf.slash_eq σ
  have hmer := hf.meromorphicAt_cuspFunction_slash σ
  rw [ModularForm.SL_slash_zero] at hper hmer
  simpa using UpperHalfPlane.isBigO_radial_iff_le_orderAtInfty (σ := σ) (by simpa using hc)
    (Nat.cast_pos.2 (NeZero.pos _)) hper hmer M

end TauCeti.IsWeakForm
