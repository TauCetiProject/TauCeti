/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Order.LeadingCoefficient
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.ResToImagAxis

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
* `TauCeti.UpperHalfPlane.smul_ofComplex_neg_div_add_mul_I`: the identity
  `σ (-d / c + i / (c ^ 2 y)) = a / c + i y`.
* `TauCeti.UpperHalfPlane.isBigO_exp_mul_radial_sub`: the radial expansion with its remainder.
* `TauCeti.UpperHalfPlane.isTheta_radial`: the exact radial rate.
* `TauCeti.UpperHalfPlane.isBigO_radial_iff_le_orderAtInfty`: the comparison rule at a finite cusp.
* `TauCeti.IsWeakForm.isBigO_radial_iff_le_orderAtInfty`: the comparison rule for weakly holomorphic
  modular functions on finite-index subgroups of `SL(2, ℤ)`.

## References

* S. Garoufalidis, D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55 (2021),
  proof of Proposition 7.1; arXiv:1812.07690.
* F. Calegari, S. Garoufalidis, D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  conjecture*, Ann. Sci. Éc. Norm. Supér. 56 (2023), proof of Theorem 7.5; arXiv:1712.04887.
-/

public section

open UpperHalfPlane Filter Function Asymptotics Complex Topology OnePoint
open Matrix.SpecialLinearGroup (mapGL)
open scoped Real MatrixGroups ModularForm

namespace TauCeti.UpperHalfPlane

/-! ### Change of representative of a cusp -/

/-- The order at the cusp `σ ∞` does not change when `σ` is multiplied on the right by a power of
`T`. -/
theorem orderAtInfty_comp_smul_mul_T_zpow {E : Type*} [Norm E] (f : ℍ → E) (σ : SL(2, ℤ)) (n : ℤ) :
    orderAtInfty (fun τ ↦ f ((σ * ModularGroup.T ^ n) • τ)) = orderAtInfty fun τ ↦ f (σ • τ) := by
  simpa only [mul_smul, modular_T_zpow_smul] using
    orderAtInfty_vadd (f := fun τ ↦ f (σ • τ)) (n : ℝ)

/-- Multiplying `σ` on the right by `T ^ n` multiplies the leading coefficient of `f ∘ σ` by
`exp (2 π i v n)`, where `v` is the order. -/
theorem leadingCoeffAtInfty_comp_smul_mul_T_zpow (f : ℍ → ℂ) (σ : SL(2, ℤ)) (n : ℤ) :
    leadingCoeffAtInfty (fun τ ↦ f ((σ * ModularGroup.T ^ n) • τ)) =
      cexp (2 * π * I * (orderAtInfty fun τ ↦ f (σ • τ)).toReal * n) *
        leadingCoeffAtInfty fun τ ↦ f (σ • τ) := by
  simpa only [mul_smul, modular_T_zpow_smul, ofReal_intCast] using
    leadingCoeffAtInfty_vadd (fun τ ↦ f (σ • τ)) (n : ℝ)

/-- Two matrices in `SL(2, ℤ)` that send `∞` to the same cusp differ, as maps of the upper
half-plane, by a power of `T` on the right. -/
theorem exists_forall_smul_eq_mul_T_zpow_smul {σ σ' : SL(2, ℤ)}
    (h : mapGL ℝ σ • (∞ : OnePoint ℝ) = mapGL ℝ σ' • ∞) :
    ∃ n : ℤ, ∀ τ : ℍ, σ' • τ = (σ * ModularGroup.T ^ n) • τ := by
  have hfix (g : SL(2, ℤ)) : mapGL ℝ g • (∞ : OnePoint ℝ) = ∞ ↔ g 1 0 = 0 := by
    simp [smul_infty_eq_self_iff]
  have hc : (σ⁻¹ * σ') 1 0 = 0 := by
    rw [← hfix, map_mul, mul_smul, ← h, map_inv, inv_smul_smul]
  obtain hT | hT := ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero hc
  · exact ⟨_, fun τ ↦ by rw [← hT, mul_inv_cancel_left]⟩
  · refine ⟨-(σ⁻¹ * σ') 0 1, fun τ ↦ ?_⟩
    rw [← neg_eq_iff_eq_neg.mpr hT, mul_neg, mul_inv_cancel_left, ModularGroup.SL_neg_smul]

/-- **The order at a cusp does not depend on the matrix.** If `σ` and `σ'` send `∞` to the same
cusp, then `f ∘ σ` and `f ∘ σ'` have the same order at infinity. -/
theorem orderAtInfty_comp_smul_eq_of_smul_infty_eq {E : Type*} [Norm E] (f : ℍ → E)
    {σ σ' : SL(2, ℤ)} (h : mapGL ℝ σ • (∞ : OnePoint ℝ) = mapGL ℝ σ' • ∞) :
    orderAtInfty (fun τ ↦ f (σ • τ)) = orderAtInfty fun τ ↦ f (σ' • τ) := by
  obtain ⟨n, hn⟩ := exists_forall_smul_eq_mul_T_zpow_smul h
  simp only [hn, orderAtInfty_comp_smul_mul_T_zpow]

/-! ### Approach to `i∞` along a vertical line -/

private theorem coe_ofComplex_add_mul_I {x t : ℝ} (ht : 0 < t) :
    (ofComplex (x + t * I) : ℂ) = x + t * I := by
  rw [ofComplex_apply_of_im_pos (by simpa using ht), coe_mk]

private theorem im_ofComplex_add_mul_I {x t : ℝ} (ht : 0 < t) :
    (ofComplex (x + t * I)).im = t := by
  simp [← coe_im, coe_ofComplex_add_mul_I ht]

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

/-! ### Radial approach to a cusp -/

section Radial

variable {R : Type*} [CommRing R] [Algebra R ℝ] {σ : SL(2, R)}

/-- For `σ = [a, b; c, d]` with `c ≠ 0`, the point `a / c + i y` above the cusp `σ ∞` is the image
under `σ` of `-d / c + i / (c ^ 2 y)`. -/
theorem smul_ofComplex_neg_div_add_mul_I (hc : algebraMap R ℝ (σ 1 0) ≠ 0) {y : ℝ} (hy : 0 < y) :
    σ • ofComplex ((-(algebraMap R ℝ (σ 1 1) / algebraMap R ℝ (σ 1 0)) : ℝ) +
        ((algebraMap R ℝ (σ 1 0) ^ 2 * y)⁻¹ : ℝ) * I) =
      ofComplex ((algebraMap R ℝ (σ 0 0) / algebraMap R ℝ (σ 1 0) : ℝ) + y * I) := by
  have hdet : (algebraMap R ℝ (σ 0 0) * algebraMap R ℝ (σ 1 1) -
      algebraMap R ℝ (σ 0 1) * algebraMap R ℝ (σ 1 0) : ℂ) = 1 := by
    have h := congrArg (algebraMap R ℝ) σ.det_coe
    rw [Matrix.det_fin_two, map_sub, map_mul, map_mul, map_one] at h
    exact_mod_cast h
  have hc' : (algebraMap R ℝ (σ 1 0) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  ext1
  rw [coe_specialLinearGroup_apply, coe_ofComplex_add_mul_I (by positivity),
    coe_ofComplex_add_mul_I hy]
  push_cast
  field_simp
  linear_combination (-(algebraMap R ℝ (σ 1 0) * y) : ℂ) * hdet -
    (algebraMap R ℝ (σ 1 0) * y : ℂ) * I_sq

variable {f : ℍ → ℂ} {h : ℝ}

private theorem tendsto_inv_sq_mul_nhdsGT_zero {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun y : ℝ ↦ (c ^ 2 * y)⁻¹) (𝓝[>] 0) atTop := by
  simpa only [mul_inv] using
    tendsto_inv_nhdsGT_zero.const_mul_atTop (inv_pos.mpr (sq_pos_of_ne_zero hc))

private theorem tendsto_inv_sq_mul_atTop {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun t : ℝ ↦ (c ^ 2 * t)⁻¹) atTop (𝓝[>] 0) :=
  tendsto_inv_atTop_nhdsGT_zero.comp
    (tendsto_id.const_mul_atTop (sq_pos_of_ne_zero hc))

/-- As `y → 0⁺`, the values of `f` at `a / c + i y` are those of `f ∘ σ` high up on the vertical
line through `-d / c`. -/
private theorem eventuallyEq_radial (f : ℍ → ℂ) (hc : algebraMap R ℝ (σ 1 0) ≠ 0) :
    (fun y : ℝ ↦ f (σ • ofComplex ((-(algebraMap R ℝ (σ 1 1) / algebraMap R ℝ (σ 1 0)) : ℝ) +
        ((algebraMap R ℝ (σ 1 0) ^ 2 * y)⁻¹ : ℝ) * I))) =ᶠ[𝓝[>] 0]
      fun y ↦ f (ofComplex ((algebraMap R ℝ (σ 0 0) / algebraMap R ℝ (σ 1 0) : ℝ) + y * I)) :=
  eventually_nhdsWithin_of_forall fun _ hy ↦
    congrArg f (smul_ofComplex_neg_div_add_mul_I hc hy)

/-- As `y → 0⁺`, the preimage under `σ` of the point `a / c + i y` tends to `i∞`. -/
theorem tendsto_ofComplex_neg_div_add_mul_I_atImInfty (hc : algebraMap R ℝ (σ 1 0) ≠ 0) :
    Tendsto (fun y : ℝ ↦ ofComplex ((-(algebraMap R ℝ (σ 1 1) / algebraMap R ℝ (σ 1 0)) : ℝ) +
      ((algebraMap R ℝ (σ 1 0) ^ 2 * y)⁻¹ : ℝ) * I)) (𝓝[>] 0) atImInfty :=
  (tendsto_ofComplex_add_mul_I_atTop_atImInfty _).comp (tendsto_inv_sq_mul_nhdsGT_zero hc)

/-- **Radial expansion at a finite cusp.** Let `σ = [a, b; c, d]` with `c ≠ 0`, and suppose that
`f ∘ σ` is `h`-periodic and meromorphic at `i∞`, of order `v` and with leading coefficient `A`. Then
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
  rw [← isBigO_vertical_iff_le_orderAtInfty hh hper hf
    (-(algebraMap R ℝ (σ 1 1) / algebraMap R ℝ (σ 1 0)))]
  refine ⟨fun hO ↦ ?_, fun hO ↦ ?_⟩
  · refine (((eventuallyEq_radial f hc).trans_isBigO hO).comp_tendsto
      (tendsto_inv_sq_mul_atTop hc)).congr (fun t ↦ ?_) (fun t ↦ ?_)
    · have ht : (algebraMap R ℝ (σ 1 0) ^ 2 * (algebraMap R ℝ (σ 1 0) ^ 2 * t)⁻¹)⁻¹ = t := by
        field_simp
      rw [comp_apply, ht]
    · rw [comp_apply]
      congr 1
      field_simp
  · refine (hO.comp_tendsto (tendsto_inv_sq_mul_nhdsGT_zero hc)).congr'
      (eventuallyEq_radial f hc) (.of_forall fun y ↦ ?_)
    rw [comp_apply]
    congr 1
    field_simp

end Radial

end TauCeti.UpperHalfPlane

/-! ### Modular functions -/

namespace TauCeti.IsWeakForm

variable {Γ : Subgroup SL(2, ℤ)} {f : ℍ → ℂ}

/-- **Radial growth bounds the pole of a modular function.** Let `f` be a weakly holomorphic modular
function on a finite-index subgroup `Γ` of `SL(2, ℤ)`, and let `σ = [a, b; c, d]` with `c ≠ 0`. Then
`f (a / c + i y) = O(exp (M / y))` as `y → 0⁺` exactly when `f` has order at least
`-(M c ^ 2 / (2 π))` at the cusp `σ ∞`. -/
theorem isBigO_radial_iff_le_orderAtInfty [Γ.FiniteIndex] (hf : IsWeakForm Γ 0 f) {σ : SL(2, ℤ)}
    (hc : σ 1 0 ≠ 0) (M : ℝ) :
    ((fun y : ℝ ↦ f (ofComplex ((σ 0 0 / σ 1 0 : ℝ) + y * I))) =O[𝓝[>] 0]
      fun y ↦ Real.exp (M / y)) ↔
      ((-(M * σ 1 0 ^ 2 / (2 * π)) : ℝ) : EReal) ≤ orderAtInfty fun τ ↦ f (σ • τ) := by
  have hper := periodic_slash_comp_ofComplex hf.slash_eq σ
  have hmer := hf.meromorphicAt_cuspFunction_slash σ
  rw [ModularForm.SL_slash_zero] at hper hmer
  simpa using UpperHalfPlane.isBigO_radial_iff_le_orderAtInfty (σ := σ) (by simpa using hc)
    (by exact_mod_cast Γ.strictLevel_pos) hper hmer M

end TauCeti.IsWeakForm
