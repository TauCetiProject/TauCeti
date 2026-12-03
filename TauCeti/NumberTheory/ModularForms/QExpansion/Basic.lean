/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.Analysis.Complex.Periodic
import TauCeti.Topology.LimUnder

/-!
# The `q`-expansion as a linear map, and uniqueness of coefficients for raw functions

The `q`-expansion of modular forms for a determinant-one subgroup of `GL(2, ℝ)`, bundled as
a `ℂ`-linear map into power series, refining Mathlib's additive `ModularForm.qExpansionAddHom`.

Alongside it, the raw-function form of Mathlib's coefficient-uniqueness statement. Mathlib's
`UpperHalfPlane.qExpansion_coeff_unique` is stated for a bundled `f : F` with
`[FunLike F ℍ ℂ]`, and `ℍ → ℂ` carries no such instance, so an operator built as a plain
function on `ℍ` — every Hecke-style slash sum before it is packaged as a `ModularForm` — cannot
invoke it. The proof is Mathlib's, run through `UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction`,
which *is* stated for `{f : ℍ → ℂ}`, and through
`TauCeti.UpperHalfPlane.hasFPowerSeriesAt_cuspFunction`, the raw-function statement that the
`q`-expansion is the power series of an analytic cusp function at `0`, with
`qExpansionFormalMultilinearSeries` spelled out as `FormalMultilinearSeries.ofScalars` for the
same reason.

Alongside them, the `n`-th coefficient bundled as a `ℂ`-linear functional on *cusp* forms,
`CuspForm.qExpansionCoeffₗ` — the linear map above, composed with the inclusion of cusp forms
and with `PowerSeries.coeff n`. It is what a coefficient computation on a linear combination of
cusp forms is run through, and `CuspForm.qExpansion_injective` turns the resulting coefficient
identity back into an identity of cusp forms.

Alongside those, the effect of a `1 / d` translation on the `q`-powers a support condition
leaves alive: shifting the argument by `1 / d` scales the `n`-th `q`-power by a `d`-th root of
unity raised to `n`, so a coefficient function supported on the multiples of `d` does not see the
shift. That is what a `q`-support hypothesis is spent on when descending along `V_d`, and it is
stated here rather than at the descent because it mentions only coefficients, divisibility and
`Function.Periodic.qParam`.

Cusp functions of raw functions on `ℍ` are then compared off `q = 0`, where the cusp function is
just the function evaluated at the logarithm of `q`. There they commute with pointwise
operations, so meromorphy at `q = 0` is preserved by the field operations, twisting by `𝕢 ^ k`
multiplies the cusp function by `q ^ k`, and the `q`-expansion only depends on the cusp function
on a punctured neighbourhood of `0`. Constant functions have constant cusp functions, and for an
analytic cusp function the cusp function and the `q`-expansion of a power are the powers.

Finally, the `q`-parameter as a function on `ℍ`: it is periodic, its own `q`-expansion is `X`
(and that of its `m`-th power is `X ^ m`),
and a periodic function whose `q`-expansion has no constant term is asymptotic at `i∞` to its
`q`-coefficient times `q`.  These are what a function with a pole at the cusp, such as `j`, is
expanded through: one multiplies by `q` and divides the expansion of the product by `q`.

## Main declarations

* `TauCeti.ModularForm.qExpansionLinearMap`.
* `ModularForm.qExpansion_zsmul` (at root, so dot notation on `ModularForm` elaborates): the
  `q`-expansion commutes with integer multiples.
* `TauCeti.UpperHalfPlane.hasFPowerSeriesAt_cuspFunction`: the `q`-expansion of a raw function
  is the power series of its cusp function at `0`.
* `TauCeti.UpperHalfPlane.qExpansion_coeff_unique`.
* `CuspForm.qExpansionCoeffₗ` (at root, so dot notation on `CuspForm` elaborates): the `n`-th
  coefficient as a `ℂ`-linear functional on cusp forms.
* `CuspForm.qExpansion_injective`: a cusp form is determined by its `q`-expansion.
* `ModularFormClass.coe_eq_of_qExpansion_eq`: modular forms for possibly different groups with the
  same `q`-expansion are the same function.
* `TauCeti.smul_qParam_pow_shift_eq`: a shift by `1 / d` fixes every `q`-power that a
  `d`-supported coefficient function leaves alive.
* `TauCeti.UpperHalfPlane.cuspFunction_map₂_eventuallyEq`,
  `TauCeti.UpperHalfPlane.cuspFunction_prod_eventuallyEq`,
  `TauCeti.UpperHalfPlane.cuspFunction_qParam_pow_mul_eventuallyEq` and
  `TauCeti.UpperHalfPlane.qExpansion_congr`: cusp functions off `q = 0`.
* `TauCeti.UpperHalfPlane.analyticAt_cuspFunction_mul`,
  `TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul`,
  `TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_prod`,
  `TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_of_qParam_pow_mul`,
  `TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_of_qParam_pow_mul_isBigO`, and their
  companions: analyticity and meromorphy at `0` of cusp functions under algebraic operations and
  untwisting by `𝕢 ^ k`.
* `TauCeti.UpperHalfPlane.analyticAtCuspSubring`,
  `TauCeti.UpperHalfPlane.mem_analyticAtCuspSubring`,
  `TauCeti.UpperHalfPlane.qExpansionRingHom`,
  `TauCeti.UpperHalfPlane.meromorphicAtCuspSubring`,
  `TauCeti.UpperHalfPlane.mem_meromorphicAtCuspSubring`, and
  `TauCeti.UpperHalfPlane.analyticAtCuspSubring_le_meromorphicAtCuspSubring`: the subrings of
  functions `f : ℍ → ℂ` whose cusp function is analytic or meromorphic at `0`, their inclusion,
  and the `q`-expansion ring homomorphism.
* `TauCeti.UpperHalfPlane.cuspFunction_pow` and `TauCeti.UpperHalfPlane.qExpansion_pow`: powers of
  functions with analytic cusp functions.
* `TauCeti.UpperHalfPlane.periodic_qParam_comp_ofComplex`,
  `TauCeti.UpperHalfPlane.periodic_qParam_pow_mul_comp_ofComplex`,
  `TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_qParam_zpow`,
  `TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_qParam_zpow_mul`,
  `TauCeti.UpperHalfPlane.qExpansion_qParam`,
  `TauCeti.UpperHalfPlane.qExpansion_qParam_pow`,
  `TauCeti.UpperHalfPlane.analyticAt_cuspFunction_one_sub_mul_qParam_pow`, and
  `TauCeti.UpperHalfPlane.qExpansion_one_sub_mul_qParam_pow`:
  periodicity, cusp meromorphy of integer powers, and `q`-expansions of `q`, its powers, and
  single `q`-Pochhammer factors.
* `TauCeti.UpperHalfPlane.tendsto_div_qParam_atImInfty`: `f / q` tends to the `q`-coefficient of
  `f` when the constant coefficient vanishes.

## References

* [Mathlib PR #39000](https://github.com/leanprover-community/mathlib4/pull/39000)
  (Chris Birkbeck) — the upstream draft this file ports onto the current Mathlib pin.
-/

public noncomputable section

open UpperHalfPlane
open scoped Manifold

namespace TauCeti

variable {h : ℝ}

/-- The `q`-expansion map as a `ℂ`-linear map to power series over `ℂ`, refining the additive
`ModularForm.qExpansionAddHom`. -/
def ModularForm.qExpansionLinearMap {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) (k : ℤ) :
    ModularForm Γ k →ₗ[ℂ] PowerSeries ℂ where
  toAddHom := (_root_.ModularForm.qExpansionAddHom hh hΓ k).toAddHom
  map_smul' a f := _root_.ModularForm.qExpansion_smul hh hΓ a f

@[simp]
lemma ModularForm.qExpansionLinearMap_apply {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) {k : ℤ} (f : ModularForm Γ k) :
    ModularForm.qExpansionLinearMap hh hΓ k f = qExpansion h f := by
  unfold ModularForm.qExpansionLinearMap
  rfl

/-- The `q`-expansion commutes with integer multiples of a modular form: it is additive, by
`ModularForm.qExpansionAddHom`. -/
lemma _root_.ModularForm.qExpansion_zsmul {Γ : Subgroup (GL (Fin 2) ℝ)} (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) {k : ℤ} (n : ℤ) (f : ModularForm Γ k) :
    qExpansion h ⇑(n • f) = n • qExpansion h f :=
  map_zsmul (_root_.ModularForm.qExpansionAddHom hh hΓ k) n f

/-- If the cusp function of a raw function `f` on `ℍ` is analytic at `0`, then the
`q`-expansion of `f` is its power series at `0`.

This is the raw-function form of the step Mathlib's `UpperHalfPlane.hasFPowerSeries_cuspFunction`
proves inline: `qExpansionFormalMultilinearSeries` needs `[FunLike F ℍ ℂ]`, so the series is
written as `FormalMultilinearSeries.ofScalars` of the coefficients. -/
lemma UpperHalfPlane.hasFPowerSeriesAt_cuspFunction {f : ℍ → ℂ}
    (hfanalytic : AnalyticAt ℂ (cuspFunction h f) 0) :
    HasFPowerSeriesAt (cuspFunction h f) (.ofScalars ℂ fun m ↦ (qExpansion h f).coeff m) 0 := by
  simpa [_root_.UpperHalfPlane.qExpansion_coeff, div_eq_mul_inv, mul_comm]
    using hfanalytic.hasFPowerSeriesAt

/-- When a cusp function is analytic at zero, its Taylor series is the `q`-expansion. -/
theorem UpperHalfPlane.qExpansion_eq_taylorSeries {f : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction h f) 0) :
    qExpansion h f = taylorSeries (cuspFunction h f) 0 := by
  ext n
  rw [(hasFPowerSeriesAt_cuspFunction hf).coeff_taylorSeries]
  simp

/-- **Uniqueness of `q`-expansion coefficients, for a raw function on `ℍ`.** If `f` is given by
a convergent expansion `f τ = ∑' m, c m * 𝕢 h τ ^ m` and its cusp function is analytic at `0`,
then the `c m` are the coefficients of `qExpansion h f`.

This is Mathlib's `UpperHalfPlane.qExpansion_coeff_unique` with the `[FunLike F ℍ ℂ]` bundling
removed: `ℍ → ℂ` has no `FunLike` instance, so the bundled statement does not apply to an
operator that is still a plain function. -/
lemma UpperHalfPlane.qExpansion_coeff_unique {f : ℍ → ℂ} {c : ℕ → ℂ} (hh : 0 < h)
    (hfanalytic : AnalyticAt ℂ (cuspFunction h f) 0)
    (hf : ∀ τ : ℍ, HasSum (fun m ↦ c m • Function.Periodic.qParam h τ ^ m) (f τ)) (m : ℕ) :
    c m = (qExpansion h f).coeff m := by
  have h1 := (_root_.UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction hh hfanalytic
    hf).hasFPowerSeriesAt
  simpa using congr_arg (FormalMultilinearSeries.coeff · m)
    (h1.eq_formalMultilinearSeries (hasFPowerSeriesAt_cuspFunction hfanalytic))

/-- The `q`-parameter of width `h` is `h`-periodic, read on `ℂ` through `ofComplex`. -/
theorem UpperHalfPlane.periodic_qParam_comp_ofComplex :
    Function.Periodic ((fun τ : ℍ ↦ Function.Periodic.qParam h τ) ∘ ofComplex) h :=
  _root_.UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
    rw [coe_vadd, add_comm]
    exact TauCeti.Periodic.periodic_qParam h τ

/-- Twisting an `h`-periodic function by a power of the `q`-parameter of width `h` keeps it
`h`-periodic, read on `ℂ` through `ofComplex`. -/
theorem UpperHalfPlane.periodic_qParam_pow_mul_comp_ofComplex {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) h) (k : ℕ) :
    Function.Periodic
      ((fun τ : ℍ ↦ Function.Periodic.qParam h τ ^ k * f τ) ∘ ofComplex) h := fun z ↦ by
  simpa using congrArg₂ (fun a b ↦ a ^ k * b) (periodic_qParam_comp_ofComplex z) (hfper z)

section CuspFunction

open Filter Topology

variable {f g : ℍ → ℂ}

/-- Off `q = 0`, the cusp function is evaluated at the logarithm of `q`. -/
theorem UpperHalfPlane.cuspFunction_of_ne_zero {q : ℂ} (hq : q ≠ 0) (f : ℍ → ℂ) :
    cuspFunction h f q = f (ofComplex (Function.Periodic.invQParam h q)) := by
  simp [cuspFunction, Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq]

/-- Off `q = 0`, cusp functions commute with pointwise binary operations. -/
theorem UpperHalfPlane.cuspFunction_map₂_eventuallyEq (op : ℂ → ℂ → ℂ) (f g : ℍ → ℂ) :
    cuspFunction h (fun τ ↦ op (f τ) (g τ)) =ᶠ[𝓝[≠] 0]
      fun q ↦ op (cuspFunction h f q) (cuspFunction h g q) :=
  eventually_nhdsWithin_of_forall fun q hq ↦ by
    simp only [cuspFunction_of_ne_zero (Set.mem_compl_singleton_iff.mp hq)]

/-- Off `q = 0`, cusp functions commute with pointwise operations. -/
theorem UpperHalfPlane.cuspFunction_map_eventuallyEq (op : ℂ → ℂ) (f : ℍ → ℂ) :
    cuspFunction h (fun τ ↦ op (f τ)) =ᶠ[𝓝[≠] 0] fun q ↦ op (cuspFunction h f q) :=
  eventually_nhdsWithin_of_forall fun q hq ↦ by
    simp only [cuspFunction_of_ne_zero (Set.mem_compl_singleton_iff.mp hq)]

/-- Off `q = 0`, the cusp function of a finite product is the product of the cusp functions. -/
theorem UpperHalfPlane.cuspFunction_prod_eventuallyEq {ι : Type*} (s : Finset ι)
    (f : ι → ℍ → ℂ) :
    cuspFunction h (∏ i ∈ s, f i) =ᶠ[𝓝[≠] 0] fun q ↦ ∏ i ∈ s, cuspFunction h (f i) q :=
  eventually_nhdsWithin_of_forall fun q hq ↦ by
    simp [cuspFunction_of_ne_zero (Set.mem_compl_singleton_iff.mp hq)]

/-- The cusp function of a pullback along the local parameter agrees with the original
function on a punctured neighbourhood of zero. -/
theorem UpperHalfPlane.cuspFunction_comp_qParam_eventuallyEq_nhdsNE (hh : 0 < h)
    {ψ : ℂ → ℂ} :
    cuspFunction h (fun τ : ℍ ↦ ψ (Function.Periodic.qParam h τ)) =ᶠ[𝓝[≠] 0] ψ := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hq hqn
  have hq0 : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq
  rw [cuspFunction_of_ne_zero hq0,
    ofComplex_apply_of_im_pos (Function.Periodic.im_invQParam_pos_of_norm_lt_one hh
      (mem_ball_zero_iff.mp hqn) hq0),
    Function.Periodic.qParam_right_inv hh.ne' hq0]

/-- Off `q = 0` and inside the unit disc, the cusp function of `𝕢 ^ k * f` is `q ^ k` times the
cusp function of `f`. -/
theorem UpperHalfPlane.cuspFunction_qParam_pow_mul_eventuallyEq (hh : 0 < h) (k : ℕ)
    (f : ℍ → ℂ) :
    cuspFunction h (fun τ ↦ Function.Periodic.qParam h τ ^ k * f τ) =ᶠ[𝓝[≠] 0]
      fun q ↦ q ^ k * cuspFunction h f q :=
  (cuspFunction_map₂_eventuallyEq (· * ·) _ _).trans
    ((cuspFunction_comp_qParam_eventuallyEq_nhdsNE hh (ψ := fun q ↦ q ^ k)).mul
      EventuallyEq.rfl)

/-- Cusp functions which agree off `q = 0` agree near `q = 0`: the value at `0` is the limit
along the punctured neighbourhoods. -/
theorem UpperHalfPlane.cuspFunction_eventuallyEq_nhds
    (hfg : cuspFunction h f =ᶠ[𝓝[≠] 0] cuspFunction h g) :
    cuspFunction h f =ᶠ[𝓝 0] cuspFunction h g := by
  refine eventuallyEq_nhds_of_eventuallyEq_nhdsNE hfg ?_
  simp only [cuspFunction]
  rw [Function.Periodic.cuspFunction_zero_eq_limUnder_nhds_ne,
    Function.Periodic.cuspFunction_zero_eq_limUnder_nhds_ne]
  exact Filter.limUnder_congr hfg

/-- A cusp function which agrees off `q = 0` with a function continuous at `0` agrees with it
near `0`. -/
theorem UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt {ψ : ℂ → ℂ}
    (hf : cuspFunction h f =ᶠ[𝓝[≠] 0] ψ) (hψ : ContinuousAt ψ 0) :
    cuspFunction h f =ᶠ[𝓝 0] ψ := by
  refine eventuallyEq_nhds_of_eventuallyEq_nhdsNE hf ?_
  simp only [cuspFunction]
  rw [Function.Periodic.cuspFunction_zero_eq_limUnder_nhds_ne]
  exact ((hψ.tendsto.mono_left nhdsWithin_le_nhds).congr' hf.symm).limUnder_eq

/-- Pulling a function continuous at zero back along the local parameter recovers its germ
as the cusp function. -/
theorem UpperHalfPlane.cuspFunction_comp_qParam_eventuallyEq (hh : 0 < h) {ψ : ℂ → ℂ}
    (hψ : ContinuousAt ψ 0) :
    cuspFunction h (fun τ : ℍ ↦ ψ (Function.Periodic.qParam h τ)) =ᶠ[𝓝 0] ψ :=
  cuspFunction_eventuallyEq_nhds_of_continuousAt
    (cuspFunction_comp_qParam_eventuallyEq_nhdsNE hh) hψ

/-- The `q`-expansion only depends on the cusp function off `q = 0`. -/
theorem UpperHalfPlane.qExpansion_congr (hfg : cuspFunction h f =ᶠ[𝓝[≠] 0] cuspFunction h g) :
    qExpansion h f = qExpansion h g := by
  ext n
  rw [_root_.UpperHalfPlane.qExpansion_coeff, _root_.UpperHalfPlane.qExpansion_coeff,
    (cuspFunction_eventuallyEq_nhds hfg).iteratedDeriv_eq]

/-- The cusp function of a constant function is constant. -/
@[simp]
theorem UpperHalfPlane.cuspFunction_const (h : ℝ) (c : ℂ) :
    cuspFunction h (fun _ : ℍ ↦ c) = fun _ ↦ c := by
  have h_lim : limUnder (𝓝[≠] (0 : ℂ))
      (((fun _ ↦ c : ℍ → ℂ) ∘ ofComplex) ∘ Function.Periodic.invQParam h) = c :=
    Filter.Tendsto.limUnder_eq tendsto_const_nhds
  rw [cuspFunction, Function.Periodic.cuspFunction, h_lim]
  exact Function.update_eq_self 0 (fun _ ↦ c)

/-- For `h ≤ 0`, the cusp function of `f` is constant near `0`, taking the value of `f` at the junk
value `Classical.choice inferInstance` of `UpperHalfPlane.ofComplex` outside `ℍ`. -/
theorem UpperHalfPlane.cuspFunction_eventuallyEq_const_of_nonpos (hh : h ≤ 0) (f : ℍ → ℂ) :
    cuspFunction h f =ᶠ[𝓝 0] fun _ ↦ f (Classical.choice inferInstance) := by
  refine cuspFunction_eventuallyEq_nhds_of_continuousAt ?_ continuousAt_const
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hq hqn
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hq
  have hlog : Real.log ‖q‖ ≤ 0 :=
    Real.log_nonpos (norm_nonneg _) (mem_ball_zero_iff.mp hqn).le
  have him : (Function.Periodic.invQParam h q).im ≤ 0 := by
    rw [Function.Periodic.im_invQParam]
    exact mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (neg_nonneg.2 hh) (by positivity)) hlog
  rw [cuspFunction_of_ne_zero hq, ofComplex_apply_of_im_nonpos him]

/-- The cusp function of `1` is `1`. -/
@[simp]
theorem UpperHalfPlane.cuspFunction_one (h : ℝ) : cuspFunction h (1 : ℍ → ℂ) = 1 :=
  cuspFunction_const h 1

/-- The cusp function of a power is the power of the cusp function, when the cusp function is
continuous at `0`. -/
theorem UpperHalfPlane.cuspFunction_pow (hf : ContinuousAt (cuspFunction h f) 0) :
    ∀ n : ℕ, cuspFunction h (f ^ n) = cuspFunction h f ^ n
  | 0 => by rw [pow_zero, pow_zero]; exact cuspFunction_one h
  | n + 1 => by
    rw [pow_succ, pow_succ, ← cuspFunction_pow hf n,
      _root_.UpperHalfPlane.cuspFunction_mul
        (by rw [cuspFunction_pow hf n]; exact hf.pow n) hf]

/-- The cusp function of a constant function is analytic at `0`. -/
theorem UpperHalfPlane.analyticAt_cuspFunction_const (h : ℝ) (c : ℂ) :
    AnalyticAt ℂ (cuspFunction h fun _ : ℍ ↦ c) 0 :=
  cuspFunction_const h c ▸ analyticAt_const

/-- The `q`-expansion of a constant function is the constant power series. -/
@[simp]
theorem UpperHalfPlane.qExpansion_const (h : ℝ) (c : ℂ) :
    qExpansion h (fun _ : ℍ ↦ c) = PowerSeries.C c := by
  have hc : (fun _ : ℍ ↦ c) = c • (1 : ℍ → ℂ) := funext fun _ ↦ by simp
  rw [hc, _root_.UpperHalfPlane.qExpansion_smul (cuspFunction_one h ▸ analyticAt_const),
    _root_.UpperHalfPlane.qExpansion_one]
  simp [Algebra.smul_def]

/-- The cusp function of a product is analytic at `0` when both cusp functions are. -/
theorem UpperHalfPlane.analyticAt_cuspFunction_mul (hf : AnalyticAt ℂ (cuspFunction h f) 0)
    (hg : AnalyticAt ℂ (cuspFunction h g) 0) : AnalyticAt ℂ (cuspFunction h (f * g)) 0 :=
  _root_.UpperHalfPlane.cuspFunction_mul hf.continuousAt hg.continuousAt ▸ hf.mul hg

/-- The cusp function of a sum is analytic at `0` when both cusp functions are. -/
theorem UpperHalfPlane.analyticAt_cuspFunction_add (hf : AnalyticAt ℂ (cuspFunction h f) 0)
    (hg : AnalyticAt ℂ (cuspFunction h g) 0) : AnalyticAt ℂ (cuspFunction h (f + g)) 0 :=
  _root_.UpperHalfPlane.cuspFunction_add hf.continuousAt hg.continuousAt ▸ hf.add hg

/-- The cusp function of a difference is analytic at `0` when both cusp functions are. -/
theorem UpperHalfPlane.analyticAt_cuspFunction_sub (hf : AnalyticAt ℂ (cuspFunction h f) 0)
    (hg : AnalyticAt ℂ (cuspFunction h g) 0) : AnalyticAt ℂ (cuspFunction h (f - g)) 0 :=
  _root_.UpperHalfPlane.cuspFunction_sub hf.continuousAt hg.continuousAt ▸ hf.sub hg

/-- The cusp function of a scalar multiple is analytic at `0` when the cusp function is. -/
theorem UpperHalfPlane.analyticAt_cuspFunction_smul (hf : AnalyticAt ℂ (cuspFunction h f) 0)
    (c : ℂ) : AnalyticAt ℂ (cuspFunction h (c • f)) 0 :=
  _root_.UpperHalfPlane.cuspFunction_smul hf.continuousAt c ▸ hf.const_smul

/-- The cusp function of a power is analytic at `0` when the cusp function is. -/
theorem UpperHalfPlane.analyticAt_cuspFunction_pow (hf : AnalyticAt ℂ (cuspFunction h f) 0)
    (n : ℕ) : AnalyticAt ℂ (cuspFunction h (f ^ n)) 0 :=
  cuspFunction_pow hf.continuousAt n ▸ hf.pow n

/-- The `q`-expansion of a power is the power of the `q`-expansion, when the cusp function is
analytic at `0`. -/
theorem UpperHalfPlane.qExpansion_pow (hf : AnalyticAt ℂ (cuspFunction h f) 0) :
    ∀ n : ℕ, qExpansion h (f ^ n) = qExpansion h f ^ n
  | 0 => by rw [pow_zero, pow_zero, _root_.UpperHalfPlane.qExpansion_one]
  | n + 1 => by
    rw [pow_succ, pow_succ, _root_.UpperHalfPlane.qExpansion_mul (analyticAt_cuspFunction_pow hf n)
      hf, qExpansion_pow hf n]

/-- The cusp function of a product is meromorphic at `0` when both cusp functions are. -/
theorem UpperHalfPlane.meromorphicAt_cuspFunction_mul (hf : MeromorphicAt (cuspFunction h f) 0)
    (hg : MeromorphicAt (cuspFunction h g) 0) : MeromorphicAt (cuspFunction h (f * g)) 0 :=
  (hf.mul hg).congr (cuspFunction_map₂_eventuallyEq (· * ·) f g).symm

/-- The cusp function of a sum is meromorphic at `0` when both cusp functions are. -/
theorem UpperHalfPlane.meromorphicAt_cuspFunction_add (hf : MeromorphicAt (cuspFunction h f) 0)
    (hg : MeromorphicAt (cuspFunction h g) 0) : MeromorphicAt (cuspFunction h (f + g)) 0 :=
  (hf.add hg).congr (cuspFunction_map₂_eventuallyEq (· + ·) f g).symm

/-- The cusp function of a difference is meromorphic at `0` when both cusp functions are. -/
theorem UpperHalfPlane.meromorphicAt_cuspFunction_sub (hf : MeromorphicAt (cuspFunction h f) 0)
    (hg : MeromorphicAt (cuspFunction h g) 0) : MeromorphicAt (cuspFunction h (f - g)) 0 :=
  (hf.sub hg).congr (cuspFunction_map₂_eventuallyEq (· - ·) f g).symm

/-- The cusp function of a quotient is meromorphic at `0` when both cusp functions are. -/
theorem UpperHalfPlane.meromorphicAt_cuspFunction_div (hf : MeromorphicAt (cuspFunction h f) 0)
    (hg : MeromorphicAt (cuspFunction h g) 0) : MeromorphicAt (cuspFunction h (f / g)) 0 :=
  (hf.div hg).congr (cuspFunction_map₂_eventuallyEq (· / ·) f g).symm

/-- The cusp function of a negation is meromorphic at `0` when the cusp function is. -/
theorem UpperHalfPlane.meromorphicAt_cuspFunction_neg (hf : MeromorphicAt (cuspFunction h f) 0) :
    MeromorphicAt (cuspFunction h (-f)) 0 :=
  hf.neg.congr (cuspFunction_map_eventuallyEq (- ·) f).symm

/-- The cusp function of an inverse is meromorphic at `0` when the cusp function is. -/
theorem UpperHalfPlane.meromorphicAt_cuspFunction_inv (hf : MeromorphicAt (cuspFunction h f) 0) :
    MeromorphicAt (cuspFunction h f⁻¹) 0 :=
  hf.inv.congr (cuspFunction_map_eventuallyEq (·⁻¹) f).symm

/-- The cusp function of a power is meromorphic at `0` when the cusp function is. -/
theorem UpperHalfPlane.meromorphicAt_cuspFunction_pow (hf : MeromorphicAt (cuspFunction h f) 0)
    (n : ℕ) : MeromorphicAt (cuspFunction h (f ^ n)) 0 :=
  (hf.pow n).congr (cuspFunction_map_eventuallyEq (· ^ n) f).symm

/-- The cusp function of an integer power is meromorphic at `0` when the cusp function is. -/
theorem UpperHalfPlane.meromorphicAt_cuspFunction_zpow (hf : MeromorphicAt (cuspFunction h f) 0)
    (n : ℤ) : MeromorphicAt (cuspFunction h (f ^ n)) 0 :=
  (hf.zpow n).congr (cuspFunction_map_eventuallyEq (· ^ n) f).symm

/-- The cusp function of a constant function is meromorphic at `0`. -/
theorem UpperHalfPlane.meromorphicAt_cuspFunction_const (c : ℂ) :
    MeromorphicAt (cuspFunction h fun _ : ℍ ↦ c) 0 :=
  cuspFunction_const h c ▸ analyticAt_const.meromorphicAt

/-- The cusp function of a finite product is meromorphic at `0` when all the cusp functions of
the factors are. -/
theorem UpperHalfPlane.meromorphicAt_cuspFunction_prod {ι : Type*} {s : Finset ι}
    {F : ι → ℍ → ℂ} (hF : ∀ i ∈ s, MeromorphicAt (cuspFunction h (F i)) 0) :
    MeromorphicAt (cuspFunction h (∏ i ∈ s, F i)) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Pi.one_def]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact meromorphicAt_cuspFunction_mul (hF i (Finset.mem_insert_self i s))
      (ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk))

/-- If `𝕢 h ^ k * f` (`h > 0`) has a meromorphic cusp function at `0`, then so does `f`. -/
theorem UpperHalfPlane.meromorphicAt_cuspFunction_of_qParam_pow_mul (hh : 0 < h) {k : ℕ}
    (hk : MeromorphicAt (cuspFunction h fun τ : ℍ ↦ Function.Periodic.qParam h τ ^ k * f τ) 0) :
    MeromorphicAt (cuspFunction h f) 0 := by
  refine ((analyticAt_id.pow k).meromorphicAt.inv.mul hk).congr ?_
  filter_upwards [cuspFunction_qParam_pow_mul_eventuallyEq hh k f, self_mem_nhdsWithin] with
    q h₁ hq
  simp [h₁, inv_mul_cancel_left₀ (pow_ne_zero k (Set.mem_compl_singleton_iff.mp hq))]

/-- If `f` is holomorphic and `h`-periodic on `ℍ` (`h > 0`) and `𝕢 h ^ k * f` is bounded at `i∞`,
then the cusp function of `f` is meromorphic at `0`. -/
theorem UpperHalfPlane.meromorphicAt_cuspFunction_of_qParam_pow_mul_isBigO (hh : 0 < h)
    (hf : MDiff f) (hper : Function.Periodic (f ∘ ofComplex) h) {k : ℕ}
    (hbdd : (fun τ : ℍ ↦ Function.Periodic.qParam h τ ^ k * f τ) =O[atImInfty] (1 : ℍ → ℝ)) :
    MeromorphicAt (cuspFunction h f) 0 :=
  meromorphicAt_cuspFunction_of_qParam_pow_mul hh
    (_root_.UpperHalfPlane.analyticAt_cuspFunction_zero hh
      (periodic_qParam_pow_mul_comp_ofComplex hper k)
      (((Function.Periodic.differentiable_qParam.mdifferentiable.comp
        mdifferentiable_coe).pow k).mul hf)
      hbdd).meromorphicAt

/-- The order at `0` of `q ^ k` times the cusp function of `f`. -/
theorem UpperHalfPlane.meromorphicOrderAt_pow_mul_cuspFunction {k : ℕ}
    (hf : MeromorphicAt (cuspFunction h f) 0) :
    meromorphicOrderAt (fun q ↦ q ^ k * cuspFunction h f q) 0 =
      k + meromorphicOrderAt (cuspFunction h f) 0 := by
  have hq : MeromorphicAt (fun q : ℂ ↦ q ^ k) 0 := (analyticAt_id.pow k).meromorphicAt
  rw [fun_meromorphicOrderAt_mul hq hf]
  congr 1
  simpa using fun_meromorphicOrderAt_pow_id_sub_const (x := (0 : ℂ)) (n := k)

/-- The subring of functions `f : ℍ → ℂ` whose period-`h` cusp function is meromorphic at `0`. -/
def UpperHalfPlane.meromorphicAtCuspSubring (h : ℝ) : Subring (ℍ → ℂ) where
  carrier := {f | MeromorphicAt (cuspFunction h f) 0}
  mul_mem' hf hg := UpperHalfPlane.meromorphicAt_cuspFunction_mul hf hg
  one_mem' := by rw [Pi.one_def]; exact UpperHalfPlane.meromorphicAt_cuspFunction_const 1
  add_mem' hf hg := UpperHalfPlane.meromorphicAt_cuspFunction_add hf hg
  zero_mem' := by rw [Pi.zero_def]; exact UpperHalfPlane.meromorphicAt_cuspFunction_const 0
  neg_mem' hf := UpperHalfPlane.meromorphicAt_cuspFunction_neg hf

/-- Membership in `UpperHalfPlane.meromorphicAtCuspSubring h` is cusp meromorphy at `0`. -/
@[simp]
theorem UpperHalfPlane.mem_meromorphicAtCuspSubring {h : ℝ} {f : ℍ → ℂ} :
    f ∈ UpperHalfPlane.meromorphicAtCuspSubring h ↔ MeromorphicAt (cuspFunction h f) 0 := (Iff.rfl)

/-- The subring of functions `f : ℍ → ℂ` whose period-`h` cusp function is analytic at `0`. -/
def UpperHalfPlane.analyticAtCuspSubring (h : ℝ) : Subring (ℍ → ℂ) where
  carrier := {f | AnalyticAt ℂ (cuspFunction h f) 0}
  mul_mem' hf hg := UpperHalfPlane.analyticAt_cuspFunction_mul hf hg
  one_mem' := by rw [Pi.one_def]; exact UpperHalfPlane.analyticAt_cuspFunction_const h 1
  add_mem' hf hg := UpperHalfPlane.analyticAt_cuspFunction_add hf hg
  zero_mem' := by rw [Pi.zero_def]; exact UpperHalfPlane.analyticAt_cuspFunction_const h 0
  neg_mem' hf := by
    simpa using UpperHalfPlane.analyticAt_cuspFunction_smul hf (-1)

/-- Membership in `UpperHalfPlane.analyticAtCuspSubring h` is cusp analyticity at `0`. -/
@[simp]
theorem UpperHalfPlane.mem_analyticAtCuspSubring {h : ℝ} {f : ℍ → ℂ} :
    f ∈ UpperHalfPlane.analyticAtCuspSubring h ↔ AnalyticAt ℂ (cuspFunction h f) 0 := (Iff.rfl)

/-- The period-`h` `q`-expansion bundled as a ring homomorphism on `analyticAtCuspSubring h`. -/
def UpperHalfPlane.qExpansionRingHom (h : ℝ) :
    UpperHalfPlane.analyticAtCuspSubring h →+* PowerSeries ℂ where
  toFun f := qExpansion h f.val
  map_one' := _root_.UpperHalfPlane.qExpansion_one h
  map_mul' f g := _root_.UpperHalfPlane.qExpansion_mul
    (mem_analyticAtCuspSubring.mp f.property) (mem_analyticAtCuspSubring.mp g.property)
  map_zero' := _root_.UpperHalfPlane.qExpansion_zero h
  map_add' f g := _root_.UpperHalfPlane.qExpansion_add
    (mem_analyticAtCuspSubring.mp f.property) (mem_analyticAtCuspSubring.mp g.property)

/-- Evaluation of `UpperHalfPlane.qExpansionRingHom h` on an element of
`UpperHalfPlane.analyticAtCuspSubring h`. -/
@[simp]
theorem UpperHalfPlane.qExpansionRingHom_apply (h : ℝ)
    (f : UpperHalfPlane.analyticAtCuspSubring h) :
    UpperHalfPlane.qExpansionRingHom h f = qExpansion h f.val := (rfl)

/-- Every function whose cusp function is analytic at `0` has a cusp function meromorphic at `0`. -/
theorem UpperHalfPlane.analyticAtCuspSubring_le_meromorphicAtCuspSubring (h : ℝ) :
    UpperHalfPlane.analyticAtCuspSubring h ≤ UpperHalfPlane.meromorphicAtCuspSubring h :=
  fun _ hf ↦ hf.meromorphicAt

end CuspFunction

/-- The cusp function of the `q`-parameter is analytic at `0`. -/
theorem UpperHalfPlane.analyticAt_cuspFunction_qParam (h : ℝ) :
    AnalyticAt ℂ (cuspFunction h fun τ : ℍ ↦ Function.Periodic.qParam h τ) 0 := by
  rcases le_or_gt h 0 with hh | hh
  · exact analyticAt_const.congr (cuspFunction_eventuallyEq_const_of_nonpos hh _).symm
  exact _root_.UpperHalfPlane.analyticAt_cuspFunction_zero hh periodic_qParam_comp_ofComplex
    (Function.Periodic.differentiable_qParam.mdifferentiable.comp mdifferentiable_coe)
    ((_root_.UpperHalfPlane.qParam_tendsto_atImInfty hh).isBigO_one ℝ)

/-- The `q`-expansion of the `q`-parameter itself is the variable `X`. -/
@[simp]
theorem UpperHalfPlane.qExpansion_qParam (hh : 0 < h) :
    qExpansion h (fun τ : ℍ ↦ Function.Periodic.qParam h τ) = PowerSeries.X := by
  ext m
  rw [← qExpansion_coeff_unique hh (analyticAt_cuspFunction_qParam h)
    (c := fun m ↦ PowerSeries.coeff m (PowerSeries.X : PowerSeries ℂ)) (fun τ ↦ ?_) m]
  convert hasSum_ite_eq 1 (Function.Periodic.qParam h (τ : ℂ)) using 2 with m
  rw [PowerSeries.coeff_X]
  split_ifs with hm <;> simp [hm]

/-- The cusp function of a power of the `q`-parameter is analytic at `0`. -/
theorem UpperHalfPlane.analyticAt_cuspFunction_qParam_pow (h : ℝ) (m : ℕ) :
    AnalyticAt ℂ (cuspFunction h fun τ : ℍ ↦ Function.Periodic.qParam h τ ^ m) 0 := by
  have hq := analyticAt_cuspFunction_qParam h
  rw [← Pi.pow_def (fun τ : ℍ ↦ Function.Periodic.qParam h τ) m, cuspFunction_pow hq.continuousAt m]
  exact hq.pow m

/-- The `q`-expansion of the `m`-th power of the `q`-parameter is `X ^ m`. -/
@[simp]
theorem UpperHalfPlane.qExpansion_qParam_pow (hh : 0 < h) (m : ℕ) :
    qExpansion h (fun τ : ℍ ↦ Function.Periodic.qParam h τ ^ m) = PowerSeries.X ^ m := by
  rw [← Pi.pow_def (fun τ : ℍ ↦ Function.Periodic.qParam h τ) m,
    qExpansion_pow (analyticAt_cuspFunction_qParam h) m, qExpansion_qParam hh]

/-- The cusp function of `τ ↦ 1 - w * 𝕢 h τ ^ c` is analytic at `0`. -/
theorem UpperHalfPlane.analyticAt_cuspFunction_one_sub_mul_qParam_pow (h : ℝ) (c : ℕ) (w : ℂ) :
    AnalyticAt ℂ
      (cuspFunction h fun τ : ℍ ↦ 1 - w * Function.Periodic.qParam h τ ^ c) 0 :=
  analyticAt_cuspFunction_sub (analyticAt_cuspFunction_const h 1)
    (analyticAt_cuspFunction_smul (analyticAt_cuspFunction_qParam_pow h c) w)

/-- For `0 < h`, the `q`-expansion of `τ ↦ 1 - w * 𝕢 h τ ^ c` is `1 - C w * X ^ c`. -/
theorem UpperHalfPlane.qExpansion_one_sub_mul_qParam_pow (hh : 0 < h) (c : ℕ) (w : ℂ) :
    qExpansion h (fun τ : ℍ ↦ 1 - w * Function.Periodic.qParam h τ ^ c) =
      1 - PowerSeries.C w * PowerSeries.X ^ c := by
  have han1 : AnalyticAt ℂ (cuspFunction h (1 : ℍ → ℂ)) 0 := by
    rw [Pi.one_def]
    exact analyticAt_cuspFunction_const h 1
  have hanq := analyticAt_cuspFunction_qParam_pow h c
  have hfun : (fun τ : ℍ ↦ 1 - w * Function.Periodic.qParam h τ ^ c) =
      (1 : ℍ → ℂ) - w • fun τ : ℍ ↦ Function.Periodic.qParam h τ ^ c := by
    funext
    simp
  rw [hfun, _root_.UpperHalfPlane.qExpansion_sub han1 (analyticAt_cuspFunction_smul hanq w),
    _root_.UpperHalfPlane.qExpansion_one, _root_.UpperHalfPlane.qExpansion_smul hanq w,
    qExpansion_qParam_pow hh, Algebra.smul_def, PowerSeries.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]

/-- The cusp function of any integer power `𝕢 h ^ M` is meromorphic at `0`. -/
theorem UpperHalfPlane.meromorphicAt_cuspFunction_qParam_zpow (h : ℝ) (M : ℤ) :
    MeromorphicAt (cuspFunction h fun τ : ℍ ↦ Function.Periodic.qParam h τ ^ M) 0 :=
  meromorphicAt_cuspFunction_zpow (analyticAt_cuspFunction_qParam h).meromorphicAt M

/-- Twisting a cusp-meromorphic function by an integer power `𝕢 h ^ M` preserves cusp meromorphy
at `0`. -/
theorem UpperHalfPlane.meromorphicAt_cuspFunction_qParam_zpow_mul {f : ℍ → ℂ} (M : ℤ)
    (hf : MeromorphicAt (cuspFunction h f) 0) :
    MeromorphicAt (cuspFunction h fun τ : ℍ ↦ Function.Periodic.qParam h τ ^ M * f τ) 0 := by
  rw [← Pi.mul_def]
  exact meromorphicAt_cuspFunction_mul (meromorphicAt_cuspFunction_qParam_zpow h M) hf

/-- A periodic function whose `q`-expansion has no constant term is asymptotic to its first
coefficient times `q` at `i∞`: `f τ / q` tends to the coefficient of `q`. -/
theorem UpperHalfPlane.tendsto_div_qParam_atImInfty {f : ℍ → ℂ} (hh : 0 < h)
    (hfper : Function.Periodic (f ∘ ofComplex) h)
    (hfdiff : DifferentiableAt ℂ (cuspFunction h f) 0) (hf0 : (qExpansion h f).coeff 0 = 0) :
    Filter.Tendsto (fun τ ↦ f τ / Function.Periodic.qParam h τ) atImInfty
      (nhds ((qExpansion h f).coeff 1)) := by
  have hderiv : HasDerivAt (cuspFunction h f) ((qExpansion h f).coeff 1) 0 := by
    simpa [_root_.UpperHalfPlane.qExpansion_coeff] using hfdiff.hasDerivAt
  have h0 : cuspFunction h f 0 = 0 := by
    simpa [_root_.UpperHalfPlane.qExpansion_coeff] using hf0
  have hq : Filter.Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam h τ) atImInfty
      (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr ⟨_root_.UpperHalfPlane.qParam_tendsto_atImInfty hh,
      .of_forall fun τ ↦ Function.Periodic.qParam_ne_zero _⟩
  refine (hderiv.tendsto_slope_zero.comp hq).congr fun τ ↦ ?_
  simp [h0, _root_.UpperHalfPlane.eq_cuspFunction τ hh.ne' hfper, div_eq_inv_mul]

/-- **The `n`-th `q`-expansion coefficient as a `ℂ`-linear functional on cusp forms.**
`f ↦ (qExpansion h f).coeff n`, bundled: the coefficient of a linear combination of cusp forms
is that combination of their coefficients, by `map_add`, `map_sub` and `map_smul`. -/
def _root_.CuspForm.qExpansionCoeffₗ {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) (k : ℤ) (n : ℕ) : CuspForm Γ k →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff n).comp
    ((ModularForm.qExpansionLinearMap hh hΓ k).comp CuspForm.toModularFormₗ)

@[simp]
lemma _root_.CuspForm.qExpansionCoeffₗ_apply {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) {k : ℤ} (n : ℕ) (f : CuspForm Γ k) :
    CuspForm.qExpansionCoeffₗ hh hΓ k n f = (qExpansion h ⇑f).coeff n := by
  rw [CuspForm.qExpansionCoeffₗ, LinearMap.comp_apply, LinearMap.comp_apply,
    ModularForm.qExpansionLinearMap_apply]
  exact congrArg (fun g ↦ (qExpansion h g).coeff n) (funext (CuspForm.toModularFormₗ_apply f))

/-- **A cusp form is determined by its `q`-expansion.** The cusp-form counterpart of Mathlib's
`ModularForm.qExpansion_injective`: a cusp form and its image under the inclusion
`ModularFormClass.modularForm` have the same underlying function. -/
lemma _root_.CuspForm.qExpansion_injective {Γ : Subgroup (GL (Fin 2) ℝ)}
    (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) {k : ℤ} :
    Function.Injective (fun f : CuspForm Γ k ↦ qExpansion h f) := by
  refine fun f g hfg ↦ DFunLike.ext _ _ fun z ↦ ?_
  have := congrArg (fun m : ModularForm Γ k ↦ m z)
    (_root_.ModularForm.qExpansion_injective hh hΓ
      (a₁ := ModularFormClass.modularForm f) (a₂ := ModularFormClass.modularForm g) hfg)
  simpa using this

/-- **Modular forms with the same `q`-expansion are the same function**, even for different groups
and weights: each is the sum of its `q`-expansion at every point of `ℍ`. This compares forms of
different levels, where `ModularForm.qExpansion_injective` does not apply. -/
theorem _root_.ModularFormClass.coe_eq_of_qExpansion_eq {F G : Type*} [FunLike F ℍ ℂ]
    [FunLike G ℍ ℂ] {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} {k k' : ℤ} [ModularFormClass F Γ k]
    [ModularFormClass G Γ' k'] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    (hΓ' : h ∈ Γ'.strictPeriods) {f : F} {g : G} (hfg : qExpansion h f = qExpansion h g) :
    ⇑f = ⇑g := by
  have : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods hh hΓ⟩
  have : Fact (IsCusp OnePoint.infty Γ') := ⟨Γ'.isCusp_of_mem_strictPeriods hh hΓ'⟩
  funext τ
  refine (_root_.ModularForm.hasSum_qExpansion f hh hΓ τ).unique ?_
  rw [hfg]
  exact _root_.ModularForm.hasSum_qExpansion g hh hΓ' τ

/-- The translate `1 / d +ᵥ σ`, read in `ℂ`, is the subtraction `TauCeti.Periodic.qParam_sub`
expects: that lemma is stated at `z - j`, and the shift here enters as a `+ᵥ` on `ℍ`. Naming the
coercion bridge keeps the root-of-unity computation below free of casting. -/
private lemma coe_vadd_one_div_eq_sub {d : ℕ} (σ : ℍ) :
    ((((1 : ℝ) / (d : ℝ)) +ᵥ σ : ℍ) : ℂ) = (σ : ℂ) - -(1 / (d : ℂ)) := by
  rw [UpperHalfPlane.coe_vadd]
  push_cast
  ring

/-- **A shift by `1 / d` fixes every `q`-power the support condition leaves alive.** Translating
the argument by `1 / d` scales the `n`-th `q`-power by a `d`-th root of unity raised to `n`, which
for `d > 0` is trivial exactly on the multiples of `d` — and a coefficient function supported there
kills every other index. This is what a `q`-support hypothesis is spent on when descending along
`V_d`. For `d = 0` the shift `1 / d` is `0`, so it is the identity shift and every `q`-power is
fixed.
-/
theorem smul_qParam_pow_shift_eq {d : ℕ} {c : ℕ → ℂ}
    (hc : ∀ n : ℕ, ¬ d ∣ n → c n = 0) (σ : ℍ) (n : ℕ) :
    c n • Function.Periodic.qParam (1 : ℝ) ((((1 : ℝ) / (d : ℝ)) +ᵥ σ : ℍ) : ℂ) ^ n =
      c n • Function.Periodic.qParam (1 : ℝ) (σ : ℂ) ^ n := by
  rcases d.eq_zero_or_pos with rfl | hd
  · simp
  have : NeZero d := ⟨hd.ne'⟩
  have hqP : Function.Periodic.qParam (1 : ℝ) ((((1 : ℝ) / (d : ℝ)) +ᵥ σ : ℍ) : ℂ) =
      Function.Periodic.qParam (1 : ℝ) (σ : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ)) := by
    rw [coe_vadd_one_div_eq_sub, TauCeti.Periodic.qParam_sub]
    congr 1
    push_cast
    ring_nf
  by_cases hdn : d ∣ n
  · obtain ⟨m, rfl⟩ := hdn
    rw [hqP, mul_pow, pow_mul (Complex.exp _) d m,
      (Complex.isPrimitiveRoot_exp d (NeZero.ne d)).pow_eq_one, one_pow, mul_one]
  · rw [hc n hdn, zero_smul, zero_smul]

end TauCeti

end
