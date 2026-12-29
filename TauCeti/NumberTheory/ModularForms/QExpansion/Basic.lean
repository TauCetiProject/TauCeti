/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.Analysis.Complex.Periodic.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.UpperHalfPlane.IdentityTheorem
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import TauCeti.Topology.LimUnder

/-!
# The `q`-expansion as a linear map, and the power series of a raw cusp function

The `q`-expansion of modular forms for a determinant-one subgroup of `GL(2, ℝ)`, bundled as
a `ℂ`-linear map into power series, refining Mathlib's additive `ModularForm.qExpansionAddHom`.

Alongside it, `TauCeti.UpperHalfPlane.hasFPowerSeriesAt_cuspFunction`, the statement for a raw
function `f : ℍ → ℂ` that the `q`-expansion is the power series of an analytic cusp function at
`0`. `qExpansionFormalMultilinearSeries` needs `[FunLike F ℍ ℂ]`, so the series is spelled out as
`FormalMultilinearSeries.ofScalars`.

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
on a punctured neighbourhood of `0`. Constant functions have constant cusp functions, every cusp
function at the degenerate period `0` is meromorphic at `0`, and for an analytic cusp function
the cusp function and the `q`-expansion of a power are the powers.

When the group of strict periods is nondiscrete, its translations give an accumulating set
on which a modular form takes one value. The identity theorem then makes the form constant.

Finally, the `q`-parameter as a function on `ℍ`: it is periodic, its own `q`-expansion is `X`
(and that of its `m`-th power is `X ^ m`),
and a periodic function whose `q`-expansion has no constant term is asymptotic at `i∞` to its
`q`-coefficient times `q`.  These are what a function with a pole at the cusp, such as `j`, is
expanded through: one multiplies by `q` and divides the expansion of the product by `q`.

## Main declarations

* `TauCeti.UpperHalfPlane.analyticAt_cuspFunction_iff_eventually_mdifferentiableAt`:
  local cusp analyticity.
* `TauCeti.UpperHalfPlane.hasDerivAt_cuspFunction_of_mem_slitPlane`: the derivative of a raw
  cusp function off the logarithm's branch cut.

* `TauCeti.ModularForm.qExpansionLinearMap`.
* `ModularForm.qExpansion_zsmul` (at root, so dot notation on `ModularForm` elaborates): the
  `q`-expansion commutes with integer multiples.
* `ModularForm.qExpansion_sub_smul`: the `q`-expansion of `f - c • g` for modular forms `f`, `g`.
* `TauCeti.UpperHalfPlane.hasFPowerSeriesAt_cuspFunction`: the `q`-expansion of a raw function
  is the power series of its cusp function at `0`.
* `CuspForm.qExpansionCoeffₗ` (at root, so dot notation on `CuspForm` elaborates): the `n`-th
  coefficient as a `ℂ`-linear functional on cusp forms.
* `CuspForm.qExpansion_injective`: a cusp form is determined by its `q`-expansion.
* `ModularFormClass.coe_eq_of_qExpansion_eq`: modular forms for possibly different groups with the
  same `q`-expansion are the same function.
* `ModularFormClass.exists_const_of_not_discreteTopology_strictPeriods` gives constancy on the
  upper half-plane for a form with nondiscrete strict periods.
* `TauCeti.UpperHalfPlane.qExpansion_const` identifies the expansion of a constant with its
  constant power series at any real period.
* `TauCeti.smul_qParam_pow_shift_eq`: a shift by `1 / d` fixes every `q`-power that a
  `d`-supported coefficient function leaves alive.
* `TauCeti.UpperHalfPlane.cuspFunction_map₂_eventuallyEq`,
  `TauCeti.UpperHalfPlane.cuspFunction_qParam_pow_mul_eventuallyEq` and
  `TauCeti.UpperHalfPlane.qExpansion_congr`: cusp functions off `q = 0`.
* `TauCeti.UpperHalfPlane.analyticAt_cuspFunction_comp_qParam` and
  `TauCeti.UpperHalfPlane.qExpansion_comp_qParam`: for `ψ` analytic at `0`, the function `ψ(q)` on
  `ℍ` has an analytic cusp function, and its `q`-expansion is the Taylor series of `ψ`.
* `TauCeti.UpperHalfPlane.periodic_of_meromorphicAt_cuspFunction`: a holomorphic function
  with a meromorphic cusp function at positive width is periodic.
* `TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul` and its companions: meromorphy at `0`
  of cusp functions under the field operations.
* `TauCeti.UpperHalfPlane.cuspFunction_pow` and `TauCeti.UpperHalfPlane.qExpansion_pow`: powers of
  functions with analytic cusp functions.
* `TauCeti.UpperHalfPlane.qExpansion_qParam` and `TauCeti.UpperHalfPlane.qExpansion_qParam_pow`:
  the `q`-expansions of `q` and of its powers are `X` and its powers.
* `TauCeti.UpperHalfPlane.tendsto_div_qParam_atImInfty`: `f / q` tends to the `q`-coefficient of
  `f` when the constant coefficient vanishes.

* `TauCeti.UpperHalfPlane.cuspFunction_coe_comp_qParam_eventuallyEq`: the local germ of a
  periodic function recovered from its cusp function.
* `TauCeti.UpperHalfPlane.analyticAt_cuspFunction_mul`: cusp analyticity of a product.
* `TauCeti.UpperHalfPlane.analyticAt_cuspFunction_pow`,
  `TauCeti.UpperHalfPlane.analyticAt_cuspFunction_smul`: cusp analyticity of powers and scalar
  multiples.
* The first Euler operator on cusp functions is placed in
  `TauCeti.NumberTheory.ModularForms.QExpansion.Derivative` beside the normalized derivative.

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

/-- The `q`-expansion of the function `f - c • g` for modular forms `f` and `g`, possibly of
different weights. -/
theorem _root_.ModularForm.qExpansion_sub_smul {F G : Type*} [FunLike F ℍ ℂ] [FunLike G ℍ ℂ]
    {Γ : Subgroup (GL (Fin 2) ℝ)} (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) {a b : ℤ}
    (f : F) [ModularFormClass F Γ a] (g : G) [ModularFormClass G Γ b] (c : ℂ) :
    qExpansion h (⇑f - c • ⇑g) = qExpansion h f - PowerSeries.C c * qExpansion h g := by
  have hg := ModularFormClass.analyticAt_cuspFunction_zero g hh hΓ
  have hcg : AnalyticAt ℂ (cuspFunction h (c • ⇑g)) 0 := by
    rw [cuspFunction_smul hg.continuousAt]
    exact hg.const_smul
  rw [_root_.UpperHalfPlane.qExpansion_sub
    (ModularFormClass.analyticAt_cuspFunction_zero f hh hΓ) hcg,
    _root_.UpperHalfPlane.qExpansion_smul hg, PowerSeries.smul_eq_C_mul]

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

/-- Functions that agree sufficiently high in the upper half-plane have cusp functions
that agree on a punctured neighbourhood of zero for every positive width. -/
theorem UpperHalfPlane.cuspFunction_eventuallyEq_of_eventuallyEq_atImInfty (hh : 0 < h)
    (hfg : f =ᶠ[atImInfty] g) :
    cuspFunction h f =ᶠ[𝓝[≠] 0] cuspFunction h g := by
  have ht := tendsto_comap_im_ofComplex.comp (Function.Periodic.invQParam_tendsto hh)
  filter_upwards [self_mem_nhdsWithin, ht.eventually hfg] with q hq heq
  rw [cuspFunction_of_ne_zero hq, cuspFunction_of_ne_zero hq]
  exact heq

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

/-- Conversely, near a point `τ` of the upper half-plane, the cusp function of an `h`-periodic
function `g` (restricted to `ℍ`) composed with the local parameter `q = 𝕢 h τ` is `g` itself. -/
theorem UpperHalfPlane.cuspFunction_coe_comp_qParam_eventuallyEq (hh : h ≠ 0) (g : ℂ → ℂ)
    (hper : Function.Periodic ((fun z : ℍ ↦ g z) ∘ ofComplex) h) {τ : ℂ} (hτ : 0 < τ.im) :
    cuspFunction h (fun z : ℍ ↦ g z) ∘ Function.Periodic.qParam h =ᶠ[𝓝 τ] g := by
  have heq : cuspFunction h (fun z : ℍ ↦ g z) ∘ Function.Periodic.qParam h =
      (fun z : ℍ ↦ g z) ∘ ofComplex := by
    funext z
    exact Function.Periodic.eq_cuspFunction hh hper z
  rw [heq]
  exact (eventuallyEq_coe_comp_ofComplex hτ).fun_comp g

/-- The product of two functions with cusp functions analytic at `0` has a cusp function
analytic at `0`. -/
theorem UpperHalfPlane.analyticAt_cuspFunction_mul
    (hf : AnalyticAt ℂ (cuspFunction h f) 0) (hg : AnalyticAt ℂ (cuspFunction h g) 0) :
    AnalyticAt ℂ (cuspFunction h (f * g)) 0 := by
  rw [UpperHalfPlane.cuspFunction_mul hf.continuousAt hg.continuousAt]
  exact hf.mul hg

/-- A scalar multiple of a function with cusp function analytic at `0` has cusp function
analytic at `0`. -/
theorem UpperHalfPlane.analyticAt_cuspFunction_smul (c : ℂ)
    (hf : AnalyticAt ℂ (cuspFunction h f) 0) :
    AnalyticAt ℂ (cuspFunction h (c • f)) 0 := by
  rw [UpperHalfPlane.cuspFunction_smul hf.continuousAt]
  exact hf.const_smul

/-- The `q`-expansion only depends on the cusp function off `q = 0`. -/
theorem UpperHalfPlane.qExpansion_congr (hfg : cuspFunction h f =ᶠ[𝓝[≠] 0] cuspFunction h g) :
    qExpansion h f = qExpansion h g := by
  ext n
  rw [_root_.UpperHalfPlane.qExpansion_coeff, _root_.UpperHalfPlane.qExpansion_coeff,
    (cuspFunction_eventuallyEq_nhds hfg).iteratedDeriv_eq]

/-- A nonzero value of the cusp function at zero gives a nonzero constant coefficient, so the
`q`-expansion has order zero. -/
theorem UpperHalfPlane.qExpansion_order_eq_zero_of_cuspFunction_ne_zero
    (h0 : cuspFunction h f 0 ≠ 0) : (qExpansion h f).order = 0 := by
  rw [← not_ne_iff, PowerSeries.order_ne_zero_iff_constCoeff_eq_zero]
  by_contra hcoeff
  exact h0 (by
    simpa [← PowerSeries.coeff_zero_eq_constantCoeff, qExpansion_coeff, iteratedDeriv_zero]
      using hcoeff)

open Filter Complex Topology in
/-- A modular form with nondiscrete strict periods is constant on the upper half-plane. -/
theorem _root_.ModularFormClass.exists_const_of_not_discreteTopology_strictPeriods
    {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} {F : Type*} [FunLike F ℍ ℂ]
    [ModularFormClass F Γ k] (f : F) (hd : ¬ DiscreteTopology Γ.strictPeriods) :
    ∃ c : ℂ, ⇑f = fun _ ↦ c := by
  have hdense : Dense (Γ.strictPeriods : Set ℝ) :=
    AddSubgroup.dense_iff_not_isAddCyclic.mpr
      (hd ∘ AddSubgroup.isAddCyclic_iff_discreteTopology.mp)
  let g := f ∘ ofComplex
  have hg : AnalyticOnNhd ℂ g upperHalfPlaneSet :=
    (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f)).analyticOnNhd
      isOpen_upperHalfPlaneSet
  have ht : Tendsto (fun t : ℝ ↦ I + (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] I) := by
    have hc : Continuous (fun t : ℝ ↦ I + (t : ℂ)) := by fun_prop
    simpa only [ofReal_zero, add_zero] using (hc.continuousWithinAt (x := 0)).tendsto_nhdsWithin
      (s := ({0}ᶜ : Set ℝ)) (t := ({I}ᶜ : Set ℂ)) (fun t ht ↦ by simpa using ht)
  have hp : ∃ᶠ t in 𝓝[≠] (0 : ℝ), t ∈ Γ.strictPeriods :=
    mem_closure_ne_iff_frequently_within.mp ((hdense.sdiff_singleton 0) 0)
  have he := hg.eqOn_of_preconnected_of_frequently_eq (g := fun _ ↦ g I) analyticOnNhd_const
    (convex_halfSpace_im_gt 0).isPreconnected (z₀ := I) (by simp [upperHalfPlaneSet])
    (ht.frequently (hp.mono fun t ht ↦ SlashInvariantFormClass.periodic_comp_ofComplex f ht I))
  exact ⟨g I, funext fun z ↦ by simpa [g] using he z.im_pos⟩

/-- The cusp function of a constant function is constant. -/
@[simp]
theorem UpperHalfPlane.cuspFunction_const (h : ℝ) (c : ℂ) :
    cuspFunction h (fun _ : ℍ ↦ c) = fun _ ↦ c := by
  have h_lim : limUnder (𝓝[≠] (0 : ℂ))
      (((fun _ ↦ c : ℍ → ℂ) ∘ ofComplex) ∘ Function.Periodic.invQParam h) = c :=
    Filter.Tendsto.limUnder_eq tendsto_const_nhds
  rw [cuspFunction, Function.Periodic.cuspFunction, h_lim]
  exact Function.update_eq_self 0 (fun _ ↦ c)

/-- The `q`-expansion of a constant function at any period is the constant series. -/
@[simp]
theorem UpperHalfPlane.qExpansion_const (h : ℝ) (c : ℂ) :
    qExpansion h (fun _ ↦ c) = PowerSeries.C c := by
  ext n
  rw [PowerSeries.coeff_C, qExpansion_coeff, UpperHalfPlane.cuspFunction_const, iteratedDeriv_const]
  split_ifs <;> simp_all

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

/-- The pullback along the local parameter of a function analytic at zero has an analytic cusp
function. For `h ≤ 0` the cusp function is constant near zero. -/
theorem UpperHalfPlane.analyticAt_cuspFunction_comp_qParam (h : ℝ) {ψ : ℂ → ℂ}
    (hψ : AnalyticAt ℂ ψ 0) :
    AnalyticAt ℂ (cuspFunction h fun τ : ℍ ↦ ψ (Function.Periodic.qParam h τ)) 0 := by
  rcases le_or_gt h 0 with hh | hh
  · exact analyticAt_const.congr (cuspFunction_eventuallyEq_const_of_nonpos hh _).symm
  · exact hψ.congr (cuspFunction_comp_qParam_eventuallyEq hh hψ.continuousAt).symm

/-- The `q`-expansion of the pullback along the local parameter of a function analytic at zero is
the Taylor series of that function. -/
theorem UpperHalfPlane.qExpansion_comp_qParam (hh : 0 < h) {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0) :
    qExpansion h (fun τ : ℍ ↦ ψ (Function.Periodic.qParam h τ)) = taylorSeries ψ 0 := by
  rw [qExpansion_eq_taylorSeries (analyticAt_cuspFunction_comp_qParam h hψ),
    taylorSeries_congr (cuspFunction_comp_qParam_eventuallyEq hh hψ.continuousAt)]

/-- At nonpositive width `h`, the `q`-expansion of `f` is that of the constant function with
value `f (ofComplex 0)`. -/
theorem UpperHalfPlane.qExpansion_of_nonpos (hh : h ≤ 0) (f : ℍ → ℂ) :
    qExpansion h f = qExpansion h (fun _ : ℍ ↦ f (ofComplex 0)) := by
  have h0 : (0 : ℂ).im ≤ 0 := by simp
  rw [ofComplex_apply_of_im_nonpos h0]
  refine UpperHalfPlane.qExpansion_congr ?_
  simpa only [UpperHalfPlane.cuspFunction_const] using
    (UpperHalfPlane.cuspFunction_eventuallyEq_const_of_nonpos hh f).filter_mono
      nhdsWithin_le_nhds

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

/-- A power of a function with cusp function analytic at `0` has cusp function analytic at `0`. -/
theorem UpperHalfPlane.analyticAt_cuspFunction_pow
    (hf : AnalyticAt ℂ (cuspFunction h f) 0) (n : ℕ) :
    AnalyticAt ℂ (cuspFunction h (f ^ n)) 0 := by
  rw [UpperHalfPlane.cuspFunction_pow hf.continuousAt]
  exact hf.pow n

/-- The `q`-expansion of a power is the power of the `q`-expansion, when the cusp function is
analytic at `0`. -/
theorem UpperHalfPlane.qExpansion_pow (hf : AnalyticAt ℂ (cuspFunction h f) 0) :
    ∀ n : ℕ, qExpansion h (f ^ n) = qExpansion h f ^ n
  | 0 => by rw [pow_zero, pow_zero, _root_.UpperHalfPlane.qExpansion_one]
  | n + 1 => by
    have h_an : AnalyticAt ℂ (cuspFunction h (f ^ n)) 0 := by
      rw [cuspFunction_pow hf.continuousAt n]
      exact hf.pow n
    rw [pow_succ, pow_succ, _root_.UpperHalfPlane.qExpansion_mul h_an hf, qExpansion_pow hf n]

open Function in
/-- A holomorphic function with a meromorphic cusp function at positive width `h` is
`h`-periodic. -/
theorem UpperHalfPlane.periodic_of_meromorphicAt_cuspFunction {f : ℍ → ℂ}
    (hh : 0 < h) (hf : MeromorphicAt (cuspFunction h f) 0)
    (hfhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) : Periodic (f ∘ ofComplex) h := by
  have hq : Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam h τ) atImInfty (𝓝[≠] 0) :=
    (Periodic.qParam_tendsto hh).comp tendsto_coe_atImInfty
  obtain ⟨A, hA⟩ := (atImInfty_mem _).mp (hq.eventually hf.eventually_analyticAt)
  let B := max A 0
  let F := f ∘ ofComplex
  let G := cuspFunction h f ∘ Function.Periodic.qParam h
  have hF : AnalyticOnNhd ℂ F upperHalfPlaneSet :=
    (UpperHalfPlane.mdifferentiable_iff.mp hfhol).analyticOnNhd isOpen_upperHalfPlaneSet
  have hB {z : ℂ} (hz : B < z.im) : 0 < z.im := (le_max_right A 0).trans_lt hz
  have hG : AnalyticOnNhd ℂ G {z : ℂ | B < z.im} := by
    intro z hz
    have hz' : B < z.im := hz
    have hc := hA (⟨z, hB hz'⟩ : ℍ) ((le_max_left A 0).trans hz'.le)
    exact hc.comp (Function.Periodic.differentiable_qParam.analyticAt z)
  let r := Real.exp (-2 * Real.pi * (B + 1) / h)
  have hr : 0 < r := Real.exp_pos _
  have hr' : (r : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hr
  have h0 : B < (Periodic.invQParam h (r : ℂ)).im := by
    rw [Periodic.im_invQParam, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    dsimp only [r]
    rw [Real.log_exp]
    have he : -h / (2 * Real.pi) * (-2 * Real.pi * (B + 1) / h) = B + 1 := by
      field_simp [hh.ne', Real.pi_ne_zero]
    rw [he]
    linarith
  have hloc : F =ᶠ[𝓝 (Periodic.invQParam h (r : ℂ))] G := by
    filter_upwards [TauCeti.Periodic.invQParam_qParam_eventuallyEq hh.ne' hr'] with z hz
    simp only [F, G, Function.comp_apply, TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero
      (Periodic.qParam_ne_zero z), hz, id_eq]
  have hF' : AnalyticOnNhd ℂ F {z : ℂ | B < z.im} := fun z hz ↦ hF z (hB hz)
  have hFG := hF'.eqOn_of_preconnected_of_eventuallyEq hG
    (convex_halfSpace_im_gt B).isPreconnected h0 hloc
  have hGper : Periodic G h := (TauCeti.Periodic.periodic_qParam h).comp (cuspFunction h f)
  have hEq : (fun τ : ℍ ↦ f (h +ᵥ τ)) = f :=
    UpperHalfPlane.eq_of_forall_im_gt_eq B
    ((UpperHalfPlane.mdifferentiable_iff.mp
      ((UpperHalfPlane.mdifferentiable_comp_vadd_iff h).2 hfhol)).analyticOnNhd
        isOpen_upperHalfPlaneSet) hF
    fun τ hτ ↦ by
      have hτ' : B < (h +ᵥ τ).im := by simpa only [vadd_im] using hτ
      have heq : F ((h +ᵥ τ : ℍ) : ℂ) = F (τ : ℂ) := by
        rw [hFG hτ', hFG hτ]
        simpa only [coe_vadd, add_comm] using hGper (τ : ℂ)
      simpa only [F, Function.comp_apply, ofComplex_apply] using heq
  exact UpperHalfPlane.periodic_comp_ofComplex_iff.mpr (congrFun hEq)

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

/-- At the degenerate period `0` the cusp function is constant off `q = 0`, since
`Function.Periodic.invQParam 0` vanishes there, so it is meromorphic at `0`. -/
theorem UpperHalfPlane.meromorphicAt_cuspFunction_zero_period :
    MeromorphicAt (cuspFunction 0 f) 0 :=
  (MeromorphicAt.const (f (ofComplex 0)) 0).congr <| eventually_nhdsWithin_of_forall fun q hq ↦ by
    rw [cuspFunction_of_ne_zero (Set.mem_compl_singleton_iff.mp hq), Function.Periodic.invQParam,
      Complex.ofReal_zero, zero_div, zero_mul]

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

/-- The order at `0` of `q ^ k` times the cusp function of `f`. -/
theorem UpperHalfPlane.meromorphicOrderAt_pow_mul_cuspFunction {k : ℕ}
    (hf : MeromorphicAt (cuspFunction h f) 0) :
    meromorphicOrderAt (fun q ↦ q ^ k * cuspFunction h f q) 0 =
      k + meromorphicOrderAt (cuspFunction h f) 0 := by
  have hq : MeromorphicAt (fun q : ℂ ↦ q ^ k) 0 := (analyticAt_id.pow k).meromorphicAt
  rw [fun_meromorphicOrderAt_mul hq hf]
  congr 1
  simpa using fun_meromorphicOrderAt_pow_id_sub_const (x := (0 : ℂ)) (n := k)

end CuspFunction

/-- The cusp function of the `q`-parameter is analytic at `0`. -/
theorem UpperHalfPlane.analyticAt_cuspFunction_qParam (h : ℝ) :
    AnalyticAt ℂ (cuspFunction h fun τ : ℍ ↦ Function.Periodic.qParam h τ) 0 :=
  analyticAt_cuspFunction_comp_qParam h analyticAt_id

/-- The `q`-expansion of the `q`-parameter itself is the variable `X`. -/
@[simp]
theorem UpperHalfPlane.qExpansion_qParam (hh : 0 < h) :
    qExpansion h (fun τ : ℍ ↦ Function.Periodic.qParam h τ) = PowerSeries.X := by
  rw [qExpansion_comp_qParam hh (ψ := fun q ↦ q) analyticAt_id, taylorSeries_id]

/-- The cusp function of a power of the `q`-parameter is analytic at `0`. -/
theorem UpperHalfPlane.analyticAt_cuspFunction_qParam_pow (h : ℝ) (m : ℕ) :
    AnalyticAt ℂ (cuspFunction h fun τ : ℍ ↦ Function.Periodic.qParam h τ ^ m) 0 :=
  analyticAt_cuspFunction_comp_qParam h (analyticAt_id.pow m)

/-- The `q`-expansion of the `m`-th power of the `q`-parameter is `X ^ m`. -/
@[simp]
theorem UpperHalfPlane.qExpansion_qParam_pow (hh : 0 < h) (m : ℕ) :
    qExpansion h (fun τ : ℍ ↦ Function.Periodic.qParam h τ ^ m) = PowerSeries.X ^ m := by
  rw [← Pi.pow_def (fun τ : ℍ ↦ Function.Periodic.qParam h τ) m,
    qExpansion_pow (analyticAt_cuspFunction_qParam h) m, qExpansion_qParam hh]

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

namespace UpperHalfPlane

open Complex Filter Function Real
open scoped Topology

/-- A positive-width cusp germ detects holomorphy on a neighbourhood in the upper half plane. -/
theorem analyticAt_cuspFunction_iff_eventually_mdifferentiableAt {h : ℝ} (hh : 0 < h)
    {f : ℍ → ℂ} {q : ℂ} (hq : q ∈ slitPlane) (hq1 : ‖q‖ < 1) :
    AnalyticAt ℂ (_root_.UpperHalfPlane.cuspFunction h f) q ↔
      ∀ᶠ τ in 𝓝 (ofComplex (Function.Periodic.invQParam h q)),
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ) f τ := by
  rw [_root_.UpperHalfPlane.cuspFunction]
  rw [TauCeti.Periodic.analyticAt_cuspFunction_iff hh.ne' hq,
    Complex.analyticAt_iff_eventually_differentiableAt]
  have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one hh hq1 (slitPlane_ne_zero hq)
  have hfilter : 𝓝 (Function.Periodic.invQParam h q) =
      Filter.map ((↑) : ℍ → ℂ) (𝓝 (ofComplex (Function.Periodic.invQParam h q))) := by
    rw [isOpenEmbedding_coe.map_nhds_eq, ofComplex_apply_of_im_pos him]
  rw [hfilter, eventually_map]
  constructor
  · intro hf
    filter_upwards [hf] with τ hτ
    exact _root_.UpperHalfPlane.mdifferentiableAt_iff.mpr hτ
  · intro hf
    filter_upwards [hf] with τ hτ
    exact _root_.UpperHalfPlane.mdifferentiableAt_iff.mp hτ

/-- Differentiability of a cusp lift agrees with complex differentiability of its pullback. -/
theorem mdifferentiableAt_ofComplex_invQParam_iff {h : ℝ} {F : ℍ → ℂ} {q : ℂ}
    (hh : 0 < h) (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ) F
      (_root_.UpperHalfPlane.ofComplex (Function.Periodic.invQParam h q)) ↔
      DifferentiableAt ℂ (F ∘ _root_.UpperHalfPlane.ofComplex)
        (Function.Periodic.invQParam h q) := by
  have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one hh hq1 hq0
  rw [_root_.UpperHalfPlane.mdifferentiableAt_iff,
    _root_.UpperHalfPlane.ofComplex_apply_of_im_pos him]

/-- Derivative of a raw cusp pullback. Only positive widths require differentiability
at the upper-half-plane lift; nonpositive widths give a locally constant pullback. -/
theorem hasDerivAt_cuspFunction_of_mem_slitPlane {h : ℝ} {F : ℍ → ℂ} {q : ℂ}
    (hF : 0 < h → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ) F
      (_root_.UpperHalfPlane.ofComplex (Function.Periodic.invQParam h q)))
    (hq : q ∈ slitPlane) (hq1 : ‖q‖ < 1) :
    HasDerivAt ((_root_.UpperHalfPlane.cuspFunction h) F)
      (deriv (F ∘ _root_.UpperHalfPlane.ofComplex) (Function.Periodic.invQParam h q) *
        ((h : ℂ) / (2 * π * I) * q⁻¹)) q := by
  by_cases hh : 0 < h
  · have hF := hF hh
    have hq0 : q ≠ 0 := slitPlane_ne_zero hq
    have hdiff := (mdifferentiableAt_ofComplex_invQParam_iff hh hq0 hq1).mp hF
    have hinv : HasDerivAt (Function.Periodic.invQParam h) (((h : ℂ) / (2 * π * I)) * q⁻¹) q := by
      have hfun : Function.Periodic.invQParam h =
          fun z ↦ ((h : ℂ) / (2 * π * I)) * Complex.log z := by
        funext z
        simp only [Function.Periodic.invQParam, div_eq_mul_inv]
      rw [hfun]
      exact (Complex.hasDerivAt_log hq).const_mul (((h : ℂ) / (2 * π * I)))
    apply (hdiff.hasDerivAt.comp q hinv).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hq0] with z hz
    simpa only [_root_.UpperHalfPlane.cuspFunction, Function.comp_apply] using
      TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := h) hz F
  · have hq0 : q ≠ 0 := slitPlane_ne_zero hq
    rcases lt_or_eq_of_le (le_of_not_gt hh) with hh | rfl
    · have him : (Function.Periodic.invQParam h q).im < 0 := by
        rw [Function.Periodic.im_invQParam]
        exact mul_neg_of_pos_of_neg
          (div_pos (neg_pos.mpr hh) (mul_pos (by norm_num) Real.pi_pos))
          (Real.log_neg (norm_pos_iff.mpr hq0) hq1)
      have hconst : F ∘ _root_.UpperHalfPlane.ofComplex =ᶠ[𝓝
          (Function.Periodic.invQParam h q)]
          fun _ ↦ F (_root_.UpperHalfPlane.ofComplex (Function.Periodic.invQParam h q)) := by
        filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds him]
          with z hz
        exact congrArg F (_root_.UpperHalfPlane.ofComplex_apply_eq_of_im_nonpos
          (le_of_lt hz) him.le)
      have hinv := (TauCeti.Periodic.analyticAt_invQParam (h := h) hq).continuousAt
      have hcusp : _root_.UpperHalfPlane.cuspFunction h F =ᶠ[𝓝 q]
          fun _ ↦ F (_root_.UpperHalfPlane.ofComplex (Function.Periodic.invQParam h q)) := by
        filter_upwards [hinv.tendsto.eventually hconst, eventually_ne_nhds hq0] with z hz hz0
        rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hz0]
        exact hz
      rw [hconst.deriv_eq, deriv_const, zero_mul]
      exact (hasDerivAt_const q _).congr_of_eventuallyEq hcusp
    · have hcusp : _root_.UpperHalfPlane.cuspFunction 0 F =ᶠ[𝓝 q]
          fun _ ↦ F (_root_.UpperHalfPlane.ofComplex 0) := by
        filter_upwards [eventually_ne_nhds hq0] with z hz
        rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hz]
        simp [Function.Periodic.invQParam]
      simp only [Complex.ofReal_zero, zero_div, zero_mul, mul_zero]
      exact (hasDerivAt_const q _).congr_of_eventuallyEq hcusp





end UpperHalfPlane

end TauCeti

end
