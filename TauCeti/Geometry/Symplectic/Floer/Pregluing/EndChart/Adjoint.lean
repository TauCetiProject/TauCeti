/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Linearization.Pullback
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Adjoint
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Density

import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.EndLinearization.Chart
import TauCeti.Geometry.Symplectic.JHolomorphic.Line
import TauCeti.MeasureTheory.Function.Jacobian.Plane
import TauCeti.MeasureTheory.Integral.Rectangle
import TauCeti.Topology.MetricSpace.Pseudo.Basic

/-!
# The formal adjoint along a map pre-glued to a Floer cylinder at a holomorphic end

Let `ψ : ℝ × ℝ → ℝ × ℝ` be the chart of a cylindrical end of a punctured Riemann surface, written in
real coordinates: a smooth map of period one in `t`, with end coordinates `e`
(`TauCeti.Floer.IsEndChart`), whose derivative is complex linear with positive Jacobian and which is
injective on `(R₁, ∞) × (0, 1)`. The ends of a pair of pants and the end of a PSS plane are of this
kind. Suppose that beyond the height `R₁` the structures are `J_e(t)`, the perturbation pulled back
along `ψ` is `H_e(t) dt`, and `u` solves the Floer equation, its end converging to an orbit `x`; and
let `v` be a Floer cylinder of the end data converging to `x` as `s → -∞`. Gluing the broken
configuration `(u, v)` starts from the pre-glued map `w_R = preglueEndChart ψ e x u v R`
(`TauCeti.Floer.preglueEndChart`), which is `u` up to the height `R - 1` of the end and the
translate `v(s - 2R, t)` beyond `R + 1`. The Newton iteration that corrects `w_R` to a solution
needs a right inverse of the linearized operator along `w_R` whose norm is bounded independently of
`R`; for regular `u` and `v` it comes from an injectivity estimate for the formal adjoint
`D^*_{w_R}` (`TauCeti.SymplecticForm.floerLinearizationAdjoint`) with a constant independent of `R`.

This file proves that estimate on the far part of the end, where `w_R` is close to the translate of
`v`. Let `w ≥ 0` be a continuous weight dominating the Jacobian of the chart, `det dψ ≤ w ∘ ψ`
beyond `R₁`, and let the formal adjoint `D^*_v` satisfy the injectivity estimate
`‖η‖²_{W^{1,2}} ≤ Cv ‖D^*_v η‖²_{L²}` on the cylinder. Then for every large `R`, every `C²` covector
field `η` of compact support with `η ∘ ψ` vanishing outside a band `(R / 2, b) × ℝ`, whose formal
adjoint `D^*_{w_R} η` along `w_R` is continuous, satisfies

`∫_{(0, ∞) × [0, 1]} (‖∂s η'‖² + ‖∂t η'‖² + ‖η'‖²) ≤ 16 Cv ∫ w ‖D^*_{w_R} η‖²`

(in the namespace `TauCeti.SymplecticForm`,
`eventually_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_preglueEndChart`)
where `η' = η (ψ ·) ∘ (a + b J)` is `η` read in the chart (`TauCeti.Floer.covectorPullback`). The
constant does not depend on `R`. It is the counterpart along `w_R` of the end estimate
`exists_forall_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_of_chart`
along a solution.

* **In the end chart.** Beyond the height `R / 2` the pre-glued map read in `ψ` is the pre-glued
  map of the two cylinders `u ∘ ψ` and `v` (`TauCeti.Floer.preglue`), translated by `R`
  (`TauCeti.Floer.preglueEndChart_chart`). After translating back, the covector field lives on the
  far side `s > -R / 2` of the neck, where the formal adjoint along the pre-glued cylinder is close
  to that along `v(· - R, ·)`; there the estimate for `D^*_v` gives the injectivity estimate with
  the constant `4 Cv`
  (`eventually_setIntegral_sobolev_le_mul_setIntegral_floerLinearizationAdjoint_preglue_far`).
  That estimate only sees `u ∘ ψ` far out on the end, so it is applied to an extension of `u ∘ ψ`
  to the whole cylinder through the stationary cylinder over `x`.
* **Back on the surface.** A holomorphic change of coordinates multiplies the formal adjoint by
  the Jacobian `det dψ = a² + b²` along a solution of the Floer equation
  (`floerLinearizationAdjoint_covectorPullback_of_chart`). The pre-glued map is a solution except
  on the neck `R - 1 ≤ s ≤ R + 1`, and there the defect is the term `b η' ∘ (dJ(·)) F(w_R)`
  (`floerLinearizationAdjoint_covectorPullback_of_chart_eq_sub`). Since `b F(w_R)` is controlled by
  the Floer operator of `w_R` read in the chart (`floerOperator_comp_of_chart`), which is
  `O(e^{-κR})` when `u ∘ ψ` and `v` converge exponentially to `x`
  (`exists_eventually_norm_floerOperator_preglueEndChart_comp_le`), the defect is absorbed for
  large `R`. One factor of the Jacobian is absorbed by the change of variables along `ψ`, and the
  other is bounded by the weight `w`.

The target is a symplectic vector space. The estimate on the rest of the surface, where `w_R` is
`u`, and the patching of the two into an injectivity estimate on the whole surface, are not
treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the uniformly bounded right inverses of glued Cauchy–Riemann operators.
-/

public section

open Set Function Filter MeasureTheory ContinuousLinearMap
open scoped Topology NNReal

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### Extending the end of `u` to a cylinder -/

/-- The reading `u ∘ ψ` of `u` in the end chart beyond the height `T₀ + 1`, extended to the whole
cylinder through the stationary cylinder over `x`. -/
private noncomputable def endExtension (ψ : ℝ × ℝ → ℝ × ℝ) (T₀ : ℝ) (x : ℝ → V) (u : ℝ × ℝ → V)
    (z : ℝ × ℝ) : V :=
  x z.2 + Real.smoothTransition (z.1 - T₀) • (u (ψ z) - x z.2)

omit [FiniteDimensional ℝ V] in
private theorem endExtension_of_le {ψ : ℝ × ℝ → ℝ × ℝ} {T₀ : ℝ} {x : ℝ → V} {u : ℝ × ℝ → V}
    {z : ℝ × ℝ} (hz : T₀ + 1 ≤ z.1) : endExtension ψ T₀ x u z = u (ψ z) := by
  rw [endExtension, Real.smoothTransition.one_of_one_le (by linarith), one_smul,
    add_sub_cancel]

omit [FiniteDimensional ℝ V] in
private theorem endExtension_eventuallyEq {ψ : ℝ × ℝ → ℝ × ℝ} {T₀ : ℝ} {x : ℝ → V}
    {u : ℝ × ℝ → V} {z : ℝ × ℝ} (hz : T₀ + 1 < z.1) :
    endExtension ψ T₀ x u =ᶠ[𝓝 z] u ∘ ψ :=
  (continuousAt_const.eventually_lt continuous_fst.continuousAt hz).mono fun _ h ↦
    endExtension_of_le h.le

omit [FiniteDimensional ℝ V] in
/-- The extension is `C²` when `ψ` and `x` are, and `u` is `C²` far out on the end. -/
private theorem contDiff_endExtension {ψ : ℝ × ℝ → ℝ × ℝ} {T₀ : ℝ} {x : ℝ → V} {u : ℝ × ℝ → V}
    (hψ : ContDiff ℝ 2 ψ) (hx : ContDiff ℝ 2 x)
    (hu : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ContDiffAt ℝ 2 u (ψ ζ)) :
    ContDiff ℝ 2 (endExtension ψ T₀ x u) := by
  have hx' : ContDiff ℝ 2 fun z : ℝ × ℝ ↦ x z.2 := hx.comp contDiff_snd
  refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
  rcases lt_or_ge z.1 T₀ with h | h
  · -- Below the height `T₀` the extension is the stationary cylinder over `x`.
    refine hx'.contDiffAt.congr_of_eventuallyEq
      ((continuous_fst.continuousAt.eventually_lt continuousAt_const h).mono fun w hw ↦ ?_)
    rw [endExtension, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul, add_zero]
  · exact hx'.contDiffAt.add ((Real.smoothTransition.contDiff.comp
      (contDiff_fst.sub contDiff_const)).contDiffAt.smul
      (((hu z h).comp z hψ.contDiffAt).sub hx'.contDiffAt))

/-- If `u ∘ ψ` converges to `x` in `C¹` at the exponential rate `κ`, its extension converges to
`x` together with its `t`-derivative, uniformly in `t ∈ [0, 1]`. -/
private theorem tendstoUniformlyOn_endExtension (ω : SymplecticForm V) {ψ : ℝ × ℝ → ℝ × ℝ}
    {T₀ : ℝ} {H : ℝ → V → ℝ} {x : ℝ → V} {u : ℝ × ℝ → V} {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ ψ) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ ψ) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C * Real.exp (-(κ * s))) :
    TendstoUniformlyOn (fun s t ↦ endExtension ψ T₀ x u (s, t)) x atTop (Icc 0 1) ∧
      TendstoUniformlyOn (fun s t ↦ fderiv ℝ (endExtension ψ T₀ x u) (s, t) stdComplexLineImag)
        (fun t ↦ ω.hamiltonianVectorField (H t) (x t)) atTop (Icc 0 1) := by
  have he := Real.tendsto_const_mul_exp_neg_mul_atTop C hκ
  refine ⟨tendstoUniformlyOn_of_dist_le he ?_, tendstoUniformlyOn_of_dist_le he ?_⟩
  · filter_upwards [hux, eventually_ge_atTop (T₀ + 1)] with s hs hsR t ht
    rw [endExtension_of_le (by exact hsR), dist_eq_norm]
    exact hs t ht
  · filter_upwards [hdux, eventually_gt_atTop (T₀ + 1)] with s hs hsR t ht
    rw [(endExtension_eventuallyEq (z := (s, t)) hsR).fderiv_eq, dist_eq_norm]
    exact ((fderiv ℝ _ _).norm_apply_stdComplexLineImag_sub_le _).trans (hs t ht)

omit [FiniteDimensional ℝ V] in
/-- Beyond the height `T₀ + 1`, for `T₀ ≥ 0`, the pre-glued map read in the end chart is the
pre-glued cylinder of the extension of `u ∘ ψ`, translated by `R`. -/
private theorem preglueEndChart_chart_eq {ψ e : ℝ × ℝ → ℝ × ℝ} (hψe : IsEndChart ψ e)
    {T₀ R : ℝ} (hT₀ : 0 ≤ T₀) {x : ℝ → V} {u v : ℝ × ℝ → V} (hxp : Periodic x 1)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {ζ : ℝ × ℝ} (hζ : T₀ + 1 ≤ ζ.1) :
    preglueEndChart ψ e x u v R (ψ ζ) = preglue x (endExtension ψ T₀ x u) v R (ζ - (R, 0)) := by
  obtain ⟨s, t⟩ := ζ
  have he : endExtension ψ T₀ x u ((s - R, t) + (R, 0)) = (u ∘ ψ) ((s - R, t) + (R, 0)) := by
    rw [Prod.mk_add_mk, sub_add_cancel, add_zero, endExtension_of_le hζ, comp_apply]
  rw [preglueEndChart_chart hψe hxp hvp (by dsimp only at hζ; linarith) t, Prod.mk_sub_mk,
    sub_zero, ← sub_left_inj (a := x (s - R, t).2), preglue_sub, preglue_sub, he]

omit [FiniteDimensional ℝ V] in
private theorem preglueEndChart_comp_eventuallyEq {ψ e : ℝ × ℝ → ℝ × ℝ} (hψe : IsEndChart ψ e)
    {T₀ R : ℝ} (hT₀ : 0 ≤ T₀) {x : ℝ → V} {u v : ℝ × ℝ → V} (hxp : Periodic x 1)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {ζ : ℝ × ℝ} (hζ : T₀ + 1 < ζ.1) :
    preglueEndChart ψ e x u v R ∘ ψ =ᶠ[𝓝 ζ]
      fun ζ' ↦ preglue x (endExtension ψ T₀ x u) v R (ζ' - (R, 0)) :=
  (continuousAt_const.eventually_lt continuous_fst.continuousAt hζ).mono fun _ h ↦
    preglueEndChart_chart_eq hψe hT₀ hxp hvp h.le

/-- **The adjoint of the end data along the pre-glued map.** Beyond the height `T₀ + 1`, for
`T₀ ≥ 0`, the formal adjoint of the cylindrical end data along `w_R ∘ ψ` on a covector field `η'`
at `ζ` is the formal adjoint along the pre-glued cylinder of the extension of `u ∘ ψ` on the
translate `η'(· + (R, 0))` at `ζ - (R, 0)`. -/
private theorem floerLinearizationAdjoint_preglueEndChart_comp (ω : SymplecticForm V)
    {ψ e : ℝ × ℝ → ℝ × ℝ} (hψe : IsEndChart ψ e) {H : ℝ → V → ℝ}
    {Je : ℝ → V → AlmostComplexStructure V} {T₀ R : ℝ} (hT₀ : 0 ≤ T₀) {x : ℝ → V}
    {u v : ℝ × ℝ → V} (hxp : Periodic x 1) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (η' : ℝ × ℝ → V →L[ℝ] ℝ) {ζ : ℝ × ℝ} (hζ : T₀ + 1 < ζ.1) :
    ω.floerLinearizationAdjoint (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglueEndChart ψ e x u v R ∘ ψ) η' ζ =
      ω.floerLinearizationAdjoint (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x (endExtension ψ T₀ x u) v R)
        (fun z ↦ η' (z + (R, 0))) (ζ - (R, 0)) := by
  rw [ω.floerLinearizationAdjoint_congr_map_of_eventuallyEq _ _ _ η'
      (preglueEndChart_comp_eventuallyEq hψe hT₀ hxp hvp hζ)]
  -- Translate the data, which depend only on `t`, the map and the covector field by `(-R, 0)`.
  have h := ω.floerLinearizationAdjoint_comp_add_right
    (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun p ↦ H p.2)
    (preglue x (endExtension ψ T₀ x u) v R) (fun z ↦ η' (z + (R, 0))) (-R, 0) ζ
  have hR : ∀ w : ℝ × ℝ, w - (R, 0) = w + (-R, 0) := fun w ↦ by
    rw [sub_eq_add_neg, Prod.neg_mk, neg_zero]
  simp only [Prod.snd_add, add_zero, add_assoc, Prod.mk_add_mk, neg_add_cancel,
    Prod.mk_zero_zero] at h
  simpa only [hR] using h

/-! ### The change of coordinates along the pre-glued map -/

/-- Inverting `a - b J`, as for the complex derivative `a + i b` of a holomorphic chart:
`|b| ‖v‖ ≤ (1 + ‖J‖) ‖a v - b J v‖`, since `|b| ≤ √(a² + b²)`. -/
private theorem abs_mul_norm_le_mul_norm_smul_sub_smul (a b : ℝ) (J : AlmostComplexStructure V)
    (v : V) :
    |b| * ‖v‖ ≤ (1 + ‖J.toLinearMap.toContinuousLinearMap‖) * ‖a • v - b • J v‖ := by
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg a) (sq_nonneg b)) with h | hpos
  · -- A vanishing derivative leaves nothing to invert.
    have hb : b = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg a, sq_nonneg b])
    rw [hb, abs_zero, zero_mul]
    positivity
  · exact (mul_le_mul_of_nonneg_right (Real.abs_le_sqrt (by nlinarith)) (norm_nonneg v)).trans
      (J.mul_norm_le_mul_norm_smul_sub_smul (Real.sq_sqrt hpos.le).symm (Real.sqrt_pos.2 hpos) v)

/-- **The defect of the change of coordinates.** Far out on the end, beyond the height `R₁` where
`J` is the end structure `J_e(t)` and the pulled-back perturbation is `H_e(t) dt`, the formal
adjoint of the end data along `w ∘ ψ` on `η' = η (ψ ·) ∘ (a + b J)` is at most the Jacobian of `ψ`
times `‖D_w^* η‖` at `ψ(ζ)`, plus `M (1 + B)` times the Floer operator of `w ∘ ψ` times `‖η'‖`,
where `M` bounds the target derivative of `J` and `B` the structure `J` at `(ψ(ζ), w(ψ(ζ)))`. -/
private theorem norm_floerLinearizationAdjoint_covectorPullback_le (ω : SymplecticForm V)
    {He : ℝ → V → ℝ} (hHe : ContDiff ℝ 2 (uncurry He)) {Je : ℝ → V → AlmostComplexStructure V}
    {ψ : ℝ × ℝ → ℝ × ℝ} {R₁ : ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψJ : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hψ₀ : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → fderiv ℝ ψ ζ ≠ 0) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → J (ψ ζ) = Je ζ.2) {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → perturbationPullback ψ Ks Kt stdComplexLineReal ζ = 0)
    (hKt : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → perturbationPullback ψ Ks Kt stdComplexLineImag ζ = He ζ.2)
    {w : ℝ × ℝ → V} {η : ℝ × ℝ → V →L[ℝ] ℝ} {ζ : ℝ × ℝ} (hζ : R₁ < ζ.1)
    (hw : DifferentiableAt ℝ w (ψ ζ)) (hη : DifferentiableAt ℝ η (ψ ζ))
    (hJw : DifferentiableAt ℝ (fun z ↦ (J z (w z)).toLinearMap.toContinuousLinearMap) (ψ ζ))
    {M B : ℝ}
    (hM : ‖fderiv ℝ (fun y ↦ (J (ψ ζ) y).toLinearMap.toContinuousLinearMap) (w (ψ ζ))‖ ≤ M)
    (hB : ‖(J (ψ ζ) (w (ψ ζ))).toLinearMap.toContinuousLinearMap‖ ≤ B) :
    ‖ω.floerLinearizationAdjoint (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ He p.2) (w ∘ ψ)
        (covectorPullback ψ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) w η) ζ‖ ≤
      (fderiv ℝ ψ ζ).det * ‖ω.floerLinearizationAdjoint
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w η (ψ ζ)‖ +
        M * (1 + B) * ‖ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ He p.2) (w ∘ ψ) ζ‖ *
          ‖covectorPullback ψ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) w η ζ‖ := by
  rw [ω.floerLinearizationAdjoint_covectorPullback_of_chart_eq_sub hHe
      (fun ζ' _ ↦ hψ.contDiffAt) hψJ hψ₀ hJeq hKs hKt hζ hw hη hJw,
    ω.floerOperator_comp_of_chart hHe ((hψ.differentiable two_ne_zero) ζ) (hψJ ζ hζ) (hψ₀ ζ hζ)
      (hJeq ζ hζ) (hKs ζ hζ) (hKt ζ hζ) hw]
  set b := (fderiv ℝ ψ ζ stdComplexLineReal).2
  set F := ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w (ψ ζ)
  set η' := covectorPullback ψ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) w η ζ
  set dJ := fderiv ℝ (fun y ↦ (J (ψ ζ) y).toLinearMap.toContinuousLinearMap) (w (ψ ζ))
  -- `|b| ‖F‖` is controlled by the Floer operator in the chart.
  have hbF : |b| * ‖F‖ ≤ (1 + B) *
      ‖(fderiv ℝ ψ ζ stdComplexLineReal).1 • F - b • J (ψ ζ) (w (ψ ζ)) F‖ :=
    (abs_mul_norm_le_mul_norm_smul_sub_smul _ b _ F).trans (by gcongr)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans hM
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · have hdet : 0 ≤ (fderiv ℝ ψ ζ).det := by
      rw [ContinuousLinearMap.det]
      exact (hψJ ζ hζ).det_nonneg
    rw [norm_smul, Real.norm_of_nonneg hdet]
  · calc ‖b • η'.comp (dJ.flip F)‖ ≤ |b| * (‖η'‖ * (M * ‖F‖)) := by
          rw [norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ((opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) (abs_nonneg b)
          exact (dJ.flip.le_opNorm F).trans (by rw [opNorm_flip]; gcongr)
      _ = M * (|b| * ‖F‖) * ‖η'‖ := by ring
      _ ≤ M * ((1 + B) * ‖(fderiv ℝ ψ ζ stdComplexLineReal).1 • F -
          b • J (ψ ζ) (w (ψ ζ)) F‖) * ‖η'‖ := by gcongr
      _ = _ := by ring

/-- **The defect along the pre-glued map is small.** Far out on the end, at the height
`ζ.1 ≥ T₀`, if the Floer operator of the end data along `w_R ∘ ψ` is at most `ε` on the neck
`R - 1 ≤ ζ.1 ≤ R + 1` and vanishes off it, and on the neck `w_R(ψ ζ)` lies within `1` of `x(ζ.2)`,
where `M` and `B` bound the target derivative of `J_e(t)` and `J_e(t)` itself, then
`M' (1 + B') ‖F‖ ≤ M (1 + B) ε` for bounds `M'`, `B'` of the target derivative of `J` and of `J`
at the point. -/
private theorem exists_norm_fderiv_le_and_norm_le_and_mul_norm_floerOperator_le
    {H : ℝ → V → ℝ} {ψ : ℝ × ℝ → ℝ × ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : ℝ → V → AlmostComplexStructure V} {T₀ : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (ψ ζ) = Je ζ.2) {x : ℝ → V}
    (ω : SymplecticForm V) {w : ℝ × ℝ → V} {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) (hζt : ζ.2 ∈ Icc (0 : ℝ) 1)
    {M B ε R : ℝ} (hM₀ : 0 ≤ M) (hB₀ : 0 ≤ B) (hε : 0 ≤ ε)
    (hMB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, ‖y - x t‖ ≤ 1 →
      ‖fderiv ℝ (fun y' ↦ (Je t y').toLinearMap.toContinuousLinearMap) y‖ ≤ M ∧
        ‖(Je t y).toLinearMap.toContinuousLinearMap‖ ≤ B)
    (hneck : ζ.1 ∈ Icc (R - 1) (R + 1) → ‖w (ψ ζ) - x ζ.2‖ ≤ 1 ∧
      ‖ω.floerOperator
          (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ H p.2) (w ∘ ψ) ζ‖ ≤ ε)
    (hoff : ζ.1 ∉ Icc (R - 1) (R + 1) → ω.floerOperator
          (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ H p.2) (w ∘ ψ) ζ = 0) :
    ∃ M' B' : ℝ,
      ‖fderiv ℝ (fun y ↦ (J (ψ ζ) y).toLinearMap.toContinuousLinearMap) (w (ψ ζ))‖ ≤ M' ∧
      ‖(J (ψ ζ) (w (ψ ζ))).toLinearMap.toContinuousLinearMap‖ ≤ B' ∧
      M' * (1 + B') * ‖ω.floerOperator
          (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ H p.2) (w ∘ ψ) ζ‖ ≤ M * (1 + B) * ε := by
  by_cases hN : ζ.1 ∈ Icc (R - 1) (R + 1)
  · obtain ⟨hwx, hF⟩ := hneck hN
    obtain ⟨hM, hB⟩ := hMB ζ.2 hζt _ hwx
    rw [hJeq ζ hζ]
    exact ⟨M, B, hM, hB, by gcongr⟩
  · refine ⟨_, _, le_rfl, le_rfl, ?_⟩
    rw [hoff hN, norm_zero, mul_zero]
    positivity

/-- **The pointwise comparison.** Beyond the height `T₀ + 1`, for `T₀ > R₁` with `T₀ ≥ 0`, the
formal adjoint along the pre-glued cylinder of the extension, on the translate of
`η' = η (ψ ·) ∘ (a + b J)` by `R`, is at most the Jacobian of `ψ` times `‖D^*_{w_R} η‖` at the
corresponding point of the surface, plus `δ ‖η'‖`, when `δ` bounds the defect term of the change of
coordinates. -/
private theorem norm_floerLinearizationAdjoint_preglue_endExtension_le (ω : SymplecticForm V)
    {He : ℝ → V → ℝ} (hHe : ContDiff ℝ 2 (uncurry He)) {Je : ℝ → V → AlmostComplexStructure V}
    {ψ e : ℝ × ℝ → ℝ × ℝ} (hψe : IsEndChart ψ e) {R₁ T₀ : ℝ} (hR₁T₀ : R₁ < T₀) (hT₀ : 0 ≤ T₀)
    (hψ : ContDiff ℝ 2 ψ)
    (hψJ : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hψ₀ : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → fderiv ℝ ψ ζ ≠ 0) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (ψ ζ, y))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → J (ψ ζ) = Je ζ.2) {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → perturbationPullback ψ Ks Kt stdComplexLineReal ζ = 0)
    (hKt : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → perturbationPullback ψ Ks Kt stdComplexLineImag ζ = He ζ.2)
    {x : ℝ → V} {u v : ℝ × ℝ → V} (hxp : Periodic x 1)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {R : ℝ}
    (hwC : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ContDiffAt ℝ 2 (preglueEndChart ψ e x u v R) (ψ ζ))
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 2 η) {z : ℝ × ℝ} (hz : T₀ + 1 < z.1 + R) {δ : ℝ}
    (hdef : ∃ M B : ℝ, ‖fderiv ℝ
      (fun y ↦ (J (ψ (z + (R, 0))) y).toLinearMap.toContinuousLinearMap)
      (preglueEndChart ψ e x u v R (ψ (z + (R, 0))))‖ ≤ M ∧
      ‖(J (ψ (z + (R, 0)))
        (preglueEndChart ψ e x u v R (ψ (z + (R, 0))))).toLinearMap.toContinuousLinearMap‖ ≤ B ∧
      M * (1 + B) * ‖ω.floerOperator
        (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ He p.2) (preglueEndChart ψ e x u v R ∘ ψ) (z + (R, 0))‖ ≤ δ) :
    ‖ω.floerLinearizationAdjoint (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ He p.2) (preglue x (endExtension ψ T₀ x u) v R)
        (fun z ↦ covectorPullback ψ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (preglueEndChart ψ e x u v R) η (z + (R, 0))) z‖ ≤
      (fderiv ℝ ψ (z + (R, 0))).det * ‖ω.floerLinearizationAdjoint
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEndChart ψ e x u v R) η (ψ (z + (R, 0)))‖ +
        δ * ‖covectorPullback ψ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (preglueEndChart ψ e x u v R) η (z + (R, 0))‖ := by
  have hzR : T₀ + 1 < (z + (R, 0)).1 := by simpa using hz
  have h := ω.floerLinearizationAdjoint_preglueEndChart_comp hψe (H := He) (Je := Je) (u := u)
    (R := R) hT₀ hxp hvp
    (covectorPullback ψ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (preglueEndChart ψ e x u v R) η) hzR
  rw [add_sub_cancel_right] at h
  rw [← h]
  obtain ⟨M, B, hM, hB, hδ⟩ := hdef
  have hR₁z : R₁ < (z + (R, 0)).1 := by linarith
  have hw := (hwC (z + (R, 0)) (by linarith)).differentiableAt two_ne_zero
  refine (norm_floerLinearizationAdjoint_covectorPullback_le ω hHe hψ hψJ hψ₀ hJeq hKs hKt hR₁z hw
    (hη.differentiable two_ne_zero _) (((hJ _ hR₁z _).differentiableAt one_ne_zero).comp
      (f := fun z ↦ (z, preglueEndChart ψ e x u v R z)) _ (differentiableAt_id.prodMk hw)) hM
    hB).trans ?_
  gcongr

/-! ### The estimate at one gluing parameter -/

omit [FiniteDimensional ℝ V] in
/-- **Absorbing the defect and a Jacobian factor.** Let `ξ` be `C¹`, with energy `W` over the band
`[a, b - L] × [0, 1]` at most `4 C ∫ ‖D‖²` there, where pointwise
`‖D z‖ ≤ det dψ (z + (L, 0)) ‖D' (ψ (z + (L, 0)))‖ + δ ‖ξ z‖` for a continuous `D'`, and
`32 C δ² ≤ 1`. If `a + L > R₁`, beyond which `ψ` is holomorphic and injective on strips of width
one and `det dψ ≤ w ∘ ψ`, then `W ≤ 16 C ∫ w ‖D'‖²`: the change of variables along `ψ` absorbs one
factor of the Jacobian and `w` bounds the other. -/
private theorem setIntegral_sobolev_le_of_norm_le_det_mul_add {F F' : Type*}
    [NormedAddCommGroup F] [NormedAddCommGroup F'] {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : ContDiff ℝ 1 ψ)
    {R₁ : ℝ}
    (hψJ : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hψinj : InjOn ψ (Ioi R₁ ×ˢ Ioo 0 1)) {w : ℝ × ℝ → ℝ} (hw₀ : ∀ z, 0 ≤ w z)
    (hw : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → (fderiv ℝ ψ ζ).det ≤ w (ψ ζ))
    {ξ : ℝ × ℝ → V →L[ℝ] ℝ} (hξ : ContDiff ℝ 1 ξ) {D : ℝ × ℝ → F} (hD : Continuous D)
    {D' : ℝ × ℝ → F'} (hD' : Continuous D') (hD'i : Integrable fun z ↦ w z * ‖D' z‖ ^ 2)
    {L a b C δ : ℝ} (haL : R₁ < a + L) (hC : 0 ≤ C) (hCδ : 32 * C * δ ^ 2 ≤ 1)
    (hpt : ∀ z ∈ Icc a (b - L) ×ˢ Icc (0 : ℝ) 1, ‖D z‖ ≤
      (fderiv ℝ ψ (z + (L, 0))).det * ‖D' (ψ (z + (L, 0)))‖ + δ * ‖ξ z‖)
    (hest : ∫ z in Icc a (b - L) ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 +
        ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 + ‖ξ z‖ ^ 2) ≤
      4 * C * ∫ z in Icc a (b - L) ×ˢ Icc (0 : ℝ) 1, ‖D z‖ ^ 2) :
    ∫ z in Icc a (b - L) ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 +
        ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 + ‖ξ z‖ ^ 2) ≤
      16 * C * ∫ z, w z * ‖D' z‖ ^ 2 := by
  have hdetc : Continuous fun ζ ↦ (fderiv ℝ ψ ζ).det :=
    ContinuousLinearMap.continuous_det.comp (hψ.continuous_fderiv one_ne_zero)
  have hdet (ζ : ℝ × ℝ) (hζ : R₁ < ζ.1) : 0 ≤ (fderiv ℝ ψ ζ).det := by
    rw [ContinuousLinearMap.det]
    exact (hψJ ζ hζ).det_nonneg
  -- One factor of the Jacobian is absorbed by the change of variables along `ψ`.
  have hPX : ∫ z in Icc a (b - L) ×ˢ Icc (0 : ℝ) 1,
      ((fderiv ℝ ψ (z + (L, 0))).det * ‖D' (ψ (z + (L, 0)))‖) ^ 2 ≤
      ∫ z, w z * ‖D' z‖ ^ 2 := by
    have hshift := setIntegral_Icc_add_prod_eq (fun ζ ↦
      ((fderiv ℝ ψ ζ).det * ‖D' (ψ ζ)‖) ^ 2) a (b - L) L (Icc 0 1)
    rw [sub_add_cancel] at hshift
    rw [← hshift]
    have hs : MeasurableSet (Ioo (a + L) b ×ˢ Ioo (0 : ℝ) 1) :=
      measurableSet_Ioo.prod measurableSet_Ioo
    have hpos {ζ : ℝ × ℝ} (hζ : ζ ∈ Ioo (a + L) b ×ˢ Ioo (0 : ℝ) 1) : R₁ < ζ.1 :=
      haL.trans hζ.1.1
    -- The boundary of the band is negligible.
    rw [setIntegral_congr_set (s := Icc (a + L) b ×ˢ Icc (0 : ℝ) 1)
      (t := Ioo (a + L) b ×ˢ Ioo (0 : ℝ) 1) (by
        rw [Measure.volume_eq_prod]
        exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc.symm Ioo_ae_eq_Icc.symm)]
    refine (setIntegral_mono_on ?_ ?_ hs fun ζ hζ ↦ ?_).trans
      (setIntegral_det_mul_comp_le_integral hs
        (hψinj.mono (prod_mono (fun s hs ↦ haL.trans hs.1) subset_rfl))
        (fun ζ _ ↦ (hψ.differentiable one_ne_zero) ζ) (fun ζ hζ ↦ hdet ζ (hpos hζ))
        (fun z ↦ mul_nonneg (hw₀ z) (sq_nonneg _)) hD'i)
    · exact (Continuous.integrableOn_Icc_prod_Icc (by fun_prop)).mono_set
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    · exact (integrableOn_image_iff_of_eq_abs_det_smul hs
        (hψinj.mono (prod_mono (fun s hs ↦ haL.trans hs.1) subset_rfl))
        (fun ζ _ ↦ (hψ.differentiable one_ne_zero) ζ)
        fun ζ hζ ↦ by rw [abs_of_nonneg (hdet ζ (hpos hζ)), smul_eq_mul]).1 hD'i.integrableOn
    · -- `(det dψ ‖D' ∘ ψ‖)² ≤ det dψ · w (ψ) ‖D' ∘ ψ‖²`.
      have h := hdet ζ (hpos hζ)
      rw [mul_pow, sq ((fderiv ℝ ψ ζ).det), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hw ζ (hpos hζ))
        (sq_nonneg _)) h
  -- Absorb the `δ ‖ξ‖` part of the defect into the energy, reading `‖D‖` as a real function.
  have h := Floer.setIntegral_sobolev_le_of_norm_le_add (C := 4 * C) (ε := |δ|) hξ
    ((hdetc.comp (continuous_id.add continuous_const)).mul
      (hD'.comp (hψ.continuous.comp (continuous_id.add continuous_const))).norm) hD.norm
    (by positivity) (by rw [sq_abs]; linarith) (by simpa only [norm_norm] using hest)
    fun z hz ↦ by
      rw [norm_norm]
      refine (hpt z hz).trans (add_le_add (Real.le_norm_self _) ?_)
      exact mul_le_mul (le_abs_self δ) (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _)
        (abs_nonneg δ)
  simp only [Real.norm_eq_abs, sq_abs] at h
  refine h.trans ?_
  calc 4 * (4 * C) * _ ≤ 4 * (4 * C) * ∫ z, w z * ‖D' z‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hPX (by positivity)
    _ = _ := by ring

/-- **The translated form.** For a `C²` covector field `η` with `η ∘ ψ` vanishing outside the band
`(R / 2, b) × ℝ`, for `R / 2 > T₀`, the form `η' = η (ψ ·) ∘ (a + b J)` read along the pre-glued
map, translated by `R`, is `C²`, of period one in `t` and vanishes outside the strip
`(-R / 2, b - R) × ℝ`, and its energy over `[-R / 2, b - R] × [0, 1]` is the energy of `η'` over
the half-cylinder. -/
private theorem exists_covectorPullback_preglueEndChart_comp_add {ψ e : ℝ × ℝ → ℝ × ℝ}
    (hψe : IsEndChart ψ e) (hψ : ContDiff ℝ 3 ψ) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : ℝ → V → AlmostComplexStructure V} {T₀ R : ℝ}
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (ψ ζ) = Je ζ.2) {x : ℝ → V} {u v : ℝ × ℝ → V}
    (hwC : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ContDiffAt ℝ 2 (preglueEndChart ψ e x u v R) (ψ ζ))
    (hR : T₀ < R / 2) (hR₀ : 0 < R) {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 2 η) {b : ℝ}
    (hvan : ∀ s t, s ∉ Ioo (R / 2) b → η (ψ (s, t)) = 0) :
    ContDiff ℝ 2 (fun z ↦ covectorPullback ψ
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (preglueEndChart ψ e x u v R) η
          (z + (R, 0))) ∧
      (∀ s t, covectorPullback ψ
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (preglueEndChart ψ e x u v R) η
          ((s, t + 1) + (R, 0)) = covectorPullback ψ
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (preglueEndChart ψ e x u v R) η
          ((s, t) + (R, 0))) ∧
      (∀ s t, s ∉ Ioo (-(R / 2)) (b - R) → covectorPullback ψ
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (preglueEndChart ψ e x u v R) η
          ((s, t) + (R, 0)) = 0) ∧
      ∫ ζ in Ioi 0 ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback ψ
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (preglueEndChart ψ e x u v R)
          η) ζ =
        ∫ z in Icc (-(R / 2)) (b - R) ×ˢ Icc (0 : ℝ) 1,
          (‖fderiv ℝ (fun z ↦ covectorPullback ψ
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (preglueEndChart ψ e x u v R)
              η (z + (R, 0))) z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ (fun z ↦ covectorPullback ψ
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (preglueEndChart ψ e x u v R)
              η (z + (R, 0))) z stdComplexLineImag‖ ^ 2 +
            ‖covectorPullback ψ
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (preglueEndChart ψ e x u v R)
              η (z + (R, 0))‖ ^ 2) := by
  have hvan' : ∀ s t, s ∉ Ioo (R / 2) b → covectorPullback ψ
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (preglueEndChart ψ e x u v R) η
        (s, t) = 0 := fun s t hs ↦
    covectorPullback_eq_zero_of_apply_eq_zero _ _ _ (hvan s t hs)
  refine ⟨(contDiff_covectorPullback_of_chart hJe (fun ζ _ ↦ hψ.contDiffAt)
    (fun ζ hζ ↦ hJeq ζ hζ.le) (fun ζ hζ ↦ hwC ζ hζ.le) hη hR hvan).comp
    (contDiff_id.add contDiff_const), fun s t ↦ ?_, fun s t hs ↦ ?_, ?_⟩
  · simpa only [Prod.mk_add_mk, add_zero] using covectorPullback_add_snd_of_periodic_snd
      hψe.chart_add_one _ (preglueEndChart ψ e x u v R) η (s + R) t
  · simp only [Prod.mk_add_mk, add_zero]
    exact hvan' _ _ fun h ↦ hs ⟨by linarith [h.1], by linarith [h.2]⟩
  · rw [← show R / 2 - R = -(R / 2) by ring]
    exact setIntegral_sobolevDensity_eq_setIntegral_comp_add (half_pos hR₀) hvan'

/-- **The estimate at one gluing parameter.** Let `T₀ > R₁` with `T₀ ≥ 0` be a height beyond which
`u` is `C²`, and let `R` be a gluing parameter with `R / 2 > T₀ + 1`. Suppose that the formal
adjoint along the pre-glued cylinder of the extension of `u ∘ ψ` satisfies the injectivity estimate
with the constant `4 C` on the far side `s > -R / 2` of the neck, and that the defect term of the
change of coordinates is at most `δ ‖η'‖` beyond `R / 2`, with `32 C δ² ≤ 1`. Then every `C²`
covector field `η` with `η ∘ ψ` vanishing outside a band `(R / 2, b) × ℝ`, whose formal adjoint
along `w_R` is continuous and `w`-square integrable, satisfies the end estimate along `w_R` with the
constant `16 C`. -/
private theorem setIntegral_covectorPullback_le_of_preglueEndChart (ω : SymplecticForm V)
    {He : ℝ → V → ℝ} (hHe : ContDiff ℝ 2 (uncurry He)) {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {ψ e : ℝ × ℝ → ℝ × ℝ} (hψe : IsEndChart ψ e) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {R₁ T₀ : ℝ}
    (hR₁T₀ : R₁ < T₀) (hT₀ : 0 ≤ T₀)
    (hψJ : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hψ₀ : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → fderiv ℝ ψ ζ ≠ 0)
    (hψdet : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → 0 < (fderiv ℝ ψ ζ).det) (hψinj : InjOn ψ (Ioi R₁ ×ˢ Ioo 0 1))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (ψ ζ, y))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → J (ψ ζ) = Je ζ.2) {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → perturbationPullback ψ Ks Kt stdComplexLineReal ζ = 0)
    (hKt : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → perturbationPullback ψ Ks Kt stdComplexLineImag ζ = He ζ.2)
    {x : ℝ → V} (hx : ContDiff ℝ 2 x) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ContDiffAt ℝ 2 u (ψ ζ))
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    {w : ℝ × ℝ → ℝ} (hw₀ : ∀ z, 0 ≤ w z)
    (hw : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → (fderiv ℝ ψ ζ).det ≤ w (ψ ζ))
    {R C δ : ℝ} (hR : 2 * (T₀ + 1) < R) (hC : 0 ≤ C) (hCδ : 32 * C * δ ^ 2 ≤ 1)
    (hhalf : ∀ ⦃ξ : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ ⦃a b : ℝ⦄, -(R / 2) ≤ a → a ≤ b → (∀ s t, s ∉ Ioo a b → ξ (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 + ‖ξ z‖ ^ 2) ≤
          4 * C * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ He p.2) (preglue x (endExtension ψ T₀ x u) v R) ξ z‖ ^ 2)
    (hdef : ∀ ζ : ℝ × ℝ, R / 2 ≤ ζ.1 → ζ.2 ∈ Icc (0 : ℝ) 1 → ∃ M B : ℝ,
      ‖fderiv ℝ (fun y ↦ (J (ψ ζ) y).toLinearMap.toContinuousLinearMap)
        (preglueEndChart ψ e x u v R (ψ ζ))‖ ≤ M ∧
      ‖(J (ψ ζ) (preglueEndChart ψ e x u v R (ψ ζ))).toLinearMap.toContinuousLinearMap‖ ≤ B ∧
      M * (1 + B) * ‖ω.floerOperator
          (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ He p.2) (preglueEndChart ψ e x u v R ∘ ψ) ζ‖ ≤ δ)
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 2 η) {b : ℝ}
    (hvan : ∀ s t, s ∉ Ioo (R / 2) b → η (ψ (s, t)) = 0)
    (hD : Continuous (ω.floerLinearizationAdjoint
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (preglueEndChart ψ e x u v R) η))
    (hDi : Integrable fun z ↦ w z * ‖ω.floerLinearizationAdjoint
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (preglueEndChart ψ e x u v R)
        η z‖ ^ 2) :
    ∫ ζ in Ioi 0 ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback ψ
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (preglueEndChart ψ e x u v R) η)
        ζ ≤
      16 * C * ∫ z, w z * ‖ω.floerLinearizationAdjoint
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEndChart ψ e x u v R) η z‖ ^ 2 := by
  have hψ3 : ContDiff ℝ 3 ψ := hψ.of_le (by simp)
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by simp)
  -- Regularity of the pre-glued map far out on the end.
  have hdet (ζ : ℝ × ℝ) (hζ : T₀ ≤ ζ.1) : (fderiv ℝ ψ ζ).det ≠ 0 :=
    (hψdet ζ (hR₁T₀.trans_le hζ)).ne'
  have hwC (ζ : ℝ × ℝ) (hζ : T₀ ≤ ζ.1) :
      ContDiffAt ℝ 2 (preglueEndChart ψ e x u v R) (ψ ζ) :=
    contDiffAt_preglueEndChart hψe hψ.contDiffAt (hdet ζ hζ) hx hxp
      ((hu ζ hζ).comp ζ hψ2.contDiffAt) hv.contDiffAt hvp (by linarith)
  -- Enlarging the band if necessary, `η ∘ ψ` vanishes outside `(R / 2, b') × ℝ` with `R / 2 ≤ b'`.
  set b' := max b (R / 2)
  have hvan' (s t : ℝ) (hs : s ∉ Ioo (R / 2) b') : η (ψ (s, t)) = 0 :=
    hvan s t fun h ↦ hs ⟨h.1, h.2.trans_le (le_max_left _ _)⟩
  -- The form `η'` read in the end chart, translated by `R`, lives on the far side of the neck.
  obtain ⟨hξ, hξper, hξ₀, hW⟩ :=
    exists_covectorPullback_preglueEndChart_comp_add hψe hψ3 hJe
      (fun ζ hζ ↦ hJeq ζ (hR₁T₀.trans_le hζ)) hwC (by linarith) (by linarith) hη hvan'
  rw [hW]
  set ξ : ℝ × ℝ → V →L[ℝ] ℝ := fun z ↦ covectorPullback ψ
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (preglueEndChart ψ e x u v R) η
      (z + (R, 0))
  -- The adjoint along the pre-glued cylinder is continuous.
  have hJe' : ContDiff ℝ 1 (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) :=
    hJe.of_le one_le_two
  have hmD : Continuous (ω.floerLinearizationAdjoint
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ He p.2) (preglue x (endExtension ψ T₀ x u) v R) ξ) :=
    continuous_floerLinearizationAdjoint
      (fun _ ↦ hJe'.uncurry_comp_snd.contDiffAt) (fun _ ↦ contDiffAt_const)
      (fun _ ↦ hHe.uncurry_comp_snd.contDiffAt)
      ((contDiff_preglue hx (contDiff_endExtension hψ2 hx hu) hv).of_le one_le_two)
      (hξ.of_le one_le_two)
  -- Pointwise, the adjoint along the pre-glued cylinder is controlled by `D^*_{w_R} η` at the
  -- corresponding point and `δ ‖ξ‖`.
  refine setIntegral_sobolev_le_of_norm_le_det_mul_add (hψ.of_le (by simp)) hψJ hψinj hw₀ hw
    (hξ.of_le one_le_two) hmD hD hDi (by linarith) hC hCδ
    (fun z ⟨⟨hz₁, _⟩, hz₂⟩ ↦ norm_floerLinearizationAdjoint_preglue_endExtension_le ω hHe hψe
      hR₁T₀ hT₀ hψ2 hψJ hψ₀ hJ hJeq hKs hKt hxp hvp hwC hη (by linarith)
      (hdef (z + (R, 0)) (by simp only [Prod.fst_add]; linarith) (by simpa using hz₂)))
    (hhalf hξ hξper le_rfl (by linarith [le_max_right b (R / 2)]) hξ₀)

/-! ### The defect along the pre-glued map -/

omit [FiniteDimensional ℝ V] in
/-- **The pre-glued map on the neck.** If the extension of `u ∘ ψ` is within `1 / 2` of `x`
beyond the height `S₁` and `v` within `1 / 2` of `x` below `S₂`, uniformly in `t ∈ [0, 1]`, then
on the neck `R - 1 ≤ ζ.1 ≤ R + 1` of a gluing parameter `R` with `S₁ ≤ R - 1` and `1 - R ≤ S₂`, the
pre-glued map lies within `1` of `x` beyond the height `T₀ + 1`, for `T₀ ≥ 0`. -/
private theorem norm_preglueEndChart_chart_sub_le {ψ e : ℝ × ℝ → ℝ × ℝ} (hψe : IsEndChart ψ e)
    {T₀ R S₁ S₂ : ℝ} (hT₀ : 0 ≤ T₀) {x : ℝ → V} {u v : ℝ × ℝ → V} (hxp : Periodic x 1)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hS₁ : ∀ s ≥ S₁, ∀ t ∈ Icc (0 : ℝ) 1, dist (x t) (endExtension ψ T₀ x u (s, t)) < 1 / 2)
    (hS₂ : ∀ s ≤ S₂, ∀ t ∈ Icc (0 : ℝ) 1, dist (x t) (v (s, t)) < 1 / 2)
    (hRS₁ : S₁ + 1 ≤ R) (hRS₂ : 1 - S₂ ≤ R) {ζ : ℝ × ℝ} (hζ : T₀ + 1 ≤ ζ.1)
    (hN : ζ.1 ∈ Icc (R - 1) (R + 1)) (hζt : ζ.2 ∈ Icc (0 : ℝ) 1) :
    ‖preglueEndChart ψ e x u v R (ψ ζ) - x ζ.2‖ ≤ 1 := by
  rw [preglueEndChart_chart_eq hψe hT₀ hxp hvp hζ]
  have h := norm_preglue_sub_le (x := x) (u := endExtension ψ T₀ x u) (v := v) (R := R)
    (z := ζ - (R, 0))
  have e : ζ - (R, 0) - (R, 0) = (ζ.1 - R - R, ζ.2) := by ext <;> simp
  simp only [Prod.snd_sub, sub_zero, sub_add_cancel, e] at h
  have h₁ := hS₁ ζ.1 (by linarith [hN.1]) ζ.2 hζt
  have h₂ := hS₂ (ζ.1 - R - R) (by linarith [hN.2]) ζ.2 hζt
  rw [dist_comm, dist_eq_norm] at h₁ h₂
  linarith

/-- **The pre-gluing error vanishes off the neck.** For `R ≥ 1`, beyond the height `T₀` where
`u ∘ ψ` solves the Floer equation of the end data, the Floer operator of the end data along the
pre-glued map read in `ψ` vanishes off the neck `R - 1 ≤ ζ.1 ≤ R + 1`. -/
private theorem floerOperator_preglueEndChart_comp_eq_zero (ω : SymplecticForm V)
    {ψ e : ℝ × ℝ → ℝ × ℝ} (hψe : IsEndChart ψ e) {H : ℝ → V → ℝ}
    {Je : ℝ → V → AlmostComplexStructure V} {T₀ R : ℝ} (hR : 1 ≤ R) {x : ℝ → V}
    {u v : ℝ × ℝ → V} (hxp : Periodic x 1) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (huF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ω.floerOperator
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ H p.2) (u ∘ ψ) ζ = 0)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) (hN : ζ.1 ∉ Icc (R - 1) (R + 1)) :
    ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglueEndChart ψ e x u v R ∘ ψ) ζ = 0 := by
  -- In the chart the pre-glued map is the translated pre-glued cylinder.
  have h : ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglueEndChart ψ e x u v R ∘ ψ) ζ =
      ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x (u ∘ ψ) v R) (ζ - (R, 0)) := by
    rw [preglueEndChart_comp_chart hψe hxp hvp hR]
    exact ω.floerOperator_comp_sub (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) H _ R ζ
  have e : (ζ - (R, 0)).1 = ζ.1 - R := by simp
  rw [h]
  refine ω.floerOperator_preglue_eq_zero (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap)
    H x R (fun _ ↦ ?_) (fun _ ↦ hvF _) fun h ↦ ?_
  · rw [sub_add_cancel]
    exact huF ζ hζ
  · rw [e] at h
    exact hN ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **The defect along the pre-glued map tends to zero.** Under the hypotheses of the end
estimate, beyond the height `T₀ ≥ 0`, there is `δ R → 0` such that for all large `R`, at every
point `ζ` of the end chart with `ζ.1 ≥ R / 2` and `ζ.2 ∈ [0, 1]`, the defect term of the change of
coordinates along the pre-glued map is controlled by `δ R`. -/
private theorem exists_tendsto_eventually_forall_exists_mul_norm_floerOperator_le
    (ω : SymplecticForm V) {He : ℝ → V → ℝ} (hHe : ContDiff ℝ 2 (uncurry He))
    {ψ e : ℝ × ℝ → ℝ × ℝ} (hψe : IsEndChart ψ e) (hψ : ContDiff ℝ 1 ψ)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : ℝ → V → AlmostComplexStructure V} {T₀ : ℝ} (hT₀ : 0 ≤ T₀)
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (ψ ζ) = Je ζ.2) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (He t) (x t)) t)
    (hx₂ : ContDiff ℝ 2 x) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ContDiffAt ℝ 2 u (ψ ζ))
    (huF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ω.floerOperator
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ He p.2) (u ∘ ψ) ζ = 0)
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ He p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ ψ) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ ψ) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (He t) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (He t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hux' : TendstoUniformlyOn (fun s t ↦ endExtension ψ T₀ x u (s, t)) x atTop (Icc 0 1))
    (hvx' : TendstoUniformlyOn (fun s t ↦ v (s, t)) x atBot (Icc 0 1)) :
    ∃ δ : ℝ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ R in atTop, ∀ ζ : ℝ × ℝ, R / 2 ≤ ζ.1 →
      ζ.2 ∈ Icc (0 : ℝ) 1 → ∃ M B : ℝ,
      ‖fderiv ℝ (fun y ↦ (J (ψ ζ) y).toLinearMap.toContinuousLinearMap)
        (preglueEndChart ψ e x u v R (ψ ζ))‖ ≤ M ∧
      ‖(J (ψ ζ) (preglueEndChart ψ e x u v R (ψ ζ))).toLinearMap.toContinuousLinearMap‖ ≤ B ∧
      M * (1 + B) * ‖ω.floerOperator
          (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ He p.2) (preglueEndChart ψ e x u v R ∘ ψ) ζ‖ ≤ δ R := by
  -- The Floer operator of the pre-glued map in the chart is exponentially small.
  obtain ⟨CF, hCF⟩ := ω.exists_eventually_norm_floerOperator_preglueEndChart_comp_le hψe
    (J := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) (H := He) (T := T₀) hHe
    hJe.continuous hx hxp hκ ((eventually_ge_atTop T₀).mono fun s hs t _ ↦
      ((hu (s, t) hs).differentiableAt two_ne_zero).comp _ ((hψ.differentiable one_ne_zero) _))
    hux hdux (fun z hz ↦ huF z (le_of_lt hz.1))
    (.of_forall fun _ _ _ ↦ (hv.differentiable two_ne_zero) _) hvx hdvx hvp fun z _ ↦ hvF z
  -- Bounds for `J_e(t)` and its target derivative near the orbit, and the neck closeness.
  obtain ⟨M, B, hM₀, hB₀, hMB⟩ :=
    (hJe.of_le one_le_two).exists_forall_norm_fderiv_le_and_norm_le isCompact_Icc hx₂.continuous 1
  obtain ⟨S₁, hS₁⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hux' (1 / 2) one_half_pos)
  obtain ⟨S₂, hS₂⟩ := eventually_atBot.1 (Metric.tendstoUniformlyOn_iff.1 hvx' (1 / 2) one_half_pos)
  refine ⟨fun R ↦ M * (1 + B) * (max CF 0 * Real.exp (-(κ * R))), by
    simpa using (Real.tendsto_const_mul_exp_neg_mul_atTop (max CF 0) hκ).const_mul (M * (1 + B)),
    ?_⟩
  filter_upwards [hCF, eventually_gt_atTop (2 * (T₀ + 1)), eventually_ge_atTop (S₁ + 1),
    eventually_ge_atTop (1 - S₂)] with R hCFR hR hRS₁ hRS₂ ζ hζ hζt
  have hT₀ζ : T₀ < ζ.1 := by linarith
  refine exists_norm_fderiv_le_and_norm_le_and_mul_norm_floerOperator_le (R := R) hJeq ω hT₀ζ.le
    hζt hM₀ hB₀ (by positivity) hMB (fun hN ↦ ⟨norm_preglueEndChart_chart_sub_le hψe hT₀ hxp
      hvp hS₁ hS₂ hRS₁ hRS₂ (by linarith) hN hζt,
      (hCFR ζ ⟨hT₀ζ, hζt⟩).trans (by gcongr; exact le_max_left _ _)⟩)
    (floerOperator_preglueEndChart_comp_eq_zero ω hψe (by linarith) hxp hvp huF hvF hT₀ζ.le)

/-! ### The end estimate along the pre-glued map -/

/-- **The end estimate of the formal adjoint along a map pre-glued at a holomorphic end.** Let `H_e`
be a jointly `C²` Hamiltonian and `J_e(t)` a `C²` family of almost complex structures, the
cylindrical data of an end read in its chart `ψ`: a smooth end chart with end coordinates `e`,
holomorphic with positive Jacobian and injective on `(R₁, ∞) × (0, 1)`. Let `(J, K_s, K_t)` be Floer
data, with `J` `C¹` beyond `R₁`, whose structures are `J_e(t)` and whose pulled-back perturbation
`ψ^*K` is `H_e(t) dt` beyond `R₁`. Let `x` be a one-periodic orbit of `H_e`, let `u` be `C²` and
solve the Floer equation beyond `R₁`, and let `v` be a `C²` Floer cylinder for `J_e(t)` and
`H_e(t) dt`, of period one in `t`. Suppose that `u ∘ ψ` converges to `x` in `C¹` at the exponential
rate `κ > 0` as `s → ∞`, and `v` as `s → -∞`, and that the formal adjoint `D^*_v` satisfies the
injectivity estimate `‖η‖²_{W^{1,2}} ≤ Cv ‖D^*_v η‖²_{L²}` on `C²` covector fields of period one in
`t` vanishing outside a strip. Let `w ≥ 0` be a continuous weight with `det dψ ≤ w ∘ ψ` beyond `R₁`.
Then for every large gluing parameter `R`, every `C²` covector field `η` of compact support with
`η ∘ ψ` vanishing outside a band `(R / 2, b) × ℝ`, whose formal adjoint `D^*_{w_R} η` along the
pre-glued map `w_R = preglueEndChart ψ e x u v R` is continuous, satisfies

`∫_{(0, ∞) × [0, 1]} (‖∂s η'‖² + ‖∂t η'‖² + ‖η'‖²) ≤ 16 Cv ∫ w ‖D^*_{w_R} η‖²`

for the formal adjoint of the linearized Floer operator of the data `(J, K_s, K_t)`, where
`η' = η (ψ ·) ∘ (a + b J)` is `η` read in the end chart as a `(0, 1)`-form
(`TauCeti.Floer.covectorPullback`). The constant does not depend on `R`. -/
theorem
eventually_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_preglueEndChart
    (ω : SymplecticForm V) {He : ℝ → V → ℝ} (hHe : ContDiff ℝ 2 (uncurry He))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {ψ e : ℝ × ℝ → ℝ × ℝ} (hψe : IsEndChart ψ e) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {R₁ : ℝ}
    (hψJ : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hψdet : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → 0 < (fderiv ℝ ψ ζ).det)
    (hψinj : InjOn ψ (Ioi R₁ ×ˢ Ioo 0 1))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (ψ ζ, y))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → J (ψ ζ) = Je ζ.2) {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → perturbationPullback ψ Ks Kt stdComplexLineReal ζ = 0)
    (hKt : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → perturbationPullback ψ Ks Kt stdComplexLineImag ζ = He ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (He t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → ContDiffAt ℝ 2 u (ψ ζ))
    (hF : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (ψ ζ) (u (ψ ζ))) (ω.perturbedFDeriv Ks Kt u (ψ ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ He p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ ψ) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ ψ) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (He t) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (He t) (x t))‖ ≤ C * Real.exp (κ * s))
    {Cv : ℝ} (hCv : 0 ≤ Cv)
    (hestv : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          Cv * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ He p.2) v η z‖ ^ 2)
    {w : ℝ × ℝ → ℝ} (hwc : Continuous w) (hw₀ : ∀ z, 0 ≤ w z)
    (hw : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → (fderiv ℝ ψ ζ).det ≤ w (ψ ζ)) :
    ∀ᶠ R in atTop, ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      ∀ ⦃b : ℝ⦄, (∀ s t, s ∉ Ioo (R / 2) b → η (ψ (s, t)) = 0) →
      Continuous (ω.floerLinearizationAdjoint
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEndChart ψ e x u v R) η) →
      ∫ ζ in Ioi 0 ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback ψ
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (preglueEndChart ψ e x u v R)
          η) ζ ≤
        16 * Cv * ∫ z, w z * ‖ω.floerLinearizationAdjoint
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEndChart ψ e x u v R) η z‖ ^ 2 := by
  -- Work beyond the height `T₀ = max R₁ 0 + 1`.
  set T₀ := max R₁ 0 + 1
  have hR₁T₀ : R₁ < T₀ := by linarith [le_max_left R₁ 0]
  have hT₀ : 0 ≤ T₀ := by linarith [le_max_right R₁ 0]
  have hR₁ (ζ : ℝ × ℝ) (h : T₀ ≤ ζ.1) : R₁ < ζ.1 := hR₁T₀.trans_le h
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by simp)
  have hψ₀ (ζ : ℝ × ℝ) (hζ : R₁ < ζ.1) : fderiv ℝ ψ ζ ≠ 0 := fun h ↦ by
    simpa [h, ContinuousLinearMap.det, Module.finrank_prod] using hψdet ζ hζ
  have hx₂ : ContDiff ℝ 2 x :=
    (ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1) (hHe.of_le (by norm_num)) hx).of_le
      (by norm_num)
  -- Beyond `R₁` the reading `u ∘ ψ` solves the Floer equation of the end data.
  have huF (ζ : ℝ × ℝ) (hζ : T₀ ≤ ζ.1) : ω.floerOperator
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ He p.2) (u ∘ ψ) ζ = 0 := by
    rw [ω.floerOperator_comp_of_chart hHe ((hψ2.differentiable two_ne_zero) ζ)
      (hψJ ζ (hR₁ ζ hζ)) (hψ₀ ζ (hR₁ ζ hζ)) (hJeq ζ (hR₁ ζ hζ)) (hKs ζ (hR₁ ζ hζ))
      (hKt ζ (hR₁ ζ hζ)) ((hu ζ (hR₁ ζ hζ)).differentiableAt two_ne_zero),
      (floerOperator_eq_zero_iff ω J Ks Kt u (ψ ζ)).2 (hF ζ (hR₁ ζ hζ)), map_zero, smul_zero,
      smul_zero, sub_zero]
  -- The convergence of the extension of `u ∘ ψ`, and of `v`, uniformly in `t ∈ [0, 1]`.
  have hκe : Tendsto (fun s ↦ C * Real.exp (κ * s)) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hκ)).const_mul C
  obtain ⟨hux_ext, hdux_ext⟩ := tendstoUniformlyOn_endExtension ω (T₀ := T₀) hκ hux hdux
  have hvx' := tendstoUniformlyOn_of_dist_le hκe
    (hvx.mono fun s hs t ht ↦ (dist_eq_norm _ _).trans_le (hs t ht))
  have hdvx' := tendstoUniformlyOn_of_dist_le hκe (hdvx.mono fun s hs t ht ↦
    (dist_eq_norm _ _).trans_le
      (((fderiv ℝ _ _).norm_apply_stdComplexLineImag_sub_le _).trans (hs t ht)))
  -- The estimate on the far side of the neck of the pre-glued cylinder.
  have hhalf :=
    ω.eventually_setIntegral_sobolev_le_mul_setIntegral_floerLinearizationAdjoint_preglue_far
    (J := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) (H := He) (hJe.of_le one_le_two)
    hHe hx ((contDiff_endExtension hψ2 hx₂ fun ζ h ↦ hu ζ (hR₁ ζ h)).of_le one_le_two)
    (hv.of_le one_le_two) hux_ext hdux_ext hvx' hdvx' hCv hestv
  -- The defect of the change of coordinates along the pre-glued map tends to zero.
  obtain ⟨δ, hδ, hdef⟩ := exists_tendsto_eventually_forall_exists_mul_norm_floerOperator_le ω hHe
    hψe (hψ.of_le (by simp)) hT₀ hJe (fun ζ h ↦ hJeq ζ (hR₁ ζ h)) hx hx₂ hxp
    (fun ζ h ↦ hu ζ (hR₁ ζ h)) huF hv hvp hvF hκ hux hdux hvx hdvx hux_ext hvx'
  have hδ' : Tendsto (fun R ↦ 32 * Cv * δ R ^ 2) atTop (𝓝 0) := by
    simpa using (hδ.pow 2).const_mul (32 * Cv)
  filter_upwards [hhalf, hdef, hδ'.eventually (ge_mem_nhds one_pos),
    eventually_gt_atTop (2 * (T₀ + 1))] with R hhalfR hdefR hδR hR η hη hηc b hvan hD
  -- The weighted square norm of the adjoint is integrable: it is continuous with compact support.
  have hDi := (hwc.mul (hD.norm.pow 2)).integrable_of_hasCompactSupport (μ := volume)
    (HasCompactSupport.intro hηc.isCompact fun z hz ↦ by
      simp [floerLinearizationAdjoint_of_notMem_tsupport hz])
  exact setIntegral_covectorPullback_le_of_preglueEndChart ω hHe hJe hψe hψ hR₁T₀ hT₀ hψJ hψ₀
    hψdet hψinj hJ hJeq hKs hKt hx₂ hxp (fun ζ h ↦ hu ζ (hR₁ ζ h)) hv hvp hw₀ hw hR hCv hδR
    hhalfR hdefR
    hη hvan hD hDi

end TauCeti.SymplecticForm
