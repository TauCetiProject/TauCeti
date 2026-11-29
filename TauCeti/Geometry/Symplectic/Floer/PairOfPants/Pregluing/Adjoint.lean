/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.SemiFredholm
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Adjoint

import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.ODE.Regularity
import TauCeti.Geometry.Symplectic.Floer.EndLinearization.Chart
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Orbit
import TauCeti.MeasureTheory.Integral.Rectangle
import TauCeti.Topology.Instances.Real.TSupport
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Topology.MetricSpace.Pseudo.Basic

/-!
# The formal adjoint along a pair of pants pre-glued to a Floer cylinder

Let `u` be a Floer pair of pants on `S = ℂ ∖ {0, 1}` whose end `q`, read in the positive end chart
`φ'_q` (`TauCeti.Floer.positiveEndChart`), converges to a nondegenerate orbit `x`, and let `v` be a
Floer cylinder converging to `x` as `s → -∞`. Gluing the broken configuration `(u, v)` starts from
the pre-glued map `w_R` (`TauCeti.Floer.preglueEnd`), which is `u` up to the height
`R - 1` of the end and the translate `v(s - 2R, t)` beyond `R + 1`. The Newton iteration that
corrects `w_R` to a solution needs a right inverse of the linearized operator along `w_R` whose
norm is bounded independently of `R`; for regular `u` and `v` it comes from an injectivity
estimate for the formal adjoint `D^*_{w_R}` (`TauCeti.SymplecticForm.floerLinearizationAdjoint`)
with a constant independent of `R`, as for broken Floer cylinders in
`TauCeti.Geometry.Symplectic.Floer.Pregluing.Adjoint`.

This file proves that estimate on the far part of the end, where `w_R` is close to the
translate of `v`: for every large `R`, every `C²` covector field `η` supported in the part
`±s > R / 2` of the end `q` satisfies

`∫_{(0, ∞) × [0, 1]} (‖∂s η'‖² + ‖∂t η'‖² + ‖η'‖²) ≤ C' ∫ |z - c_q|² ‖D^*_{w_R} η (z)‖²`

(`eventually_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_preglueEnd`),
where `η' = η (φ'_q ·) ∘ (a + b J)` is `η` read in the end chart (`TauCeti.Floer.covectorPullback`),
`c_q` is the center of the end, and `C'` depends only on the estimate for the formal adjoint of
`v`, not on `R`. It is the counterpart along `w_R` of the end estimate
`exists_forall_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint` along a
Floer pair of pants.

* **In the end chart.** Beyond the height `R / 2` the pre-glued map read in `φ'_q` is the pre-glued
  map of the two cylinders `u ∘ φ'_q` and `v` (`TauCeti.Floer.preglue`), translated by `R`
  (`TauCeti.Floer.preglueEnd_positiveEndChart`). After translating back, the covector field
  lives on the far side `s > -R / 2` of the neck, where the formal adjoint along the pre-glued
  cylinder is close to that along `v(· - R, ·)`; there the estimate for `D^*_v` gives the
  injectivity estimate with the constant `4 C`
  (`eventually_setIntegral_sobolev_le_mul_setIntegral_floerLinearizationAdjoint_preglue_far`).
  That estimate only sees `u ∘ φ'_q` far out on the end, so it is applied to an extension of
  `u ∘ φ'_q` to the whole cylinder through the stationary cylinder over `x`.
* **Back on `S`.** A holomorphic change of coordinates multiplies the formal adjoint by the
  Jacobian `det dφ'_q = a² + b²` along a solution of the Floer equation
  (`floerLinearizationAdjoint_covectorPullback_of_chart`). The pre-glued map is a solution except
  on the neck `R - 1 ≤ s ≤ R + 1`, and there the defect is the term `b η' ∘ (dJ(·)) F(w_R)`
  (`floerLinearizationAdjoint_covectorPullback_of_chart_eq_sub`). Since `b F(w_R)` is controlled
  by the Floer operator of `w_R` read in the chart (`floerOperator_comp_of_chart`), which is
  `O(e^{-κR})` when `u ∘ φ'_q` and `v` converge exponentially to `x`
  (`exists_eventually_norm_floerOperator_preglueEnd_comp_le`), the defect is absorbed for
  large `R`. One factor of the Jacobian is absorbed by the change of variables, which turns the
  other into the weight `4π² |z - c_q|²`.

The target is a symplectic vector space. The estimate on the rest of `S`, where `w_R` is `u`, and
the patching of the two into an injectivity estimate on all of `S`, are not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the uniformly bounded right inverses of glued Cauchy–Riemann operators.
-/

public section

open Set Function Filter MeasureTheory ContinuousLinearMap TauCeti.ThricePuncturedSphere
open scoped Topology NNReal

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### Extending the end of `u` to a cylinder -/

/-- The reading `u ∘ φ'_q` of `u` in the positive end chart beyond the height `R₁ + 1`, extended
to the whole cylinder through the stationary cylinder over `x`. -/
private noncomputable def endExtension (q : Puncture) (R₁ : ℝ) (x : ℝ → V) (u : ℝ × ℝ → V)
    (z : ℝ × ℝ) : V :=
  x z.2 + Real.smoothTransition (z.1 - R₁) • (u (positiveEndChart q z) - x z.2)

omit [FiniteDimensional ℝ V] in
private theorem endExtension_of_le {q : Puncture} {R₁ : ℝ} {x : ℝ → V} {u : ℝ × ℝ → V}
    {z : ℝ × ℝ} (hz : R₁ + 1 ≤ z.1) : endExtension q R₁ x u z = u (positiveEndChart q z) := by
  rw [endExtension, Real.smoothTransition.one_of_one_le (by linarith), one_smul,
    add_sub_cancel]

omit [FiniteDimensional ℝ V] in
private theorem endExtension_eventuallyEq {q : Puncture} {R₁ : ℝ} {x : ℝ → V} {u : ℝ × ℝ → V}
    {z : ℝ × ℝ} (hz : R₁ + 1 < z.1) :
    endExtension q R₁ x u =ᶠ[𝓝 z] u ∘ positiveEndChart q :=
  (continuousAt_const.eventually_lt continuous_fst.continuousAt hz).mono fun _ h ↦
    endExtension_of_le h.le

omit [FiniteDimensional ℝ V] in
/-- The extension is `C²` when `x` is, and `u` is `C²` far out on the end. -/
private theorem contDiff_endExtension {q : Puncture} {R₁ : ℝ} {x : ℝ → V} {u : ℝ × ℝ → V}
    (hx : ContDiff ℝ 2 x) (hu : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → ContDiffAt ℝ 2 u (positiveEndChart q ζ)) :
    ContDiff ℝ 2 (endExtension q R₁ x u) := by
  have hx' : ContDiff ℝ 2 fun z : ℝ × ℝ ↦ x z.2 := hx.comp contDiff_snd
  refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
  rcases lt_or_ge z.1 R₁ with h | h
  · -- Below the height `R₁` the extension is the stationary cylinder over `x`.
    refine hx'.contDiffAt.congr_of_eventuallyEq
      ((continuous_fst.continuousAt.eventually_lt continuousAt_const h).mono fun w hw ↦ ?_)
    rw [endExtension, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul, add_zero]
  · exact hx'.contDiffAt.add ((Real.smoothTransition.contDiff.comp
      (contDiff_fst.sub contDiff_const)).contDiffAt.smul
      (((hu z h).comp z (contDiff_positiveEndChart q 2).contDiffAt).sub hx'.contDiffAt))

/-- If `u ∘ φ'_q` converges to `x` in `C¹` at the exponential rate `κ`, its extension converges to
`x` together with its `t`-derivative, uniformly in `t ∈ [0, 1]`. -/
private theorem tendstoUniformlyOn_endExtension (ω : SymplecticForm V) {q : Puncture} {R₁ : ℝ}
    {H : ℝ → V → ℝ} {x : ℝ → V} {u : ℝ × ℝ → V} {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C * Real.exp (-(κ * s))) :
    TendstoUniformlyOn (fun s t ↦ endExtension q R₁ x u (s, t)) x atTop (Icc 0 1) ∧
      TendstoUniformlyOn (fun s t ↦ fderiv ℝ (endExtension q R₁ x u) (s, t) stdComplexLineImag)
        (fun t ↦ ω.hamiltonianVectorField (H t) (x t)) atTop (Icc 0 1) := by
  have he := Real.tendsto_const_mul_exp_neg_mul_atTop C hκ
  refine ⟨tendstoUniformlyOn_of_dist_le he ?_, tendstoUniformlyOn_of_dist_le he ?_⟩
  · filter_upwards [hux, eventually_ge_atTop (R₁ + 1)] with s hs hsR t ht
    rw [endExtension_of_le (by exact hsR), dist_eq_norm]
    exact hs t ht
  · filter_upwards [hdux, eventually_gt_atTop (R₁ + 1)] with s hs hsR t ht
    rw [(endExtension_eventuallyEq (z := (s, t)) hsR).fderiv_eq, dist_eq_norm]
    exact ((fderiv ℝ _ _).norm_apply_stdComplexLineImag_sub_le _).trans (hs t ht)

omit [FiniteDimensional ℝ V] in
/-- Beyond the height `R₁ + 1`, for `R₁ ≥ 0`, the pre-glued pair of pants read in the positive end
chart is the pre-glued cylinder of the extension of `u ∘ φ'_q`, translated by `R`. -/
private theorem preglueEnd_positiveEndChart_eq {q : Puncture} {R₁ R : ℝ} (hR₁ : 0 ≤ R₁)
    {x : ℝ → V} {u v : ℝ × ℝ → V} (hxp : Periodic x 1) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    {ζ : ℝ × ℝ} (hζ : R₁ + 1 ≤ ζ.1) :
    preglueEnd q x u v R (positiveEndChart q ζ) =
      preglue x (endExtension q R₁ x u) v R (ζ - (R, 0)) := by
  obtain ⟨s, t⟩ := ζ
  have he : endExtension q R₁ x u ((s - R, t) + (R, 0)) =
      (u ∘ positiveEndChart q) ((s - R, t) + (R, 0)) := by
    rw [Prod.mk_add_mk, sub_add_cancel, add_zero, endExtension_of_le hζ, comp_apply]
  rw [preglueEnd_positiveEndChart hxp hvp (by linarith) t, Prod.mk_sub_mk, sub_zero,
    ← sub_left_inj (a := x (s - R, t).2), preglue_sub, preglue_sub, he]

omit [FiniteDimensional ℝ V] in
private theorem preglueEnd_comp_positiveEndChart_eventuallyEq {q : Puncture} {R₁ R : ℝ}
    (hR₁ : 0 ≤ R₁) {x : ℝ → V} {u v : ℝ × ℝ → V} (hxp : Periodic x 1)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    {ζ : ℝ × ℝ} (hζ : R₁ + 1 < ζ.1) :
    preglueEnd q x u v R ∘ positiveEndChart q =ᶠ[𝓝 ζ]
      fun ζ' ↦ preglue x (endExtension q R₁ x u) v R (ζ' - (R, 0)) :=
  (continuousAt_const.eventually_lt continuous_fst.continuousAt hζ).mono fun _ h ↦
    preglueEnd_positiveEndChart_eq hR₁ hxp hvp h.le

/-- **The adjoint of the end data along the pre-glued pair of pants.** Beyond the height `R₁ + 1`,
for `R₁ ≥ 0`, the formal adjoint of the cylindrical end data along `w_R ∘ φ'_q` on a covector field
`η'` at `ζ` is the formal adjoint along the pre-glued cylinder of the extension of `u ∘ φ'_q` on the
translate `η'(· + (R, 0))` at `ζ - (R, 0)`. -/
private theorem floerLinearizationAdjoint_preglueEnd_comp_positiveEndChart
    (ω : SymplecticForm V) {q : Puncture} {H : ℝ → V → ℝ} {Je : ℝ → V → AlmostComplexStructure V}
    {R₁ R : ℝ} (hR₁ : 0 ≤ R₁) {x : ℝ → V} {u v : ℝ × ℝ → V} (hxp : Periodic x 1)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (η' : ℝ × ℝ → V →L[ℝ] ℝ) {ζ : ℝ × ℝ}
    (hζ : R₁ + 1 < ζ.1) :
    ω.floerLinearizationAdjoint (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglueEnd q x u v R ∘ positiveEndChart q) η' ζ =
      ω.floerLinearizationAdjoint (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x (endExtension q R₁ x u) v R)
        (fun z ↦ η' (z + (R, 0))) (ζ - (R, 0)) := by
  rw [ω.floerLinearizationAdjoint_congr_map_of_eventuallyEq _ _ _ η'
      (preglueEnd_comp_positiveEndChart_eventuallyEq hR₁ hxp hvp hζ)]
  -- Translate the data, which depend only on `t`, the map and the covector field by `(-R, 0)`.
  have h := ω.floerLinearizationAdjoint_comp_add_right
    (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun p ↦ H p.2)
    (preglue x (endExtension q R₁ x u) v R) (fun z ↦ η' (z + (R, 0))) (-R, 0) ζ
  have hR : ∀ w : ℝ × ℝ, w - (R, 0) = w + (-R, 0) := fun w ↦ by
    rw [sub_eq_add_neg, Prod.neg_mk, neg_zero]
  simp only [Prod.snd_add, add_zero, add_assoc, Prod.mk_add_mk, neg_add_cancel,
    Prod.mk_zero_zero] at h
  simpa only [hR] using h

/-- Inverting `a - b J` for the complex derivative `a + i b` of the positive end chart at `ζ`:
`|b| ‖v‖ ≤ (1 + ‖J‖) ‖a v - b J v‖`, since `|b| ≤ √(a² + b²)` and `a² + b² > 0`. -/
private theorem abs_mul_norm_le_mul_norm_smul_sub_smul_positiveEndChart (q : Puncture)
    (ζ : ℝ × ℝ) (J : AlmostComplexStructure V) (v : V) :
    |(fderiv ℝ (positiveEndChart q) ζ stdComplexLineReal).2| * ‖v‖ ≤
      (1 + ‖J.toLinearMap.toContinuousLinearMap‖) *
        ‖(fderiv ℝ (positiveEndChart q) ζ stdComplexLineReal).1 • v -
          (fderiv ℝ (positiveEndChart q) ζ stdComplexLineReal).2 • J v‖ := by
  have hpos := det_fderiv_positiveEndChart_pos q ζ
  rw [ContinuousLinearMap.det, (isComplexLinearMap_fderiv_positiveEndChart q ζ).det_eq_sq_add_sq,
    ContinuousLinearMap.coe_coe] at hpos
  exact (mul_le_mul_of_nonneg_right (Real.abs_le_sqrt (by nlinarith)) (norm_nonneg v)).trans
    (J.mul_norm_le_mul_norm_smul_sub_smul (Real.sq_sqrt hpos.le).symm (Real.sqrt_pos.2 hpos) v)

/-- **The defect of the change of coordinates.** Far out on the end `q`, beyond the height
`R₁ ≥ 2` where `J` is the end structure `J_q(t)`, the formal adjoint of the end data along
`w ∘ φ'_q` on `η' = η (φ'_q ·) ∘ (a + b J)` is at most the Jacobian of `φ'_q` times `‖D_w^* η‖` at
`φ'_q(ζ)`, plus `M (1 + B)` times the Floer operator of `w ∘ φ'_q` times `‖η'‖`, where `M` bounds
the target derivative of `J` and `B` the structure `J` at `(φ'_q(ζ), w(φ'_q(ζ)))`. -/
private theorem norm_floerLinearizationAdjoint_covectorPullback_le (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1) {q : Puncture}
    (hHs : ContDiff ℝ 2 (uncurry (H q))) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ} (hR₁ : 2 ≤ R₁)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    {w : ℝ × ℝ → V} {η : ℝ × ℝ → V →L[ℝ] ℝ} {ζ : ℝ × ℝ} (hζ : R₁ < ζ.1)
    (hw : DifferentiableAt ℝ w (positiveEndChart q ζ))
    (hη : DifferentiableAt ℝ η (positiveEndChart q ζ))
    (hJw : DifferentiableAt ℝ (fun z ↦ (J z (w z)).toLinearMap.toContinuousLinearMap)
      (positiveEndChart q ζ)) {M B : ℝ}
    (hM : ‖fderiv ℝ (fun y ↦ (J (positiveEndChart q ζ) y).toLinearMap.toContinuousLinearMap)
      (w (positiveEndChart q ζ))‖ ≤ M)
    (hB : ‖(J (positiveEndChart q ζ) (w (positiveEndChart q ζ))).toLinearMap.toContinuousLinearMap‖
      ≤ B) :
    ‖ω.floerLinearizationAdjoint (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) (w ∘ positiveEndChart q)
        (covectorPullback (positiveEndChart q)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) w η) ζ‖ ≤
      (fderiv ℝ (positiveEndChart q) ζ).det * ‖ω.floerLinearizationAdjoint
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          w η (positiveEndChart q ζ)‖ +
        M * (1 + B) * ‖ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) (w ∘ positiveEndChart q) ζ‖ *
          ‖covectorPullback (positiveEndChart q)
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) w η ζ‖ := by
  -- Beyond the height `2` the perturbation is `H_q(t) dt` on the end `q`, so beyond `R₁` its
  -- pullback along `φ'_q` is the cylindrical datum `H'_q(t) dt`.
  have hKH (z : ℂ) (y : V) (hz : 2 ≤ q.endSign * (q.endCoord z).re) :
      pairOfPantsPerturbation H z y = H q (q.endCoord z).im y • q.endAngularForm z :=
    pairOfPantsPerturbation_eq_smul_endAngularForm hz y
  have hKs (ζ' : ℝ × ℝ) (h : R₁ < ζ'.1) :=
    funext (perturbationPullback_positiveEndChart_stdComplexLineReal_of_le hKH (hR₁.trans h.le))
  have hKt (ζ' : ℝ × ℝ) (h : R₁ < ζ'.1) :=
    funext (perturbationPullback_positiveEndChart_stdComplexLineImag_of_le hKH (hH q)
      (hR₁.trans h.le))
  have hHe := contDiff_uncurry_positiveEndHamiltonian hHs
  rw [ω.floerLinearizationAdjoint_covectorPullback_of_chart_eq_sub hHe
      (fun _ _ ↦ (contDiff_positiveEndChart q 2).contDiffAt)
      (fun ζ' _ ↦ isComplexLinearMap_fderiv_positiveEndChart q ζ')
      (fun ζ' _ ↦ fderiv_positiveEndChart_ne_zero q ζ') (fun ζ' h ↦ hJeq ζ' h.le) hKs hKt hζ hw hη
      hJw,
    ω.floerOperator_comp_of_chart hHe ((contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ)
      (isComplexLinearMap_fderiv_positiveEndChart q ζ) (fderiv_positiveEndChart_ne_zero q ζ)
      (hJeq ζ hζ.le) (hKs ζ hζ) (hKt ζ hζ) hw]
  set b := (fderiv ℝ (positiveEndChart q) ζ stdComplexLineReal).2
  set F := ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    w (positiveEndChart q ζ)
  set η' := covectorPullback (positiveEndChart q)
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) w η ζ
  set dJ := fderiv ℝ (fun y ↦ (J (positiveEndChart q ζ) y).toLinearMap.toContinuousLinearMap)
    (w (positiveEndChart q ζ))
  -- `|b| ‖F‖` is controlled by the Floer operator in the chart.
  have hbF : |b| * ‖F‖ ≤ (1 + B) *
      ‖(fderiv ℝ (positiveEndChart q) ζ stdComplexLineReal).1 • F -
        b • J (positiveEndChart q ζ) (w (positiveEndChart q ζ)) F‖ :=
    (abs_mul_norm_le_mul_norm_smul_sub_smul_positiveEndChart q ζ _ F).trans (by gcongr)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans hM
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg (det_fderiv_positiveEndChart_pos q ζ).le]
  · calc ‖b • η'.comp (dJ.flip F)‖ ≤ |b| * (‖η'‖ * (M * ‖F‖)) := by
          rw [norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ((opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) (abs_nonneg b)
          exact (dJ.flip.le_opNorm F).trans (by rw [opNorm_flip]; gcongr)
      _ = M * (|b| * ‖F‖) * ‖η'‖ := by ring
      _ ≤ M * ((1 + B) * ‖(fderiv ℝ (positiveEndChart q) ζ stdComplexLineReal).1 • F -
          b • J (positiveEndChart q ζ) (w (positiveEndChart q ζ)) F‖) * ‖η'‖ := by gcongr
      _ = _ := by ring

/-- **The defect along the pre-glued pair of pants is small.** Far out on the end `q`, at the
height `ζ.1 ≥ R₁`, if the Floer operator of the end data along `w_R ∘ φ'_q` is at most
`ε` on the neck `R - 1 ≤ ζ.1 ≤ R + 1` and vanishes off it, and on the neck `w_R(φ'_q ζ)` lies
within `1` of `x(ζ.2)`, where `M` and `B` bound the target derivative of `J_q(t)` and `J_q(t)`
itself, then `M' (1 + B') ‖F‖ ≤ M (1 + B) ε` for bounds `M'`, `B'` of the target derivative of `J`
and of `J` at the point. -/
private theorem exists_norm_fderiv_le_and_norm_le_and_mul_norm_floerOperator_le
    {H : ℝ → V → ℝ} {q : Puncture} {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2) {x : ℝ → V}
    (ω : SymplecticForm V) {w : ℝ × ℝ → V} {ζ : ℝ × ℝ} (hζ : R₁ ≤ ζ.1) (hζt : ζ.2 ∈ Icc (0 : ℝ) 1)
    {M B ε R : ℝ} (hM₀ : 0 ≤ M) (hB₀ : 0 ≤ B) (hε : 0 ≤ ε)
    (hMB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, ‖y - x t‖ ≤ 1 →
      ‖fderiv ℝ (fun y' ↦ (Je t y').toLinearMap.toContinuousLinearMap) y‖ ≤ M ∧
        ‖(Je t y).toLinearMap.toContinuousLinearMap‖ ≤ B)
    (hneck : ζ.1 ∈ Icc (R - 1) (R + 1) → ‖w (positiveEndChart q ζ) - x ζ.2‖ ≤ 1 ∧
      ‖ω.floerOperator
          (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ H p.2) (w ∘ positiveEndChart q) ζ‖ ≤ ε)
    (hoff : ζ.1 ∉ Icc (R - 1) (R + 1) → ω.floerOperator
          (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ H p.2) (w ∘ positiveEndChart q) ζ = 0) :
    ∃ M' B' : ℝ,
      ‖fderiv ℝ (fun y ↦ (J (positiveEndChart q ζ) y).toLinearMap.toContinuousLinearMap)
        (w (positiveEndChart q ζ))‖ ≤ M' ∧
      ‖(J (positiveEndChart q ζ) (w (positiveEndChart q ζ))).toLinearMap.toContinuousLinearMap‖
        ≤ B' ∧
      M' * (1 + B') * ‖ω.floerOperator
          (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ H p.2) (w ∘ positiveEndChart q) ζ‖ ≤ M * (1 + B) * ε := by
  by_cases hN : ζ.1 ∈ Icc (R - 1) (R + 1)
  · obtain ⟨hwx, hF⟩ := hneck hN
    obtain ⟨hM, hB⟩ := hMB ζ.2 hζt _ hwx
    rw [hJeq ζ hζ]
    exact ⟨M, B, hM, hB, by gcongr⟩
  · refine ⟨_, _, le_rfl, le_rfl, ?_⟩
    rw [hoff hN, norm_zero, mul_zero]
    positivity

/-- **The pointwise comparison.** Beyond the height `R₁ + 1`, for `R₁ ≥ 2`, the formal adjoint
along the pre-glued cylinder of the extension, on the translate of `η' = η (φ'_q ·) ∘ (a + b J)` by
`R`, is at most the Jacobian of `φ'_q` times `‖D^*_{w_R} η‖` at the corresponding point of `S`, plus
`δ ‖η'‖`, when `δ` bounds the defect term of the change of coordinates. -/
private theorem norm_floerLinearizationAdjoint_preglue_endExtension_le (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1) {q : Puncture}
    (hHs : ContDiff ℝ 2 (uncurry (H q))) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ} (hR₁ : 2 ≤ R₁)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2) {x : ℝ → V}
    {u v : ℝ × ℝ → V} (hxp : Periodic x 1) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {R : ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hwC : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      ContDiffAt ℝ 2 (preglueEnd q x u v R) (positiveEndChart q ζ))
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 2 η) {z : ℝ × ℝ} (hz : R₁ + 1 < z.1 + R) {δ : ℝ}
    (hdef : ∃ M B : ℝ, ‖fderiv ℝ
      (fun y ↦ (J (positiveEndChart q (z + (R, 0))) y).toLinearMap.toContinuousLinearMap)
      (preglueEnd q x u v R (positiveEndChart q (z + (R, 0))))‖ ≤ M ∧
      ‖(J (positiveEndChart q (z + (R, 0)))
        (preglueEnd q x u v R
          (positiveEndChart q (z + (R, 0))))).toLinearMap.toContinuousLinearMap‖ ≤ B ∧
      M * (1 + B) * ‖ω.floerOperator
        (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2)
        (preglueEnd q x u v R ∘ positiveEndChart q) (z + (R, 0))‖ ≤ δ) :
    ‖ω.floerLinearizationAdjoint (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2)
        (preglue x (endExtension q R₁ x u) v R)
        (fun z ↦ covectorPullback (positiveEndChart q)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (preglueEnd q x u v R) η
          (z + (R, 0))) z‖ ≤
      (fderiv ℝ (positiveEndChart q) (z + (R, 0))).det * ‖ω.floerLinearizationAdjoint
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          (preglueEnd q x u v R) η (positiveEndChart q (z + (R, 0)))‖ +
        δ * ‖covectorPullback (positiveEndChart q)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (preglueEnd q x u v R) η
          (z + (R, 0))‖ := by
  have h := ω.floerLinearizationAdjoint_preglueEnd_comp_positiveEndChart
    (q := q) (H := positiveEndHamiltonian H q) (Je := Je) (R₁ := R₁) (u := u) (R := R)
    (by linarith) hxp hvp
    (covectorPullback (positiveEndChart q) (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (preglueEnd q x u v R) η)
    (ζ := z + (R, 0)) (by simpa using hz)
  rw [add_sub_cancel_right] at h
  rw [← h]
  obtain ⟨M, B, hM, hB, hδ⟩ := hdef
  have hS := positiveEndChart_mem_thricePuncturedSphereReal (q := q) (z := z + (R, 0))
    (by simp only [Prod.fst_add]; linarith)
  have hw := (hwC (z + (R, 0)) (by simp only [Prod.fst_add]; linarith)).differentiableAt
    two_ne_zero
  refine (norm_floerLinearizationAdjoint_covectorPullback_le ω hH hHs hR₁ hJeq
    (by simp only [Prod.fst_add]; linarith) hw
    (hη.differentiable two_ne_zero _) (((hJ _ hS _).differentiableAt one_ne_zero).comp
      (f := fun z ↦ (z, preglueEnd q x u v R z)) _ (differentiableAt_id.prodMk hw)) hM
    hB).trans ?_
  gcongr

omit [FiniteDimensional ℝ V] in
/-- The energy of `η' = η (φ'_q ·) ∘ (a + b J)` over the half-cylinder, for `η'` vanishing outside
`(R / 2, b) × ℝ`, is the energy of its translate by `R` over `[-R / 2, b - R] × [0, 1]`. -/
private theorem setIntegral_sobolevDensity_eq_setIntegral_comp_add {η' : ℝ × ℝ → V →L[ℝ] ℝ}
    {R b : ℝ} (hR : 0 < R) (hη' : ∀ s t, s ∉ Ioo (R / 2) b → η' (s, t) = 0) :
    ∫ ζ in Ioi 0 ×ˢ Icc (0 : ℝ) 1, sobolevDensity η' ζ =
      ∫ z in Icc (-(R / 2)) (b - R) ×ˢ Icc (0 : ℝ) 1,
        (‖fderiv ℝ (fun z ↦ η' (z + (R, 0))) z stdComplexLineReal‖ ^ 2 +
          ‖fderiv ℝ (fun z ↦ η' (z + (R, 0))) z stdComplexLineImag‖ ^ 2 +
          ‖η' (z + (R, 0))‖ ^ 2) := by
  have hshift := setIntegral_Icc_add_prod_eq (sobolevDensity η') (-(R / 2)) (b - R) R (Icc 0 1)
  rw [show -(R / 2) + R = R / 2 by ring, sub_add_cancel] at hshift
  rw [setIntegral_sobolevDensity_eq_of_forall_notMem_Ioo (by positivity : (0 : ℝ) < R / 2) hη',
    hshift]
  simp only [sobolevDensity_apply, fderiv_comp_add_right]

omit [FiniteDimensional ℝ V] in
/-- **Absorbing the defect and a Jacobian factor.** Let `ξ` be `C¹`, with energy `W` over the band
`[a, b - L] × [0, 1]` at most `4 C ∫ ‖D‖²` there, where pointwise
`‖D z‖ ≤ det dφ'_q (z + (L, 0)) ‖D' (φ'_q (z + (L, 0)))‖ + δ ‖ξ z‖` for a continuous `D'` with
compact support, and `32 C δ² ≤ 1`. Then `W ≤ 64 π² C ∫ |z - c_q|² ‖D' z‖²`: the change of
variables along `φ'_q` absorbs one factor of the Jacobian. -/
private theorem setIntegral_sobolev_le_of_norm_le_det_mul_add {F F' : Type*}
    [NormedAddCommGroup F] [NormedAddCommGroup F'] (q : Puncture) {ξ : ℝ × ℝ → V →L[ℝ] ℝ}
    (hξ : ContDiff ℝ 1 ξ) {D : ℝ × ℝ → F} (hD : Continuous D) {D' : ℝ × ℝ → F'}
    (hD' : Continuous D') (hD'c : HasCompactSupport D') {L a b C δ : ℝ} (hC : 0 ≤ C)
    (hCδ : 32 * C * δ ^ 2 ≤ 1)
    (hpt : ∀ z ∈ Icc a (b - L) ×ˢ Icc (0 : ℝ) 1, ‖D z‖ ≤
      (fderiv ℝ (positiveEndChart q) (z + (L, 0))).det * ‖D' (positiveEndChart q (z + (L, 0)))‖ +
        δ * ‖ξ z‖)
    (hest : ∫ z in Icc a (b - L) ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 +
        ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 + ‖ξ z‖ ^ 2) ≤
      4 * C * ∫ z in Icc a (b - L) ×ˢ Icc (0 : ℝ) 1, ‖D z‖ ^ 2) :
    ∫ z in Icc a (b - L) ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 +
        ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 + ‖ξ z‖ ^ 2) ≤
      64 * Real.pi ^ 2 * C *
        ∫ z, ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ ^ 2 * ‖D' z‖ ^ 2 := by
  have hφc : Continuous (positiveEndChart q) := (contDiff_positiveEndChart q 0).continuous
  have hdetc : Continuous fun ζ ↦ (fderiv ℝ (positiveEndChart q) ζ).det := by
    simp only [det_fderiv_positiveEndChart]
    exact continuous_const.mul (((Complex.equivRealProdCLM.symm.continuous.comp hφc).sub
      continuous_const).norm.pow 2)
  have hGi : Integrable fun z ↦ 4 * Real.pi ^ 2 *
      (‖Complex.equivRealProdCLM.symm z - q.endCenter‖ ^ 2 * ‖D' z‖ ^ 2) :=
    (continuous_const.mul ((Complex.equivRealProdCLM.symm.continuous.sub
      continuous_const).norm.pow 2 |>.mul (hD'.norm.pow 2))).integrable_of_hasCompactSupport
      (hD'c.mono fun z hz h ↦ hz (by simp [h]))
  -- One factor of the Jacobian is absorbed by the change of variables along `φ'_q`.
  have hPX : ∫ z in Icc a (b - L) ×ˢ Icc (0 : ℝ) 1,
      ((fderiv ℝ (positiveEndChart q) (z + (L, 0))).det *
        ‖D' (positiveEndChart q (z + (L, 0)))‖) ^ 2 ≤
      4 * Real.pi ^ 2 * ∫ z, ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ ^ 2 * ‖D' z‖ ^ 2 := by
    have hshift := setIntegral_Icc_add_prod_eq (fun ζ ↦
      ((fderiv ℝ (positiveEndChart q) ζ).det * ‖D' (positiveEndChart q ζ)‖) ^ 2)
      a (b - L) L (Icc 0 1)
    rw [sub_add_cancel] at hshift
    rw [← hshift, ← integral_const_mul]
    refine (setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun ζ _ ↦ ?_).trans_le
      (setIntegral_det_mul_comp_positiveEndChart_le_integral (fun z ↦ by positivity) hGi q _ _)
    simp only [det_fderiv_positiveEndChart]
    ring
  -- Absorb the `δ ‖ξ‖` part of the defect into the energy, reading `‖D‖` as a real function.
  have h := Floer.setIntegral_sobolev_le_of_norm_le_add (C := 4 * C) (ε := |δ|) hξ
    ((hdetc.comp (continuous_id.add continuous_const)).mul
      (hD'.comp (hφc.comp (continuous_id.add continuous_const))).norm) hD.norm
    (by positivity) (by rw [sq_abs]; linarith) (by simpa only [norm_norm] using hest)
    fun z hz ↦ by
      rw [norm_norm]
      refine (hpt z hz).trans (add_le_add (Real.le_norm_self _) ?_)
      exact mul_le_mul (le_abs_self δ) (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _)
        (abs_nonneg δ)
  simp only [Real.norm_eq_abs, sq_abs] at h
  refine h.trans ?_
  calc 4 * (4 * C) * _ ≤ 4 * (4 * C) * (4 * Real.pi ^ 2 *
        ∫ z, ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ ^ 2 * ‖D' z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hPX (by positivity)
    _ = _ := by ring

/-- The formal adjoint along the pre-glued pair of pants, for the pair-of-pants data, on a `C²`
covector field supported beyond the height `R₁` of the end `q`, is continuous when `J` is `C¹` on
`S × V`, `u` is `C²` there and `x`, `v` are `C²` and of period one. -/
private theorem continuous_floerLinearizationAdjoint_preglueEnd (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {q : Puncture}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {R₁ R : ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {x : ℝ → V} {u v : ℝ × ℝ → V}
    (hwC : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      ContDiffAt ℝ 2 (preglueEnd q x u v R) (positiveEndChart q ζ))
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 2 η)
    (hηR : tsupport η ⊆ {z | z ∈ thricePuncturedSphereReal ∧ R₁ < (positiveEndCoord q z).1}) :
    Continuous (ω.floerLinearizationAdjoint (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
      (preglueEnd q x u v R) η) := by
  refine continuous_floerLinearizationAdjoint_of_tsupport_subset
    (U := {z | z ∈ thricePuncturedSphereReal ∧ R₁ < (positiveEndCoord q z).1})
    (fun z hz ↦ by simpa only [Function.uncurry_def] using hJ z hz.1 _)
    (fun z hz ↦ contDiffAt_uncurry_pairOfPantsPerturbation hH hHs hz.1 _ 1)
    (fun z hz ↦ contDiffAt_uncurry_pairOfPantsPerturbation hH hHs hz.1 _ Complex.I)
    (fun z hz ↦ ?_) (hη.of_le one_le_two) hηR
  have hc := Puncture.ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz.1) q
  simpa only [positiveEndChart_positiveEndCoord q hc] using
    (hwC (positiveEndCoord q z) hz.2.le).of_le one_le_two

/-- **The translated form.** For a `C²` covector field `η` with compact support beyond `R / 2 > R₁`
on the end `q`, the form `η' = η (φ'_q ·) ∘ (a + b J)` read along the pre-glued map, translated by
`R`, is `C²`, of period one in `t` and vanishes outside a strip `(-R / 2, b - R) × ℝ`, and its
energy over `[-R / 2, b - R] × [0, 1]` is the energy of `η'` over the half-cylinder. -/
private theorem exists_covectorPullback_preglueEnd_comp_add {q : Puncture}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {R₁ R : ℝ}
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2) {x : ℝ → V}
    {u v : ℝ × ℝ → V}
    (hwC : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      ContDiffAt ℝ 2 (preglueEnd q x u v R) (positiveEndChart q ζ))
    (hR : R₁ < R / 2) (hR₀ : 0 < R) {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 2 η)
    (hηc : HasCompactSupport η)
    (hηR : tsupport η ⊆ {z | z ∈ thricePuncturedSphereReal ∧ R / 2 < (positiveEndCoord q z).1}) :
    ∃ b, R / 2 ≤ b ∧
      ContDiff ℝ 2 (fun z ↦ covectorPullback (positiveEndChart q)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (preglueEnd q x u v R) η
          (z + (R, 0))) ∧
      (∀ s t, covectorPullback (positiveEndChart q)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (preglueEnd q x u v R) η
          ((s, t + 1) + (R, 0)) = covectorPullback (positiveEndChart q)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (preglueEnd q x u v R) η
          ((s, t) + (R, 0))) ∧
      (∀ s t, s ∉ Ioo (-(R / 2)) (b - R) → covectorPullback (positiveEndChart q)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (preglueEnd q x u v R) η
          ((s, t) + (R, 0)) = 0) ∧
      ∫ ζ in Ioi 0 ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (positiveEndChart q)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (preglueEnd q x u v R)
          η) ζ =
        ∫ z in Icc (-(R / 2)) (b - R) ×ˢ Icc (0 : ℝ) 1,
          (‖fderiv ℝ (fun z ↦ covectorPullback (positiveEndChart q)
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (preglueEnd q x u v R)
              η (z + (R, 0))) z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ (fun z ↦ covectorPullback (positiveEndChart q)
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (preglueEnd q x u v R)
              η (z + (R, 0))) z stdComplexLineImag‖ ^ 2 +
            ‖covectorPullback (positiveEndChart q)
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (preglueEnd q x u v R)
              η (z + (R, 0))‖ ^ 2) := by
  obtain ⟨b, hRb, hvan⟩ := exists_forall_comp_positiveEndChart_eq_zero hηc hηR
  have hvan' : ∀ s t, s ∉ Ioo (R / 2) b → covectorPullback (positiveEndChart q)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (preglueEnd q x u v R) η
        (s, t) = 0 := fun s t hs ↦
    covectorPullback_eq_zero_of_apply_eq_zero _ _ _ (hvan s t hs)
  refine ⟨b, hRb, (contDiff_covectorPullback_of_chart hJe
    (fun ζ _ ↦ (contDiff_positiveEndChart q 3).contDiffAt) (fun ζ hζ ↦ hJeq ζ hζ.le)
    (fun ζ hζ ↦ hwC ζ hζ.le) hη hR hvan).comp
    (contDiff_id.add contDiff_const), fun s t ↦ ?_, fun s t hs ↦ ?_,
    setIntegral_sobolevDensity_eq_setIntegral_comp_add hR₀ hvan'⟩
  · simpa only [Prod.mk_add_mk, add_zero] using covectorPullback_add_snd_of_periodic_snd
      (positiveEndChart_add_one q) _ (preglueEnd q x u v R) η (s + R) t
  · simp only [Prod.mk_add_mk, add_zero]
    exact hvan' _ _ fun h ↦ hs ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **The estimate at one gluing parameter.** Let `R₁ ≥ 2` be a height beyond which `J` is the end
structure, the perturbation is the pair-of-pants perturbation and `u` is `C²`, and let `R` be a
gluing parameter with `R / 2 > R₁ + 1`. Suppose that the formal adjoint along the pre-glued cylinder
of the extension of `u ∘ φ'_q` satisfies the injectivity estimate with the constant `4 C` on the
far side `s > -R / 2` of the neck, and that the defect term of the change of coordinates is at most
`δ ‖η'‖` beyond `R / 2`, with `32 C δ² ≤ 1`. Then every `C²` covector field `η` supported beyond
`R / 2` on the end satisfies the end estimate along `w_R` with the constant `64 π² C`. -/
private theorem setIntegral_covectorPullback_le_of_preglueEnd (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {q : Puncture}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hR₁ : 2 ≤ R₁)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {x : ℝ → V} (hx : ContDiff ℝ 2 x) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → ContDiffAt ℝ 2 u (positiveEndChart q ζ))
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    {R C δ : ℝ} (hR : 2 * (R₁ + 1) < R) (hC : 0 ≤ C) (hCδ : 32 * C * δ ^ 2 ≤ 1)
    (hhalf : ∀ ⦃ξ : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ ⦃a b : ℝ⦄, -(R / 2) ≤ a → a ≤ b → (∀ s t, s ∉ Ioo a b → ξ (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 + ‖ξ z‖ ^ 2) ≤
          4 * C * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ positiveEndHamiltonian H q p.2) (preglue x (endExtension q R₁ x u) v R)
            ξ z‖ ^ 2)
    (hdef : ∀ ζ : ℝ × ℝ, R / 2 ≤ ζ.1 → ζ.2 ∈ Icc (0 : ℝ) 1 → ∃ M B : ℝ,
      ‖fderiv ℝ (fun y ↦ (J (positiveEndChart q ζ) y).toLinearMap.toContinuousLinearMap)
        (preglueEnd q x u v R (positiveEndChart q ζ))‖ ≤ M ∧
      ‖(J (positiveEndChart q ζ)
        (preglueEnd q x u v R (positiveEndChart q ζ))).toLinearMap.toContinuousLinearMap‖
          ≤ B ∧
      M * (1 + B) * ‖ω.floerOperator
          (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2)
          (preglueEnd q x u v R ∘ positiveEndChart q) ζ‖ ≤ δ)
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
    (hηR : tsupport η ⊆ {z | z ∈ thricePuncturedSphereReal ∧ R / 2 < (positiveEndCoord q z).1}) :
    ∫ ζ in Ioi 0 ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (positiveEndChart q)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (preglueEnd q x u v R) η)
        ζ ≤
      64 * Real.pi ^ 2 * C * ∫ z, ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ ^ 2 *
        ‖ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
          Ks Kt (preglueEnd q x u v R) η z‖ ^ 2 := by
  -- Regularity of the pre-glued map far out on the end.
  have hwC (ζ : ℝ × ℝ) (hζ : R₁ ≤ ζ.1) :
      ContDiffAt ℝ 2 (preglueEnd q x u v R) (positiveEndChart q ζ) :=
    contDiffAt_preglueEnd_positiveEndChart hx hxp hvp (by linarith) (hu ζ hζ) hv.contDiffAt
  -- The form `η'` read in the end chart, translated by `R`, lives on the far side of the neck.
  obtain ⟨b, hRb, hξ, hξper, hξ₀, hW⟩ :=
    exists_covectorPullback_preglueEnd_comp_add hJe hJeq hwC (by linarith) (by linarith)
      hη hηc hηR
  rw [hW]
  set ξ : ℝ × ℝ → V →L[ℝ] ℝ := fun z ↦ covectorPullback (positiveEndChart q)
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (preglueEnd q x u v R) η
      (z + (R, 0))
  -- The adjoint along `w_R` with the pair-of-pants data.
  set Dp := ω.floerLinearizationAdjoint (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (preglueEnd q x u v R) η with hDp
  have hDpc : HasCompactSupport Dp := hηc.mono' fun z hz ↦ by
    by_contra hz'
    simp [hDp, floerLinearizationAdjoint_of_notMem_tsupport hz'] at hz
  -- The adjoint along the pre-glued cylinder is continuous.
  have hmD : Continuous (ω.floerLinearizationAdjoint
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ positiveEndHamiltonian H q p.2) (preglue x (endExtension q R₁ x u) v R) ξ) :=
    continuous_floerLinearizationAdjoint
      (fun _ ↦ ((hJe.of_le one_le_two).comp (contDiff_fst.snd.prodMk contDiff_snd)).contDiffAt)
      (fun _ ↦ contDiffAt_const)
      (fun _ ↦ ((contDiff_uncurry_positiveEndHamiltonian (hHs q)).comp
        (contDiff_fst.snd.prodMk contDiff_snd)).contDiffAt)
      ((contDiff_preglue hx (contDiff_endExtension hx hu) hv).of_le one_le_two)
      (hξ.of_le one_le_two)
  -- On the support of `η`, beyond `R / 2 > R₁`, the data are the pair-of-pants data.
  have hcongr : Dp = ω.floerLinearizationAdjoint
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt (preglueEnd q x u v R)
        η :=
    ω.floerLinearizationAdjoint_congr_data_of_tsupport _ η fun z hz ↦
      ⟨EventuallyEq.rfl, (hK z (hηR hz).1 (by linarith [(hηR hz).2])).1.symm,
        (hK z (hηR hz).1 (by linarith [(hηR hz).2])).2.symm⟩
  rw [← hcongr]
  -- Pointwise, the adjoint along the pre-glued cylinder is controlled by `Dp` and `δ ‖ξ‖`.
  refine setIntegral_sobolev_le_of_norm_le_det_mul_add q (hξ.of_le one_le_two) hmD
    (continuous_floerLinearizationAdjoint_preglueEnd ω hH hHs hJ hwC hη
      fun z hz ↦ ⟨(hηR hz).1, by linarith [(hηR hz).2]⟩) hDpc hC hCδ
    (fun z ⟨⟨hz₁, _⟩, hz₂⟩ ↦ norm_floerLinearizationAdjoint_preglue_endExtension_le ω hH
      (hHs q) hR₁ hJeq hxp hvp hJ hwC hη (by linarith)
      (hdef (z + (R, 0)) (by simp only [Prod.fst_add]; linarith) (by simpa using hz₂)))
    (hhalf hξ hξper le_rfl (by linarith) hξ₀)

omit [FiniteDimensional ℝ V] in
/-- **The pre-glued pair of pants on the neck.** If the extension of `u ∘ φ'_q` is within `1 / 2`
of `x` beyond the height `S₁` and `v` within `1 / 2` of `x` below `S₂`, uniformly in
`t ∈ [0, 1]`, then on the neck `R - 1 ≤ ζ.1 ≤ R + 1` of a gluing parameter `R` with
`S₁ ≤ R - 1` and `1 - R ≤ S₂`, the pre-glued map lies within `1` of `x` beyond the height
`R₁ + 1`, for `R₁ ≥ 0`. -/
private theorem norm_preglueEnd_positiveEndChart_sub_le {q : Puncture} {R₁ R S₁ S₂ : ℝ}
    (hR₁ : 0 ≤ R₁) {x : ℝ → V} {u v : ℝ × ℝ → V} (hxp : Periodic x 1)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hS₁ : ∀ s ≥ S₁, ∀ t ∈ Icc (0 : ℝ) 1, dist (x t) (endExtension q R₁ x u (s, t)) < 1 / 2)
    (hS₂ : ∀ s ≤ S₂, ∀ t ∈ Icc (0 : ℝ) 1, dist (x t) (v (s, t)) < 1 / 2)
    (hRS₁ : S₁ + 1 ≤ R) (hRS₂ : 1 - S₂ ≤ R) {ζ : ℝ × ℝ} (hζ : R₁ + 1 ≤ ζ.1)
    (hN : ζ.1 ∈ Icc (R - 1) (R + 1)) (hζt : ζ.2 ∈ Icc (0 : ℝ) 1) :
    ‖preglueEnd q x u v R (positiveEndChart q ζ) - x ζ.2‖ ≤ 1 := by
  rw [preglueEnd_positiveEndChart_eq hR₁ hxp hvp hζ]
  have h := norm_preglue_sub_le (x := x) (u := endExtension q R₁ x u) (v := v) (R := R)
    (z := ζ - (R, 0))
  have e : ζ - (R, 0) - (R, 0) = (ζ.1 - R - R, ζ.2) := by ext <;> simp
  simp only [Prod.snd_sub, sub_zero, sub_add_cancel, e] at h
  have h₁ := hS₁ ζ.1 (by linarith [hN.1]) ζ.2 hζt
  have h₂ := hS₂ (ζ.1 - R - R) (by linarith [hN.2]) ζ.2 hζt
  rw [dist_comm, dist_eq_norm] at h₁ h₂
  linarith

/-- **The pre-gluing error vanishes off the neck.** For `R ≥ 1`, beyond the height `T₀` where
`u ∘ φ'_q` solves the Floer equation of the end data, the Floer operator of the end data along the
pre-glued pair of pants read in `φ'_q` vanishes off the neck `R - 1 ≤ ζ.1 ≤ R + 1`. -/
private theorem floerOperator_preglueEnd_comp_positiveEndChart_eq_zero
    (ω : SymplecticForm V) {q : Puncture} {H : ℝ → V → ℝ} {Je : ℝ → V → AlmostComplexStructure V}
    {T₀ R : ℝ} (hR : 1 ≤ R) {x : ℝ → V} {u v : ℝ × ℝ → V} (hxp : Periodic x 1)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (huF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ζ.2 ∈ Icc (0 : ℝ) 1 → ω.floerOperator
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ H p.2) (u ∘ positiveEndChart q) ζ = 0)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) (hζt : ζ.2 ∈ Icc (0 : ℝ) 1) (hN : ζ.1 ∉ Icc (R - 1) (R + 1)) :
    ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglueEnd q x u v R ∘ positiveEndChart q) ζ = 0 := by
  -- In the chart the pre-glued pair of pants is the translated pre-glued cylinder.
  have h : ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglueEnd q x u v R ∘ positiveEndChart q) ζ =
      ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x (u ∘ positiveEndChart q) v R) (ζ - (R, 0)) := by
    simp only [preglueEnd_comp_positiveEndChart hxp hvp hR, floerOperator_def, fderiv_comp_sub,
      Prod.snd_sub, sub_zero]
  have e : (ζ - (R, 0)).1 = ζ.1 - R := by simp
  rw [h]
  refine ω.floerOperator_preglue_eq_zero (fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap)
    H x R (fun _ ↦ ?_) (fun _ ↦ hvF _) fun h ↦ ?_
  · rw [sub_add_cancel]
    exact huF ζ hζ hζt
  · rw [e] at h
    exact hN ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **The defect along the pre-glued pair of pants tends to zero.** Under the hypotheses of the
end estimate, beyond the height `T₀`, there is `δ R → 0` such that for all large `R`, at every
point `ζ` of the end chart with `ζ.1 ≥ R / 2` and `ζ.2 ∈ [0, 1]`, the defect term of the change of
coordinates along the pre-glued pair of pants is controlled by `δ R`. -/
private theorem exists_tendsto_eventually_forall_exists_mul_norm_floerOperator_le
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q)))
    {q : Puncture} {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : ℝ → V → AlmostComplexStructure V} {T₀ : ℝ} (hT₀ : 0 ≤ T₀)
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hx₂ : ContDiff ℝ 2 x) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ContDiffAt ℝ 2 u (positiveEndChart q ζ))
    (huF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ζ.2 ∈ Icc (0 : ℝ) 1 → ω.floerOperator
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ positiveEndHamiltonian H q p.2) (u ∘ positiveEndChart q) ζ = 0)
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hux' : TendstoUniformlyOn (fun s t ↦ endExtension q T₀ x u (s, t)) x atTop (Icc 0 1))
    (hvx' : TendstoUniformlyOn (fun s t ↦ v (s, t)) x atBot (Icc 0 1)) :
    ∃ δ : ℝ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ R in atTop, ∀ ζ : ℝ × ℝ, R / 2 ≤ ζ.1 →
      ζ.2 ∈ Icc (0 : ℝ) 1 → ∃ M B : ℝ,
      ‖fderiv ℝ (fun y ↦ (J (positiveEndChart q ζ) y).toLinearMap.toContinuousLinearMap)
        (preglueEnd q x u v R (positiveEndChart q ζ))‖ ≤ M ∧
      ‖(J (positiveEndChart q ζ)
        (preglueEnd q x u v R (positiveEndChart q ζ))).toLinearMap.toContinuousLinearMap‖
          ≤ B ∧
      M * (1 + B) * ‖ω.floerOperator
          (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2)
          (preglueEnd q x u v R ∘ positiveEndChart q) ζ‖ ≤ δ R := by
  -- The Floer operator of the pre-glued map in the chart is exponentially small.
  obtain ⟨CF, hCF⟩ := ω.exists_eventually_norm_floerOperator_preglueEnd_comp_le q
    (J := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap)
    (H := positiveEndHamiltonian H q) (T := T₀) (contDiff_uncurry_positiveEndHamiltonian (hHs q))
    hJe.continuous hx hxp hκ ((eventually_ge_atTop T₀).mono fun s hs t _ ↦
      ((hu (s, t) hs).differentiableAt two_ne_zero).comp _
        ((contDiff_positiveEndChart q 1).differentiable one_ne_zero _))
    hux hdux (fun z hz ↦ huF z (le_of_lt hz.1) hz.2)
    (.of_forall fun _ _ _ ↦ (hv.differentiable two_ne_zero) _) hvx hdvx hvp fun z _ ↦ hvF z
  -- Bounds for `J_q(t)` and its target derivative near the orbit, and the neck closeness.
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
    hζt hM₀ hB₀ (by positivity) hMB (fun hN ↦ ⟨norm_preglueEnd_positiveEndChart_sub_le hT₀ hxp
      hvp hS₁ hS₂ hRS₁ hRS₂ (by linarith) hN hζt,
      (hCFR ζ ⟨hT₀ζ, hζt⟩).trans (by gcongr; exact le_max_left _ _)⟩)
    (floerOperator_preglueEnd_comp_positiveEndChart_eq_zero ω (by linarith) hxp hvp huF hvF
      hT₀ζ.le hζt)

/-! ### The end estimate along the pre-glued pair of pants -/

/-- **The end estimate of the formal adjoint along the pre-glued pair of pants.** Let `H_q` be
jointly `C²` period-one Hamiltonians, and let `(J, K_s, K_t)` be Floer data on `S = ℂ ∖ {0, 1}`,
with `J` `C¹` on `S × V`, which far out on the end `q`, beyond the height `R₁`, are a `C²` family
of structures `J_q(t)` and the pair-of-pants perturbation of `H`. Let `x` be a one-periodic orbit
of the positive end Hamiltonian `H'_q`. Let `u` be a map on `S` which is `C²` and solves the Floer
equation beyond `R₁` on the end `q`, and let `v` be a `C²` Floer cylinder for `J_q(t)` and
`H'_q(t) dt`, of period one in `t`. Suppose that `u ∘ φ'_q` converges to `x` in `C¹` at the
exponential rate `κ > 0` as `s → ∞`, and `v` as `s → -∞`, and that the formal adjoint `D^*_v`
satisfies the injectivity estimate `‖η‖²_{W^{1,2}} ≤ Cv ‖D^*_v η‖²_{L²}` on `C²` covector fields of
period one in `t` vanishing outside a strip. Then for every large gluing parameter `R`, every
`C²` covector field `η` with compact support in the part `±s > R / 2` of the end `q` satisfies

`∫_{(0, ∞) × [0, 1]} (‖∂s η'‖² + ‖∂t η'‖² + ‖η'‖²) ≤ 64 π² Cv ∫ |z - c_q|² ‖D^*_{w_R} η (z)‖²`

for the formal adjoint `D^*_{w_R}` of the linearized Floer operator of the data `(J, K_s, K_t)`
along the pre-glued map `w_R = preglueEnd q x u v R`, where
`η' = η (φ'_q ·) ∘ (a + b J)` is `η` read in the end chart as a `(0, 1)`-form
(`TauCeti.Floer.covectorPullback`) and `c_q` is the center of the end. The constant does not
depend on `R`. -/
theorem
eventually_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_preglueEnd
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) (q : Puncture)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → ContDiffAt ℝ 2 u (positiveEndChart q ζ))
    (hF : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ))) (ω.perturbedFDeriv
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * Real.exp (κ * s))
    {Cv : ℝ} (hCv : 0 ≤ Cv)
    (hestv : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          Cv * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ positiveEndHamiltonian H q p.2) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ {z | z ∈ thricePuncturedSphereReal ∧ R / 2 < (positiveEndCoord q z).1} →
      ∫ ζ in Ioi 0 ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (positiveEndChart q)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (preglueEnd q x u v R)
          η) ζ ≤
        64 * Real.pi ^ 2 * Cv * ∫ z, ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ ^ 2 *
          ‖ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
            Ks Kt (preglueEnd q x u v R) η z‖ ^ 2 := by
  -- Work beyond the height `T₀ = max R₁ 2`.
  set T₀ := max R₁ 2
  have hT₀ : R₁ ≤ T₀ := le_max_left _ _
  have hJeq' (ζ : ℝ × ℝ) (h : T₀ ≤ ζ.1) := hJeq ζ (hT₀.trans h)
  have hu' (ζ : ℝ × ℝ) (h : T₀ ≤ ζ.1) := hu ζ (hT₀.trans h)
  have hH₂ := contDiff_uncurry_positiveEndHamiltonian (hHs q)
  have hx₂ : ContDiff ℝ 2 x := by
    have hX : ContDiff ℝ (1 : ℕ∞) (uncurry fun t y ↦
        ω.hamiltonianVectorField (positiveEndHamiltonian H q t) y) := by
      exact_mod_cast ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH₂
    exact (contDiff_succ_of_hasDerivAt hX hx).of_le (by norm_num)
  -- The convergence of the extension of `u ∘ φ'_q`, and of `v`, uniformly in `t ∈ [0, 1]`.
  have hκe : Tendsto (fun s ↦ C * Real.exp (κ * s)) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hκ)).const_mul C
  obtain ⟨hux_ext, hdux_ext⟩ := tendstoUniformlyOn_endExtension ω (R₁ := T₀) hκ hux hdux
  have hvx' := tendstoUniformlyOn_of_dist_le hκe
    (hvx.mono fun s hs t ht ↦ (dist_eq_norm _ _).trans_le (hs t ht))
  have hdvx' := tendstoUniformlyOn_of_dist_le hκe (hdvx.mono fun s hs t ht ↦
    (dist_eq_norm _ _).trans_le
      (((fderiv ℝ _ _).norm_apply_stdComplexLineImag_sub_le _).trans (hs t ht)))
  -- The estimate on the far side of the neck of the pre-glued cylinder.
  have hhalf :=
    ω.eventually_setIntegral_sobolev_le_mul_setIntegral_floerLinearizationAdjoint_preglue_far
    (J := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap)
    (H := positiveEndHamiltonian H q) (hJe.of_le one_le_two) hH₂ hx
    ((contDiff_endExtension hx₂ hu').of_le one_le_two) (hv.of_le one_le_two) hux_ext hdux_ext
    hvx' hdvx' hCv hestv
  -- The defect of the change of coordinates along the pre-glued map tends to zero.
  obtain ⟨δ, hδ, hdef⟩ := exists_tendsto_eventually_forall_exists_mul_norm_floerOperator_le ω hHs
    (zero_le_two.trans (le_max_right _ _)) hJe hJeq' hx hx₂ hxp hu'
    (fun ζ hζ _ ↦ floerOperator_comp_positiveEndChart_eq_zero (ω := ω)
      (K := pairOfPantsPerturbation H) (T₀ := 2)
      (fun r w y hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw y) hH
      (fun r t ↦ ((hHs r).differentiable two_ne_zero).comp
        ((differentiable_const t).prodMk differentiable_id)) ((le_max_right _ _).trans hζ)
      (hJeq' ζ hζ) ((hu' ζ hζ).differentiableAt two_ne_zero) (hF ζ (hT₀.trans hζ)))
    hv hvp hvF hκ hux hdux hvx hdvx hux_ext hvx'
  have hδ' : Tendsto (fun R ↦ 32 * Cv * δ R ^ 2) atTop (𝓝 0) := by
    simpa using (hδ.pow 2).const_mul (32 * Cv)
  filter_upwards [hhalf, hdef, hδ'.eventually (ge_mem_nhds one_pos),
    eventually_gt_atTop (2 * (T₀ + 1))] with R hhalfR hdefR hδR hR η hη hηc hηR
  exact setIntegral_covectorPullback_le_of_preglueEnd ω hH hHs (le_max_right _ _) hJ hJe
    hJeq' (fun z hz h ↦ hK z hz (hT₀.trans h)) hx₂ hxp hu' hv hvp hR hCv hδR hhalfR hdefR hη hηc hηR

end TauCeti.SymplecticForm
