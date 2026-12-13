/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Complex.HolomorphicFunctions.Lp.Removable
import TauCeti.Analysis.Complex.Wirtinger.Similarity.Basic

/-!
# Liouville's theorem for fields that are holomorphic up to a real exponential factor

Let `F` be a complex inner product space, `g : ℂ → ℝ` a differentiable function with derivative
`g'`, and `ξ : ℂ → F` a real-differentiable field solving the Cauchy–Riemann equation twisted by
`g`,

`∂ₓ ξ + i ∂_y ξ = (∂ₓ g) ξ + (∂_y g) (i ξ)`,

that is `∂_{\bar z} ξ = (∂_{\bar z} g) ξ`. Then `ξ = e^g θ` for a holomorphic `θ`: for every
vector `v` the function `w ↦ e^{-g(w)} ⟪v, ξ(w)⟫` is holomorphic
(`TauCeti.HolomorphicFunctions.differentiableAt_exp_neg_mul_inner`): `e^{-g}` is the integrating
factor of the scalar similarity principle
(`TauCeti.differentiableAt_exp_neg_mul_of_conjWirtingerDeriv_apply_one_eq_mul`), applied to the
components `⟪v, ξ⟫`. Linearized Floer operators of
quadratic Hamiltonians `(c / 2) ‖y‖²` with the complex structure `i` take this form along the
constant map `0`: their zeroth-order coefficient is multiplication by the complex scalar
`-(∂ₓ g + i ∂_y g)` for an exponent `g` built from the slopes `c` and the longitudinal coordinates
of the ends.

Combined with Liouville's theorem in weighted `L²` off a finite set
(`TauCeti.HolomorphicFunctions.eqOn_zero_of_integrableOn_sq_norm_div_one_add_norm_sq`), this gives a
vanishing theorem: if `ξ` solves the twisted equation off a finite set `S` and
`e^{-2g} ‖ξ‖² / (1 + |w|)²` is integrable off `S`, then `ξ` vanishes off `S`
(`TauCeti.HolomorphicFunctions.eqOn_zero_of_integrableOn_exp_mul_sq_norm_div_one_add_norm_sq`).

## Main results

* `TauCeti.HolomorphicFunctions.differentiableAt_exp_neg_mul_inner`: the `e^{-g}`-weighted
  components of a solution of `∂_{\bar z} ξ = (∂_{\bar z} g) ξ` are holomorphic.
* `TauCeti.HolomorphicFunctions.eqOn_zero_of_integrableOn_exp_mul_sq_norm_div_one_add_norm_sq`:
  the vanishing theorem in weighted `L²`, with its form in the real coordinates `ℝ × ℝ ≃ ℂ`
  `HolomorphicFunctions.eqOn_zero_preimage_of_integrableOn_exp_mul_sq_norm_div_one_add_norm_sq`.
* `HolomorphicFunctions.eqOn_zero_preimage_of_integrableOn_mul_sq_norm_of_exp_le`: the same for
  `ξ` square integrable for a weight `ρ` with `e^{-2g} ≤ K (1 + |w|)² ρ`, the form in which the
  quadratic model operators of Floer theory use it.

## References

* I. N. Vekua, *Generalized Analytic Functions*, Chapter I, on the similarity principle.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, where
  the linearized operators of quadratic Hamiltonians serve as models for the index.
-/

public section

open Complex Set MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace

namespace TauCeti.HolomorphicFunctions

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **The weighted components of a solution of `∂_{\bar z} ξ = (∂_{\bar z} g) ξ` are
holomorphic.** Let `g : ℂ → ℝ` have derivative `g'` at `w`, and let `ξ : ℂ → F` be
real-differentiable at `w` with `∂ₓ ξ + i ∂_y ξ = g'(1) ξ + g'(i) (i ξ)` there. Then for every
vector `v` the function `w ↦ e^{-g(w)} ⟪v, ξ(w)⟫` is complex differentiable at `w`. -/
theorem differentiableAt_exp_neg_mul_inner {g : ℂ → ℝ} {g' : ℂ →L[ℝ] ℝ} {ξ : ℂ → F} {w : ℂ}
    (hg : HasFDerivAt g g' w) (hξ : DifferentiableAt ℝ ξ w)
    (hD : fderiv ℝ ξ w 1 + I • fderiv ℝ ξ w I = g' 1 • ξ w + g' I • (I • ξ w)) (v : F) :
    DifferentiableAt ℂ (fun w ↦ (Real.exp (-g w) : ℂ) * ⟪v, ξ w⟫_ℂ) w := by
  set L : F →L[ℝ] ℂ := (innerSL ℂ v).restrictScalars ℝ
  have hL : HasFDerivAt (fun w ↦ L (ξ w)) (L ∘L fderiv ℝ ξ w) w :=
    L.hasFDerivAt.comp w hξ.hasFDerivAt
  have hG : HasFDerivAt (fun w ↦ (g w : ℂ)) (ofRealCLM ∘L g') w :=
    ofRealCLM.hasFDerivAt.comp w hg
  -- `⟪v, ξ⟫` solves the scalar equation `∂_{\bar z} f = (∂_{\bar z} g) f`, read through the complex
  -- linear form `⟪v, ·⟫`, so `e^{-g}` is an integrating factor.
  have h := differentiableAt_exp_neg_mul_of_conjWirtingerDeriv_apply_one_eq_mul
    (a := fun w ↦ conjWirtingerDeriv (fun w ↦ (g w : ℂ)) w 1) hG.differentiableAt
    hL.differentiableAt rfl ?_
  · simpa only [L, ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp] using h
  have hv := congrArg (innerSL ℂ v) hD
  simp only [← Complex.coe_smul, map_add, map_smul, innerSL_apply_apply, smul_eq_mul] at hv
  rw [conjWirtingerDeriv_apply, conjWirtingerDeriv_apply, hG.fderiv, hL.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ofRealCLM_apply, L,
    ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply, smul_eq_mul, mul_one]
  linear_combination 2⁻¹ * hv

/-- **Vanishing of square-integrable solutions of `∂_{\bar z} ξ = (∂_{\bar z} g) ξ`.** Let `S ⊆ ℂ`
be finite, let `g : ℂ → ℝ` have derivative `g' w` at every `w ∉ S`, and let `ξ : ℂ → F` be
real-differentiable off `S` with `∂ₓ ξ + i ∂_y ξ = g'(1) ξ + g'(i) (i ξ)` there. If
`e^{-2g} ‖ξ‖² / (1 + |w|)²` is integrable off `S`, then `ξ` vanishes off `S`: Liouville's theorem
in weighted `L²` applies to the holomorphic functions `e^{-g} ⟪ξ(z), ξ⟫`. -/
theorem eqOn_zero_of_integrableOn_exp_mul_sq_norm_div_one_add_norm_sq
    {S : Set ℂ} (hS : S.Finite) {g : ℂ → ℝ} {g' : ℂ → ℂ →L[ℝ] ℝ}
    (hg : ∀ w ∉ S, HasFDerivAt g (g' w) w) {ξ : ℂ → F} (hξ : ∀ w ∉ S, DifferentiableAt ℝ ξ w)
    (hD : ∀ w ∉ S, fderiv ℝ ξ w 1 + I • fderiv ℝ ξ w I = g' w 1 • ξ w + g' w I • (I • ξ w))
    (hi : IntegrableOn (fun w ↦ Real.exp (-(2 * g w)) * ‖ξ w‖ ^ 2 / (1 + ‖w‖) ^ 2) Sᶜ) :
    EqOn ξ 0 Sᶜ := by
  have hm : MeasurableSet Sᶜ := hS.isClosed.isOpen_compl.measurableSet
  intro z hz
  set f := fun w : ℂ ↦ (Real.exp (-g w) : ℂ) * ⟪ξ z, ξ w⟫_ℂ
  have hf : DifferentiableOn ℂ f Sᶜ := fun w hw ↦
    (differentiableAt_exp_neg_mul_inner (hg w hw) (hξ w hw) (hD w hw) (ξ z)).differentiableWithinAt
  -- `f` is square integrable for the weight `(1 + |w|)⁻²`.
  have hint : IntegrableOn (fun w ↦ ‖f w‖ ^ 2 / (1 + ‖w‖) ^ 2) Sᶜ := by
    refine (hi.const_mul (‖ξ z‖ ^ 2)).mono'
      (((hf.continuousOn.norm.pow 2).div
        (by fun_prop : Continuous fun w : ℂ ↦ (1 + ‖w‖) ^ 2).continuousOn
        fun w _ ↦ by positivity).aestronglyMeasurable hm) ?_
    refine (ae_restrict_iff' hm).2 (Filter.Eventually.of_forall fun w _ ↦ ?_)
    have hexp : Real.exp (-g w) ^ 2 = Real.exp (-(2 * g w)) := by
      rw [← Real.exp_natCast_mul]
      ring_nf
    have hf2 : ‖f w‖ ^ 2 ≤ ‖ξ z‖ ^ 2 * (Real.exp (-(2 * g w)) * ‖ξ w‖ ^ 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, hexp,
        mul_left_comm, ← mul_pow]
      gcongr
      exact norm_inner_le_norm _ _
    rw [Real.norm_of_nonneg (by positivity), ← mul_div_assoc]
    gcongr
  have h0 := eqOn_zero_of_integrableOn_sq_norm_div_one_add_norm_sq hS hf hint hz
  simp only [f, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero, Real.exp_ne_zero, false_or,
    inner_self_eq_zero] at h0
  exact h0

/-- **Vanishing of square-integrable solutions of `∂_{\bar z} ξ = (∂_{\bar z} g) ξ`, in real
coordinates.** The form of `eqOn_zero_of_integrableOn_exp_mul_sq_norm_div_one_add_norm_sq` for a
field `ξ` on `ℂ` read in the real coordinates `ℝ × ℝ ≃ ℂ` (`Complex.equivRealProdCLM`), with the
derivatives `∂ₓ ξ = dξ(1, 0)` and `∂_y ξ = dξ(0, 1)`. -/
theorem eqOn_zero_preimage_of_integrableOn_exp_mul_sq_norm_div_one_add_norm_sq
    {S : Set ℂ} (hS : S.Finite) {g : ℂ → ℝ} {g' : ℂ → ℂ →L[ℝ] ℝ}
    (hg : ∀ w ∉ S, HasFDerivAt g (g' w) w) {ξ : ℝ × ℝ → F}
    (hξ : ∀ z, equivRealProdCLM.symm z ∉ S → DifferentiableAt ℝ ξ z)
    (hD : ∀ z, equivRealProdCLM.symm z ∉ S → fderiv ℝ ξ z (1, 0) + I • fderiv ℝ ξ z (0, 1) =
      g' (equivRealProdCLM.symm z) 1 • ξ z + g' (equivRealProdCLM.symm z) I • (I • ξ z))
    (hi : IntegrableOn (fun z ↦ Real.exp (-(2 * g (equivRealProdCLM.symm z))) * ‖ξ z‖ ^ 2 /
      (1 + ‖equivRealProdCLM.symm z‖) ^ 2) (equivRealProdCLM.symm ⁻¹' Sᶜ)) :
    EqOn ξ 0 (equivRealProdCLM.symm ⁻¹' Sᶜ) := by
  -- Read the field in the complex coordinate, with its derivatives in the directions `1` and `i`.
  have hξ' (w : ℂ) (hw : w ∉ S) : HasFDerivAt (fun w ↦ ξ (equivRealProdCLM w))
      (fderiv ℝ ξ (equivRealProdCLM w) ∘L (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)) w :=
    (hξ _ (by rwa [ContinuousLinearEquiv.symm_apply_apply])).hasFDerivAt.comp w
      equivRealProdCLM.hasFDerivAt
  have hpre : equivRealProdCLM ⁻¹' (equivRealProdCLM.symm ⁻¹' Sᶜ) = Sᶜ := by
    ext w
    simp
  have h0 := eqOn_zero_of_integrableOn_exp_mul_sq_norm_div_one_add_norm_sq hS hg
    (fun w hw ↦ (hξ' w hw).differentiableAt) (fun w hw ↦ ?_) ?_
  · intro z hz
    simpa using h0 (x := equivRealProdCLM.symm z) hz
  · have h := hD (equivRealProdCLM w) (by rwa [ContinuousLinearEquiv.symm_apply_apply])
    have he1 : equivRealProdCLM (1 : ℂ) = (1, 0) := by simp [equivRealProdCLM_apply]
    have heI : equivRealProdCLM I = (0, 1) := by simp [equivRealProdCLM_apply]
    rw [ContinuousLinearEquiv.symm_apply_apply] at h
    rw [(hξ' w hw).fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, he1, heI]
    exact h
  -- The integrability hypothesis, transported along `ℝ × ℝ ≃ ℂ`.
  have h := (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
    equivRealProdCLM.toHomeomorph.measurableEmbedding).2 hi
  have he : ⇑Complex.measurableEquivRealProd = ⇑equivRealProdCLM := by
    funext w
    simp [Complex.measurableEquivRealProd_apply, equivRealProdCLM_apply]
  rw [he, hpre] at h
  refine h.congr_fun (fun w _ ↦ ?_) hS.isClosed.isOpen_compl.measurableSet
  simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- **Vanishing of solutions of `∂_{\bar z} ξ = (∂_{\bar z} g) ξ` square integrable for a dominating
weight, in real coordinates.** Let `ξ`, read in the real coordinates `ℝ × ℝ ≃ ℂ`, solve the
equation of `eqOn_zero_preimage_of_integrableOn_exp_mul_sq_norm_div_one_add_norm_sq` off a finite
set `S`. If `e^{-2g(w)} ≤ K (1 + |w|)² ρ` off `S` and `ρ ‖ξ‖²` is integrable off `S`, then `ξ`
vanishes off `S`: `e^{-2g} ‖ξ‖² / (1 + |w|)²` is dominated by `K ρ ‖ξ‖²`. -/
theorem eqOn_zero_preimage_of_integrableOn_mul_sq_norm_of_exp_le
    {S : Set ℂ} (hS : S.Finite) {g : ℂ → ℝ} {g' : ℂ → ℂ →L[ℝ] ℝ}
    (hg : ∀ w ∉ S, HasFDerivAt g (g' w) w) {ξ : ℝ × ℝ → F}
    (hξ : ∀ z, equivRealProdCLM.symm z ∉ S → DifferentiableAt ℝ ξ z)
    (hD : ∀ z, equivRealProdCLM.symm z ∉ S → fderiv ℝ ξ z (1, 0) + I • fderiv ℝ ξ z (0, 1) =
      g' (equivRealProdCLM.symm z) 1 • ξ z + g' (equivRealProdCLM.symm z) I • (I • ξ z))
    {ρ : ℝ × ℝ → ℝ} {K : ℝ}
    (hρ : ∀ z, equivRealProdCLM.symm z ∉ S → Real.exp (-(2 * g (equivRealProdCLM.symm z))) ≤
      K * (1 + ‖equivRealProdCLM.symm z‖) ^ 2 * ρ z)
    (hi : IntegrableOn (fun z ↦ ρ z * ‖ξ z‖ ^ 2) (equivRealProdCLM.symm ⁻¹' Sᶜ)) :
    EqOn ξ 0 (equivRealProdCLM.symm ⁻¹' Sᶜ) := by
  have hU : IsOpen (equivRealProdCLM.symm ⁻¹' Sᶜ) :=
    hS.isClosed.isOpen_compl.preimage equivRealProdCLM.symm.continuous
  refine eqOn_zero_preimage_of_integrableOn_exp_mul_sq_norm_div_one_add_norm_sq hS hg hξ hD ?_
  have hgc : ContinuousOn (fun z ↦ g (equivRealProdCLM.symm z)) (equivRealProdCLM.symm ⁻¹' Sᶜ) :=
    fun z hz ↦ ((hg _ hz).continuousAt.comp
      equivRealProdCLM.symm.continuous.continuousAt).continuousWithinAt
  have hξc : ContinuousOn ξ (equivRealProdCLM.symm ⁻¹' Sᶜ) := fun z hz ↦
    (hξ z hz).continuousAt.continuousWithinAt
  refine (hi.const_mul K).mono' ((((hgc.const_mul 2).neg.rexp.mul (hξc.norm.pow 2)).div
    (by fun_prop : Continuous fun z : ℝ × ℝ ↦ (1 + ‖equivRealProdCLM.symm z‖) ^ 2).continuousOn
    fun _ _ ↦ by positivity).aestronglyMeasurable hU.measurableSet) ?_
  refine (ae_restrict_iff' hU.measurableSet).2 (Filter.Eventually.of_forall fun z hz ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  calc Real.exp (-(2 * g (equivRealProdCLM.symm z))) * ‖ξ z‖ ^ 2
      ≤ K * (1 + ‖equivRealProdCLM.symm z‖) ^ 2 * ρ z * ‖ξ z‖ ^ 2 := by
        gcongr
        exact hρ z hz
    _ = K * (ρ z * ‖ξ z‖ ^ 2) * (1 + ‖equivRealProdCLM.symm z‖) ^ 2 := by ring

end TauCeti.HolomorphicFunctions
