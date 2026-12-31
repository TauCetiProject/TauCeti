/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# One-dimensional divergence in Lᵖ

A unit coordinate identifies the graph of weak divergence with the graph of
the weak gradient of a scalar Sobolev function. This allows scalar interpolation
estimates to control the divergence of fields on intervals.
-/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal Gradient RealInnerProductSpace

open TauCeti

namespace LinearIsometryEquiv

/-- In a one-dimensional space with unit coordinate `e`, a field has weak divergence
`g` exactly when its scalar coordinate is Sobolev with gradient `e ∘ g`. -/
theorem hasWeakDivergenceOn_iff_exists_w1p {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : Lp E p (μ.restrict Ω)} {g : Lp ℝ p (μ.restrict Ω)} (e : ℝ ≃ₗᵢ[ℝ] E) :
    HasWeakDivergenceOn μ Ω u g ↔ ∃ v : W1p μ Ω p,
      e.compLpₗᵢ p (μ.restrict Ω) (W1p.value v) = u ∧
      W1p.gradient v = e.compLpₗᵢ p (μ.restrict Ω) g := by
  have := e.toLinearEquiv.finiteDimensional
  let F := e.compLpₗᵢ p (μ.restrict Ω)
  have he (a : ℝ) : a • e 1 = e a := by rw [← map_smul, smul_eq_mul, mul_one]
  have hu (w : Lp ℝ p (μ.restrict Ω)) :
      F w =ᵐ[μ.restrict Ω] fun x ↦ w x • e 1 := by
    simp only [he]
    exact e.coeFn_compLpₗᵢ w
  have hg : (fun x ↦ innerSL ℝ (F g x) (e 1)) =ᵐ[μ.restrict Ω] g := by
    filter_upwards [e.coeFn_compLpₗᵢ g] with x hx
    simp only [F, hx, innerSL_apply_apply, LinearIsometryEquiv.inner_map_map, Real.inner_apply,
      mul_one]
  constructor
  · let w := F.symm u
    have hw : F w = u := F.apply_symm_apply u
    intro h
    rw [← hw] at h
    have hd : HasWeakLineDerivOn μ Ω w g (e 1) := by
      refine hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance,
        Lp.locallyIntegrableOn w Fact.out, h.locallyIntegrableOn_divergence, fun φ ↦ ?_⟩
      have hφ := φ.contDiff.differentiable (by simp)
      simpa [real_inner_smul_left, inner_gradient_right, (hφ _).lineDeriv_eq_fderiv, mul_comm]
        using (h.congr_ae (hu w) .rfl).integral_inner_gradient_eq_neg_integral_mul φ
    have hD : HasWeakFDerivOn μ Ω w (fun x ↦ innerSL ℝ (F g x)) := by
      apply ((Module.Basis.singleton Unit ℝ).map e.toLinearEquiv).hasWeakFDerivOn_of_forall
        hd.locallyIntegrableOn
      intro i
      simpa only [Module.Basis.map_apply, Module.Basis.singleton_apply,
        LinearIsometryEquiv.coe_toLinearEquiv] using hd.congr_ae_deriv hg.symm
    exact ⟨W1p.mk w (F g) hD, by rw [W1p.value_mk]; exact hw, W1p.gradient_mk ..⟩
  · rintro ⟨v, rfl, hv⟩
    have hd := (W1p.hasWeakFDerivOn v).hasWeakLineDerivOn (e 1)
    rw [hv] at hd
    exact (hd.congr_ae_deriv hg).hasWeakDivergenceOn_smul_const.congr_ae (hu _).symm .rfl

end LinearIsometryEquiv
