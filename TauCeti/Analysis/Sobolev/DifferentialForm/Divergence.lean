/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.DifferentialForm.Duality
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import TauCeti.Analysis.Distribution.TestFunction.Postcomp
import TauCeti.Analysis.InnerProductSpace.Dual

/-!
# Weak divergence as exterior differentiation

On an oriented real inner product space of dimension `k + 1`, a vector field `g` determines the
`k`-form `⋆g♭`, where `g♭` is the one-form `⟪g, ·⟫`. The weak equation `d(⋆g♭) = f vol` is
equivalent to `TauCeti.HasWeakDivergenceOn μ Ω g f`. In particular it makes sense even when
individual coefficients of the field have no weak derivatives. When the field does have a
weak Fréchet derivative, its trace is the coefficient of the volume form.

The equivalence specializes
`Orientation.hasWeakExtDerivOn_covectorHodgeStar_iff_integral_inner_extDeriv`
to test forms of degree zero. The sign comes from `δg♭ = -div g`. Both weak equations use the
same measure, which for ordinary distributional divergence is an additive Haar measure.
-/

public section

noncomputable section

open Module MeasureTheory TopologicalSpace TestFunction ContinuousAlternatingMap
open TauCeti TauCeti.Covector InnerProductSpace
open scoped Distributions Gradient RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] {μ : Measure V} {Ω : Opens V} {g : V → V} {f : V → ℝ}

namespace TauCeti

-- Every test zero-form comes from a scalar test, and its exterior derivative pairs with
-- the metric dual of g by evaluating the scalar derivative on g.
private theorem integral_inner_extDeriv_iff_integral_inner_gradient :
    (∀ ψ : 𝓓(Ω, V [⋀^Fin 0]→L[ℝ] ℝ),
      ∫ x, ⟪toCovector (extDerivCLM ψ x),
        toCovector (ofSubsingleton ℝ V ℝ (0 : Fin 1) (innerSL ℝ (g x)))⟫ ∂μ =
      ∫ x, ⟪toCovector (ψ x), -toCovector (constOfIsEmpty ℝ V (Fin 0) (f x))⟫ ∂μ) ↔
    ∀ φ : 𝓓(Ω, ℝ), ∫ x, ⟪g x, ∇ (φ : V → ℝ) x⟫ ∂μ = -∫ x, φ x * f x ∂μ := by
  let e := postcompCLE (Ω := Ω) (n := ⊤) (constOfIsEmptyLIE ℝ V ℝ (Fin 0)).toContinuousLinearEquiv
  rw [e.surjective.forall]
  refine forall_congr' fun φ ↦ ?_
  have he : ⇑(e φ) = fun x ↦ constOfIsEmpty ℝ V (Fin 0) (φ x) := by
    funext x
    simp only [e, postcompCLE_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      constOfIsEmptyLIE_apply]
  simp only [extDerivCLM_apply, he, extDeriv_constOfIsEmpty, inner_neg_right, integral_neg,
    inner_eq_alternatingFormInner, alternatingFormInner_zero_apply _ _ Fin.elim0,
    inner_gradient_right]
  simp_rw [alternatingFormInner_comm _ (ofSubsingleton ℝ V ℝ (0 : Fin 1) (innerSL ℝ (g _))),
    alternatingFormInner_ofSubsingleton_innerSL]
  simp

variable [OpensMeasurableSpace V] {k : ℕ} [Fact (finrank ℝ V = k + 1)]

/-- **Weak divergence in degree one below the dimension.** A vector field `g` has weak
divergence `f` exactly when the Hodge star of its metric dual has weak exterior derivative
`f vol`. Either side includes local integrability of both data. -/
theorem _root_.Orientation.hasWeakExtDerivOn_covectorHodgeStar_iff_hasWeakDivergenceOn
    (o : Orientation ℝ V (Fin (k + 1))) :
    HasWeakExtDerivOn μ Ω (fun x ↦ o.covectorHodgeStar (k := 1) (l := k)
      (by rw [add_comm]; exact (Fact.out : finrank ℝ V = k + 1).symm)
      (toCovector (ofSubsingleton ℝ V ℝ (0 : Fin 1) (innerSL ℝ (g x)))))
      (fun x ↦ f x • toCovector o.volumeFormL) ↔ HasWeakDivergenceOn μ Ω g f := by
  have hn := (Fact.out : finrank ℝ V = k + 1).symm
  have h1 : 0 + 1 + k = finrank ℝ V := by omega
  have h0 : 0 + (k + 1) = finrank ℝ V := by omega
  let flat : V ≃L[ℝ] Covector V 1 :=
    ((toDual ℝ V).toContinuousLinearEquiv.trans
      (ofSubsingletonLIE (0 : Fin 1)).toContinuousLinearEquiv).trans (ofCovectorL V 1).symm
  let scalar := (constOfIsEmptyLIE ℝ V ℝ (Fin 0)).toContinuousLinearEquiv.trans
    (ofCovectorL V 0).symm
  have hflat (v : V) : flat v = toCovector (ofSubsingleton ℝ V ℝ (0 : Fin 1) (innerSL ℝ v)) := by
    simp only [flat, ContinuousLinearEquiv.trans_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, toDual_eq_innerSL, ofSubsingletonLIE_apply,
      ofCovectorL_symm_apply]
  have hscalar (r : ℝ) : scalar r = toCovector (constOfIsEmpty ℝ V (Fin 0) r) := by
    simp only [scalar, ContinuousLinearEquiv.trans_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, constOfIsEmptyLIE_apply,
      ofCovectorL_symm_apply]
  have hvol (r : ℝ) : o.covectorHodgeStar h0 (scalar r) = r • toCovector o.volumeFormL := by
    rw [hscalar, o.covectorHodgeStar_toCovector, o.formHodgeStar_constOfIsEmpty, toCovector_smul]
  -- In degree one the codifferential of g♭ is the zero-form with coefficient -f.
  have htest (hg : LocallyIntegrableOn g Ω μ) (hf : LocallyIntegrableOn f Ω μ) :=
    o.hasWeakExtDerivOn_covectorHodgeStar_iff_integral_inner_extDeriv h1
      (flat.toContinuousLinearMap.locallyIntegrableOn_comp hg)
      (scalar.toContinuousLinearMap.locallyIntegrableOn_comp hf).neg
  simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, Pi.neg_apply, Nat.zero_add,
    pow_one, neg_one_smul, map_neg, neg_neg, hvol] at htest
  simp only [hflat, hscalar, integral_inner_extDeriv_iff_integral_inner_gradient] at htest
  rw [hasWeakDivergenceOn_iff]
  constructor
  · intro h
    -- Recover local integrability on compact subsets by undoing the fibre equivalences.
    have hli : LocallyIntegrableOn (fun x ↦ o.covectorHodgeStar h1 (flat (g x))) Ω μ ∧
        LocallyIntegrableOn (fun x ↦ o.covectorHodgeStar h0 (scalar (f x))) Ω μ := by
      simp only [hflat, hvol]
      exact ⟨h.locallyIntegrableOn, h.locallyIntegrableOn_deriv⟩
    have hgf : LocallyIntegrableOn g Ω μ ∧ LocallyIntegrableOn f Ω μ := by
      simpa only [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed, IntegrableOn,
        LinearIsometryEquiv.integrable_comp_iff, ContinuousLinearEquiv.integrable_comp_iff]
        using hli
    exact ⟨hgf.1, hgf.2, (htest hgf.1 hgf.2).mp h⟩
  · rintro ⟨hg, hf, h⟩
    exact (htest hg hf).mpr h

/-- If `G` is a weak Fréchet derivative of `g`, then `d(⋆g♭) = tr(G) vol` weakly. -/
theorem HasWeakFDerivOn.hasWeakExtDerivOn_covectorHodgeStar {G : V → V →L[ℝ] V}
    (hg : HasWeakFDerivOn μ Ω g G) (o : Orientation ℝ V (Fin (k + 1))) :
    HasWeakExtDerivOn μ Ω (fun x ↦ o.covectorHodgeStar (k := 1) (l := k)
      (by rw [add_comm]; exact (Fact.out : finrank ℝ V = k + 1).symm)
      (toCovector (ofSubsingleton ℝ V ℝ (0 : Fin 1) (innerSL ℝ (g x)))))
      (fun x ↦ LinearMap.trace ℝ V (G x) • toCovector o.volumeFormL) :=
  o.hasWeakExtDerivOn_covectorHodgeStar_iff_hasWeakDivergenceOn.mpr hg.hasWeakDivergenceOn

end TauCeti
