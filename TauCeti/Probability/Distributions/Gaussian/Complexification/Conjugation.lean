/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Complexification.Operator
public import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Real restrictions of operators on Gaussian complexifications

This module lifts the pointwise conjugation API from
`TauCeti.Probability.Distributions.Gaussian.Complexification.Space` to Gaussian-valued `Lp`.
`ContinuousLinearMap.norm_eq_of_ofRealLI_compLpₗᵢ_comm` identifies the norm of an operator
preserving the real copies with that of its real restriction, and
`ContinuousLinearMap.existsUnique_real_restriction_of_map_star` constructs the unique real
restriction of an operator commuting with conjugation. This lets estimates for real operators
and their complex realizations be used with identical constants.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 2.1 and 5.2–5.3.
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped ENNReal

namespace TauCeti.GaussianComplexification

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}

/-- Pointwise real inclusion gives a self-adjoint Bochner class. -/
@[simp] theorem star_ofRealLI_compLpₗᵢ (f : Lp X p μ) :
    star ((ofRealLI (p := p)).compLpₗᵢ p μ f) = (ofRealLI (p := p)).compLpₗᵢ p μ f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star ((ofRealLI (p := p)).compLpₗᵢ p μ f),
    (ofRealLI (p := p)).coeFn_compLpₗᵢ f] with s hs hf
  simp [hs, hf]

/-- A self-adjoint Gaussian-valued Bochner class is the inclusion of its real coordinate. -/
theorem ofRealLI_compLpₗᵢ_reCLM_compLp_of_isSelfAdjoint
    {f : Lp (GaussianComplexification p X) p μ} (hf : IsSelfAdjoint f) :
    (ofRealLI (p := p)).compLpₗᵢ p μ (reCLM.compLp f) = f := by
  have hstar : (star f : Lp (GaussianComplexification p X) p μ) =ᵐ[μ] f := by
    rw [hf.star_eq]
  apply Lp.ext
  filter_upwards [(ofRealLI (p := p)).coeFn_compLpₗᵢ (reCLM.compLp f),
    reCLM.coeFn_compLp f, Lp.coeFn_star f, hstar] with s hr hc hs hf
  rw [hr, hc]
  exact ofRealLI_reCLM_of_isSelfAdjoint (hs.symm.trans hf)

end TauCeti.GaussianComplexification

namespace ContinuousLinearMap

open TauCeti.GaussianComplexification renaming ofRealLI → gaussianReal

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)]
  {X Y S R : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace S] [MeasurableSpace R] {μ : Measure S} {ν : Measure R}

/-- Restricting an operator that intertwines the real inclusions to a Gaussian subspace
is the Gaussian complexification of its real restriction. -/
theorem comp_gaussianLp_subtypeL_eq_gaussianComplexify [SFinite μ] [SFinite ν]
    (T : Lp (GaussianComplexification p X) p μ →L[ℂ]
      Lp (GaussianComplexification p Y) p ν)
    (A : Lp X p μ →L[ℝ] Lp Y p ν)
    (h : ∀ f, T ((gaussianReal (p := p)).compLpₗᵢ p μ f) =
      (gaussianReal (p := p)).compLpₗᵢ p ν (A f))
    (M : Submodule ℝ (Lp X p μ)) :
    T.comp M.gaussianLp.subtypeL = (A.comp M.subtypeL).gaussianComplexify := by
  apply ((A.comp M.subtypeL).eq_gaussianComplexify_iff _).2
  intro f
  simpa only [comp_apply, Submodule.coe_gaussianLpOfRealLI, Submodule.subtypeL_apply] using
    h f.val

/-- Intertwining the real inclusions preserves the operator norm on every Gaussian subspace
and its corresponding real subspace. -/
theorem norm_comp_gaussianLp_subtypeL_of_ofRealLI_compLpₗᵢ_comm [SFinite μ] [SFinite ν]
    (T : Lp (GaussianComplexification p X) p μ →L[ℂ]
      Lp (GaussianComplexification p Y) p ν)
    (A : Lp X p μ →L[ℝ] Lp Y p ν)
    (h : ∀ f, T ((gaussianReal (p := p)).compLpₗᵢ p μ f) =
      (gaussianReal (p := p)).compLpₗᵢ p ν (A f))
    (M : Submodule ℝ (Lp X p μ)) :
    ‖T.comp M.gaussianLp.subtypeL‖ = ‖A.comp M.subtypeL‖ := by
  rw [T.comp_gaussianLp_subtypeL_eq_gaussianComplexify A h M, norm_gaussianComplexify]

/-- An operator on Gaussian-valued Bochner spaces has the same norm as any real operator
with which it intertwines the real inclusions. -/
theorem norm_eq_of_ofRealLI_compLpₗᵢ_comm [SFinite μ] [SFinite ν]
    (T : Lp (GaussianComplexification p X) p μ →L[ℂ]
      Lp (GaussianComplexification p Y) p ν)
    (A : Lp X p μ →L[ℝ] Lp Y p ν)
    (h : ∀ f, T ((gaussianReal (p := p)).compLpₗᵢ p μ f) =
      (gaussianReal (p := p)).compLpₗᵢ p ν (A f)) : ‖T‖ = ‖A‖ := by
  let M : Submodule ℝ (Lp X p μ) := ⊤
  apply le_antisymm
  · refine T.opNorm_le_bound (norm_nonneg A) fun f ↦ ?_
    have hf : f ∈ M.gaussianLp := by simp [M]
    have hb := (T.comp M.gaussianLp.subtypeL).le_opNorm ⟨f, hf⟩
    rw [T.norm_comp_gaussianLp_subtypeL_of_ofRealLI_compLpₗᵢ_comm A h M,
      comp_apply, Submodule.subtypeL_apply] at hb
    have hB : ‖A.comp M.subtypeL‖ ≤ ‖A‖ := (A.opNorm_comp_le M.subtypeL).trans
      (mul_le_of_le_one_right (norm_nonneg A) M.norm_subtypeL_le)
    exact hb.trans (mul_le_mul_of_nonneg_right hB (norm_nonneg f))
  · refine A.opNorm_le_bound (norm_nonneg T) fun f ↦ ?_
    have ht := T.le_opNorm ((gaussianReal (p := p)).compLpₗᵢ p μ f)
    simpa only [h, LinearIsometry.norm_map] using ht

/-- A complex-linear operator commuting with conjugation has a unique real restriction,
and the restriction has exactly the same operator norm. -/
theorem existsUnique_real_restriction_of_map_star [SFinite μ] [SFinite ν]
    (T : Lp (GaussianComplexification p X) p μ →L[ℂ]
      Lp (GaussianComplexification p Y) p ν)
    (hT : ∀ f, T (star f) = star (T f)) :
    ∃! A : Lp X p μ →L[ℝ] Lp Y p ν,
      (∀ f, (gaussianReal (p := p)).compLpₗᵢ p ν (A f) =
        T ((gaussianReal (p := p)).compLpₗᵢ p μ f)) ∧ ‖A‖ = ‖T‖ := by
  let A := (GaussianComplexification.reCLM.compLpL p ν).comp
    ((T.restrictScalars ℝ).comp ((gaussianReal (p := p)).compLpₗᵢ p μ).toContinuousLinearMap)
  have hA (f : Lp X p μ) : (gaussianReal (p := p)).compLpₗᵢ p ν (A f) =
      T ((gaussianReal (p := p)).compLpₗᵢ p μ f) := by
    apply GaussianComplexification.ofRealLI_compLpₗᵢ_reCLM_compLp_of_isSelfAdjoint
    exact (hT _).symm.trans (congrArg T (GaussianComplexification.star_ofRealLI_compLpₗᵢ f))
  refine ⟨A, ⟨hA, (T.norm_eq_of_ofRealLI_compLpₗᵢ_comm A (fun f ↦ (hA f).symm)).symm⟩, ?_⟩
  intro B hB
  apply ContinuousLinearMap.ext
  intro f
  exact ((gaussianReal (p := p)).compLpₗᵢ p ν).injective ((hB.1 f).trans (hA f).symm)

end ContinuousLinearMap
