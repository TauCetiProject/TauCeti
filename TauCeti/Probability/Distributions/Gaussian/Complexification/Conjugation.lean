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

Conjugation on a Gaussian complexification is an isometry, and its fixed vectors are exactly
the real copy. A complex-linear operator between Gaussian-valued Bochner spaces which preserves
these real copies restricts to a real operator with the same norm. This lets estimates for real
operators and their complex realizations be used with identical constants.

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

instance : StarAddMonoid (GaussianComplexification p X) where
  star z := equiv.symm (Complexification.conj X (equiv z))
  star_involutive z := by simp
  star_add z w := by simp

instance : StarModule ℂ (GaussianComplexification p X) where
  star_smul c z := by
    simp only [star, map_smulₛₗ, starRingEnd_apply]
    rfl

instance : NormedStarGroup (GaussianComplexification p X) where
  norm_star_le z := by simp [star, norm_def]

omit [Fact (1 ≤ p)] [Fact (p ≠ ∞)] in
/-- The algebraic identification intertwines the two conjugations. -/
@[simp] theorem equiv_star (z : GaussianComplexification p X) :
    equiv (star z) = Complexification.conj X (equiv z) := by simp [star]

/-- The real inclusion is fixed by conjugation. -/
@[simp] theorem star_ofRealLI (x : X) :
    star (ofRealLI x : GaussianComplexification p X) = ofRealLI x := by
  apply equiv.injective
  simp [star]

/-- A vector is real precisely when conjugation fixes it. -/
@[simp] theorem isSelfAdjoint_iff_imCLM_eq_zero (z : GaussianComplexification p X) :
    IsSelfAdjoint z ↔ imCLM z = 0 := by
  constructor
  · intro h
    have hi : -imCLM z = imCLM z := by
      simpa only [imCLM_apply, equiv_star, Complexification.conj_im] using
        congrArg imCLM h.star_eq
    have htwo : (2 : ℝ) • imCLM z = 0 := by
      rw [two_smul]
      exact (congrArg (· + imCLM z) hi.symm).trans (neg_add_cancel _)
    exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero
  · intro h
    simp only [imCLM_apply] at h
    apply ext <;> simp [h]

/-- A self-adjoint Gaussian vector is the inclusion of its real coordinate. -/
theorem ofRealLI_reCLM_of_isSelfAdjoint {z : GaussianComplexification p X}
    (hz : IsSelfAdjoint z) : ofRealLI (reCLM z) = z := by
  apply ext
  · simp only [reCLM_apply, equiv_ofRealLI, Complexification.ofReal_re]
  · simpa only [imCLM_apply, equiv_ofRealLI, Complexification.ofReal_im] using
      ((isSelfAdjoint_iff_imCLM_eq_zero z).mp hz).symm

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}

/-- Pointwise real inclusion gives a self-adjoint Bochner class. -/
@[simp] theorem star_compLp_ofRealLI (f : Lp X p μ) :
    star ((ofRealLI (p := p)).compLpₗᵢ p μ f) = (ofRealLI (p := p)).compLpₗᵢ p μ f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star ((ofRealLI (p := p)).compLpₗᵢ p μ f),
    (ofRealLI (p := p)).coeFn_compLpₗᵢ f] with s hs hf
  simp [hs, hf]

/-- A self-adjoint Gaussian-valued Bochner class is the inclusion of its real coordinate. -/
theorem compLp_ofRealLI_reCLM_of_isSelfAdjoint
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

/-- An operator on Gaussian-valued Bochner spaces has the same norm as any real operator
with which it intertwines the real inclusions. -/
theorem norm_eq_of_gaussianReal [SFinite μ] [SFinite ν]
    (T : Lp (GaussianComplexification p X) p μ →L[ℂ]
      Lp (GaussianComplexification p Y) p ν)
    (A : Lp X p μ →L[ℝ] Lp Y p ν)
    (h : ∀ f, T ((gaussianReal (p := p)).compLpₗᵢ p μ f) =
      (gaussianReal (p := p)).compLpₗᵢ p ν (A f)) : ‖T‖ = ‖A‖ := by
  let M : Submodule ℝ (Lp X p μ) := ⊤
  let B := A.comp M.subtypeL
  have heq : T.comp M.gaussianLp.subtypeL = B.gaussianComplexify := by
    apply (B.eq_gaussianComplexify_iff _).2
    intro f
    simpa only [comp_apply, Submodule.coe_gaussianLpOfRealLI, B, Submodule.subtypeL_apply] using
      h f.val
  apply le_antisymm
  · refine T.opNorm_le_bound (norm_nonneg A) fun f ↦ ?_
    have hf : f ∈ M.gaussianLp := by simp [M]
    have hb := B.gaussianComplexify.le_opNorm ⟨f, hf⟩
    rw [B.norm_gaussianComplexify] at hb
    rw [← heq, comp_apply, Submodule.subtypeL_apply] at hb
    have hB : ‖B‖ ≤ ‖A‖ := (A.opNorm_comp_le M.subtypeL).trans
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
    apply GaussianComplexification.compLp_ofRealLI_reCLM_of_isSelfAdjoint
    exact (hT _).symm.trans (congrArg T (GaussianComplexification.star_compLp_ofRealLI f))
  refine ⟨A, ⟨hA, (T.norm_eq_of_gaussianReal A (fun f ↦ (hA f).symm)).symm⟩, ?_⟩
  intro B hB
  apply ContinuousLinearMap.ext
  intro f
  exact ((gaussianReal (p := p)).compLpₗᵢ p ν).injective ((hB.1 f).trans (hA f).symm)

end ContinuousLinearMap
