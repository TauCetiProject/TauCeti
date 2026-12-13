/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Complexification.Bochner
import TauCeti.Analysis.Normed.Operator.LinearIsometry
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Norm-preserving complexification of real Bochner operators

For a real subspace `M` of `Lᵖ(μ; X)`, its Gaussian complexification is the complex subspace
of `Lᵖ(μ; GaussianComplexification p X)` whose two coordinates lie in `M`. A bounded real
operator on `M` extends complex-linearly to this subspace, without changing its norm.
The construction uses Gaussian averaging in the fibres and applies to arbitrary real
normed fibres and s-finite measures. Neither completeness nor closedness of `M` is required.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 2.1 (complexification of operators on Bochner spaces).
-/

public noncomputable section

open MeasureTheory TauCeti
open TauCeti.GaussianComplexification renaming ofRealLI → gaussianReal

open scoped ENNReal

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)]
  {X Y S R : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace S] [MeasurableSpace R] {μ : Measure S} {ν : Measure R}

namespace Submodule

/-- The Gaussian complexification of a real subspace of a Bochner space: both real coordinate
classes belong to the original subspace. -/
def gaussianLp (M : Submodule ℝ (Lp X p μ)) :
    Submodule ℂ (Lp (GaussianComplexification p X) p μ) where
  carrier := {f | (Lp.gaussianComplexificationEquiv f).re ∈ M ∧
    (Lp.gaussianComplexificationEquiv f).im ∈ M}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, map_zero, Complexification.zero_re,
      Complexification.zero_im, M.zero_mem, and_self]
  add_mem' hf hg := by
    simpa only [Set.mem_ofPred_eq, map_add, Complexification.add_re, Complexification.add_im] using
      And.intro (M.add_mem hf.1 hg.1) (M.add_mem hf.2 hg.2)
  smul_mem' c f hf := by
    simpa only [Set.mem_ofPred_eq, map_smul, Complexification.smul_re,
      Complexification.smul_im] using And.intro
      (M.sub_mem (M.smul_mem c.re hf.1) (M.smul_mem c.im hf.2))
      (M.add_mem (M.smul_mem c.im hf.1) (M.smul_mem c.re hf.2))

@[simp] theorem mem_gaussianLp (M : Submodule ℝ (Lp X p μ))
    (f : Lp (GaussianComplexification p X) p μ) :
    f ∈ M.gaussianLp ↔ (Lp.gaussianComplexificationEquiv f).re ∈ M ∧
      (Lp.gaussianComplexificationEquiv f).im ∈ M := Iff.rfl

/-- The Gaussian Bochner realization of the algebraic complexification of a real subspace. -/
def gaussianLpEquiv (M : Submodule ℝ (Lp X p μ)) :
    M.gaussianLp ≃ₗ[ℂ] Complexification M where
  toFun f := ⟨⟨(Lp.gaussianComplexificationEquiv f.val).re, f.property.1⟩,
    ⟨(Lp.gaussianComplexificationEquiv f.val).im, f.property.2⟩⟩
  invFun z := ⟨Lp.gaussianComplexificationEquiv.symm (M.subtype.complexify z), by
    simpa only [mem_gaussianLp, LinearEquiv.apply_symm_apply,
      LinearMap.complexify_apply_re, LinearMap.complexify_apply_im,
      Submodule.subtype_apply] using And.intro z.re.property z.im.property⟩
  left_inv f := by
    apply Subtype.ext
    apply Lp.gaussianComplexificationEquiv.injective
    simp only [LinearEquiv.apply_symm_apply]
    apply Complexification.ext <;> simp
  right_inv z := by
    apply Complexification.ext <;> apply Subtype.ext <;> simp
  map_add' f g := by
    apply Complexification.ext <;> apply Subtype.ext <;> simp
  map_smul' c f := by
    apply Complexification.ext <;> apply Subtype.ext <;> simp

@[simp] theorem coe_gaussianLpEquiv_re (M : Submodule ℝ (Lp X p μ)) (f : M.gaussianLp) :
    ((M.gaussianLpEquiv f).re : Lp X p μ) = (Lp.gaussianComplexificationEquiv f.val).re := (rfl)

@[simp] theorem coe_gaussianLpEquiv_im (M : Submodule ℝ (Lp X p μ)) (f : M.gaussianLp) :
    ((M.gaussianLpEquiv f).im : Lp X p μ) = (Lp.gaussianComplexificationEquiv f.val).im := (rfl)

/-- The inverse realization is the pointwise assembly of the two coordinates. -/
@[simp] theorem coe_gaussianLpEquiv_symm (M : Submodule ℝ (Lp X p μ))
    (z : Complexification M) :
    (M.gaussianLpEquiv.symm z : Lp (GaussianComplexification p X) p μ) =
      Lp.gaussianComplexificationEquiv.symm (M.subtype.complexify z) := (rfl)

/-- The real inclusion into the Gaussian complexification of a real Bochner subspace. -/
def gaussianLpOfRealLI (M : Submodule ℝ (Lp X p μ)) : M →ₗᵢ[ℝ] M.gaussianLp :=
  (((gaussianReal (p := p)).compLpₗᵢ p μ).comp M.subtypeₗᵢ).codRestrict
    (M.gaussianLp.restrictScalars ℝ) fun f ↦ by simp

@[simp] theorem coe_gaussianLpOfRealLI (M : Submodule ℝ (Lp X p μ)) (f : M) :
    (M.gaussianLpOfRealLI f : Lp (GaussianComplexification p X) p μ) =
      (gaussianReal (p := p)).compLpₗᵢ p μ f.val :=
  LinearIsometry.coe_codRestrict_apply _ _ _ f

@[simp] theorem gaussianLpEquiv_ofReal (M : Submodule ℝ (Lp X p μ)) (f : M) :
    M.gaussianLpEquiv (M.gaussianLpOfRealLI f) = Complexification.ofReal f := by
  apply Complexification.ext <;> apply Subtype.ext <;> simp

/-- The inverse realization sends a real vector to its pointwise real inclusion. -/
@[simp] theorem gaussianLpEquiv_symm_ofReal (M : Submodule ℝ (Lp X p μ)) (f : M) :
    M.gaussianLpEquiv.symm (Complexification.ofReal f) = M.gaussianLpOfRealLI f := by
  apply M.gaussianLpEquiv.injective
  simp

/-- The Gaussian complexification of a closed real subspace is closed. -/
theorem isClosed_gaussianLp (M : Submodule ℝ (Lp X p μ)) (hM : IsClosed (M : Set (Lp X p μ))) :
    IsClosed (M.gaussianLp : Set (Lp (GaussianComplexification p X) p μ)) := by
  have heq : (M.gaussianLp : Set (Lp (GaussianComplexification p X) p μ)) =
      (GaussianComplexification.reCLM.compLpL p μ) ⁻¹' (M : Set (Lp X p μ)) ∩
        (GaussianComplexification.imCLM.compLpL p μ) ⁻¹' (M : Set (Lp X p μ)) := by
    ext f
    simp
  rw [heq]
  exact (hM.preimage (ContinuousLinearMap.continuous _)).inter
    (hM.preimage (ContinuousLinearMap.continuous _))

end Submodule

namespace ContinuousLinearMap

variable {M : Submodule ℝ (Lp X p μ)}

/-- The algebraic coordinatewise extension, realized in Bochner spaces with Gaussian fibres. -/
private def gaussianComplexifyLinear (T : M →L[ℝ] Lp Y p ν) :
    M.gaussianLp →ₗ[ℂ] Lp (GaussianComplexification p Y) p ν :=
  Lp.gaussianComplexificationEquiv.symm.toLinearMap ∘ₗ T.toLinearMap.complexify ∘ₗ
    M.gaussianLpEquiv.toLinearMap

private theorem gaussianComplexificationEquiv_gaussianComplexifyLinear (T : M →L[ℝ] Lp Y p ν)
    (f : M.gaussianLp) :
    Lp.gaussianComplexificationEquiv (gaussianComplexifyLinear T f) =
      T.toLinearMap.complexify (M.gaussianLpEquiv f) := by
  simp [gaussianComplexifyLinear]

private theorem norm_gaussianComplexifyLinear_le [SFinite μ] [SFinite ν]
    (T : M →L[ℝ] Lp Y p ν) (f : M.gaussianLp) :
    ‖gaussianComplexifyLinear T f‖ ≤ ‖T‖ * ‖f‖ := by
  have h := T.eLpNorm_gaussianPairNorm_le (Fact.out : p ≠ ∞)
    (M.gaussianLpEquiv f).re (M.gaussianLpEquiv f).im
  have hout := Lp.eNorm_eq_eLpNorm_gaussianPairNorm (gaussianComplexifyLinear T f)
  rw [gaussianComplexificationEquiv_gaussianComplexifyLinear] at hout
  simp only [LinearMap.complexify_apply_re, LinearMap.complexify_apply_im,
    coe_coe] at hout
  have hin := Lp.eNorm_eq_eLpNorm_gaussianPairNorm f.val
  have h' : ‖gaussianComplexifyLinear T f‖ₑ ≤ ‖T‖ₑ * ‖f.val‖ₑ := by
    simpa only [← hout, Submodule.coe_gaussianLpEquiv_re,
      Submodule.coe_gaussianLpEquiv_im, ← hin] using h
  simpa only [← ofReal_norm, Submodule.norm_coe, ← ENNReal.ofReal_mul (norm_nonneg T),
    ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ ‖T‖ * ‖f‖)] using h'

/-- A bounded real operator on a Bochner subspace extends to the Gaussian complexification
of that subspace, by applying the operator to both real coordinates. -/
def gaussianComplexify [SFinite μ] [SFinite ν] (T : M →L[ℝ] Lp Y p ν) :
    M.gaussianLp →L[ℂ] Lp (GaussianComplexification p Y) p ν :=
  (gaussianComplexifyLinear T).mkContinuous ‖T‖ (norm_gaussianComplexifyLinear_le T)

/-- The Gaussian extension acts coordinatewise. -/
@[simp] theorem gaussianComplexificationEquiv_gaussianComplexify [SFinite μ] [SFinite ν]
    (T : M →L[ℝ] Lp Y p ν) (f : M.gaussianLp) :
    Lp.gaussianComplexificationEquiv (T.gaussianComplexify f) =
      T.toLinearMap.complexify (M.gaussianLpEquiv f) :=
  gaussianComplexificationEquiv_gaussianComplexifyLinear T f

/-- The real coordinate of the Gaussian extension is the operator applied to the real
coordinate. -/
@[simp] theorem reCLM_compLp_gaussianComplexify [SFinite μ] [SFinite ν]
    (T : M →L[ℝ] Lp Y p ν) (f : M.gaussianLp) :
    GaussianComplexification.reCLM.compLp (T.gaussianComplexify f) =
      T (M.gaussianLpEquiv f).re := by
  simpa only [Lp.gaussianComplexificationEquiv_re, LinearMap.complexify_apply_re, coe_coe] using
    congrArg Complexification.re (gaussianComplexificationEquiv_gaussianComplexify T f)

/-- The imaginary coordinate of the Gaussian extension is the operator applied to the imaginary
coordinate. -/
@[simp] theorem imCLM_compLp_gaussianComplexify [SFinite μ] [SFinite ν]
    (T : M →L[ℝ] Lp Y p ν) (f : M.gaussianLp) :
    GaussianComplexification.imCLM.compLp (T.gaussianComplexify f) =
      T (M.gaussianLpEquiv f).im := by
  simpa only [Lp.gaussianComplexificationEquiv_im, LinearMap.complexify_apply_im, coe_coe] using
    congrArg Complexification.im (gaussianComplexificationEquiv_gaussianComplexify T f)

/-- The Gaussian extension agrees with the original operator on the real copy. -/
@[simp] theorem gaussianComplexify_ofReal [SFinite μ] [SFinite ν]
    (T : M →L[ℝ] Lp Y p ν) (f : M) :
    T.gaussianComplexify (M.gaussianLpOfRealLI f) =
      (gaussianReal (p := p)).compLpₗᵢ p ν (T f) := by
  apply Lp.gaussianComplexificationEquiv.injective
  simp

/-- Gaussian complexification preserves the operator norm. -/
@[simp] theorem norm_gaussianComplexify [SFinite μ] [SFinite ν]
    (T : M →L[ℝ] Lp Y p ν) : ‖T.gaussianComplexify‖ = ‖T‖ := by
  apply le_antisymm
  · exact LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _
  · refine T.opNorm_le_bound (norm_nonneg T.gaussianComplexify) fun f ↦ ?_
    have h := T.gaussianComplexify.le_opNorm (M.gaussianLpOfRealLI f)
    rw [gaussianComplexify_ofReal, LinearIsometry.norm_map, LinearIsometry.norm_map] at h
    exact h

/-- The Gaussian extension is the unique bounded complex-linear extension of the real operator. -/
theorem eq_gaussianComplexify_iff [SFinite μ] [SFinite ν]
    (T : M →L[ℝ] Lp Y p ν)
    (U : M.gaussianLp →L[ℂ] Lp (GaussianComplexification p Y) p ν) :
    U = T.gaussianComplexify ↔ ∀ f : M, U (M.gaussianLpOfRealLI f) =
      (gaussianReal (p := p)).compLpₗᵢ p ν (T f) := by
  constructor
  · rintro rfl
    exact T.gaussianComplexify_ofReal
  · intro h
    have heq : U.toLinearMap.comp M.gaussianLpEquiv.symm.toLinearMap =
        T.gaussianComplexify.toLinearMap.comp M.gaussianLpEquiv.symm.toLinearMap := by
      apply Complexification.ext_ofReal
      intro f
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Submodule.gaussianLpEquiv_symm_ofReal, coe_coe, gaussianComplexify_ofReal] using h f
    apply ContinuousLinearMap.ext
    intro f
    simpa using LinearMap.congr_fun heq (M.gaussianLpEquiv f)

end ContinuousLinearMap
