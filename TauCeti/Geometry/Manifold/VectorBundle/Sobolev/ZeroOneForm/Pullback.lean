/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Diffeomorph.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Complex

/-!
# Pulling Sobolev `(0,1)`-forms back along a biholomorphism

Let `φ : M → N` be a pseudoholomorphic diffeomorphism of closed Riemann surfaces and `V → N` a
complex vector bundle. Then `dφ` is complex linear, so the pullback of one-forms `θ ↦ θ ∘ dφ`
preserves the type `(0,1)`, and the pullback of Sobolev one-forms
(`TauCeti.SobolevSection.formPullbackEquivL`) restricts to an isomorphism of Banach spaces of
Sobolev `(0,1)`-forms `W^{k,p}(N, Λ^{0,1} ⊗ V) ≃ W^{k,p}(M, Λ^{0,1} ⊗ φ^* V)`
(`TauCeti.zeroOnePullbackEquivL`). It commutes with multiplication by `i`
(`TauCeti.zeroOnePullbackEquivL_almostComplexStructure`).

## Main definitions

* `TauCeti.zeroOnePullbackEquivL`: the pullback of Sobolev `(0,1)`-forms.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set
open scoped Manifold ENNReal ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) ∞ N] [T2Space N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : N → Type*} [TopologicalSpace (TotalSpace F V)] [∀ y, AddCommGroup (V y)]
  [∀ y, Module ℝ (V y)] [∀ y, Module ℂ (V y)] [∀ y, IsScalarTower ℝ ℂ (V y)]
  [∀ y, TopologicalSpace (V y)] [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealZeroOnePullback : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] {φ : M ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ N}

local instance instContMDiffVectorBundleZeroOnePullback :
    ContMDiffVectorBundle ∞ F ((φ : M → N) *ᵖ V) 𝓘(ℝ, ℂ) :=
  Bundle.Pullback.contMDiffVectorBundle φ.contMDiff

variable (A : FiniteBundleAtlas ℂ M F ((φ : M → N) *ᵖ V)) (B : FiniteBundleAtlas ℂ N F V)
  (μ : Measure ℂ) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

variable (hφ : IsPseudoholomorphic (ofComplexManifold ℂ M) (ofComplexManifold ℂ N) φ)

include hφ in
/-- The pullback along a pseudoholomorphic diffeomorphism sends Sobolev `(0,1)`-forms to
`(0,1)`-forms. -/
theorem formPullbackEquivL_mem_zeroOneSobolevSections (w : zeroOneSobolevSections B μ p k) :
    SobolevSection.formPullbackEquivL φ A B μ p k w ∈ zeroOneSobolevSections A μ p k := by
  obtain ⟨θ, hθ, hw⟩ := SobolevSection.exists_isZeroOneForm_represents w
  exact mem_zeroOneSobolevSections_of_isZeroOneForm
    (SobolevSection.Represents.formPullbackEquivL φ hw)
    fun x ↦ (φ.isZeroOneForm_formPullback_iff (hφ.isPseudoholomorphicAt x)).2 (hθ _)

include hφ in
/-- The inverse of the pullback along a pseudoholomorphic diffeomorphism sends Sobolev
`(0,1)`-forms to `(0,1)`-forms. -/
theorem formPullbackEquivL_symm_mem_zeroOneSobolevSections (w : zeroOneSobolevSections A μ p k) :
    (SobolevSection.formPullbackEquivL φ A B μ p k).symm w ∈ zeroOneSobolevSections B μ p k := by
  obtain ⟨θ, hθ, hw⟩ := SobolevSection.exists_isZeroOneForm_represents w
  refine mem_zeroOneSobolevSections_of_isZeroOneForm
    (SobolevSection.Represents.formPullbackEquivL_symm φ hw) fun y ↦ ?_
  obtain ⟨x, rfl⟩ := φ.surjective y
  refine (φ.isZeroOneForm_formPullback_iff (hφ.isPseudoholomorphicAt x)).1 ?_
  rw [← φ.formPullbackEquiv_apply, LinearEquiv.apply_symm_apply]
  exact hθ x

/-- **Pullback of Sobolev `(0,1)`-forms.** The isomorphism of Banach spaces
`W^{k,p}(N, Λ^{0,1} ⊗ V) ≃ W^{k,p}(M, Λ^{0,1} ⊗ φ^* V)` induced by a pseudoholomorphic
diffeomorphism `φ : M → N`, sending a `(0,1)`-form `θ` to `θ ∘ dφ`. It is the restriction of
`TauCeti.SobolevSection.formPullbackEquivL`. -/
def zeroOnePullbackEquivL :
    zeroOneSobolevSections B μ p k ≃L[ℝ] zeroOneSobolevSections A μ p k :=
  .ofContinuousLinearMap
    (((SobolevSection.formPullbackEquivL φ A B μ p k :
        SobolevSection B.tangentHom μ p k →L[ℝ] SobolevSection A.tangentHom μ p k).comp
      (zeroOneSobolevSections B μ p k).subtypeL).codRestrict _
        (formPullbackEquivL_mem_zeroOneSobolevSections A B μ p k hφ))
    ((((SobolevSection.formPullbackEquivL φ A B μ p k).symm :
        SobolevSection A.tangentHom μ p k →L[ℝ] SobolevSection B.tangentHom μ p k).comp
      (zeroOneSobolevSections A μ p k).subtypeL).codRestrict _
        (formPullbackEquivL_symm_mem_zeroOneSobolevSections A B μ p k hφ))
    (ContinuousLinearMap.ext fun _ ↦ Subtype.ext <|
      (SobolevSection.formPullbackEquivL φ A B μ p k).apply_symm_apply _)
    (ContinuousLinearMap.ext fun _ ↦ Subtype.ext <|
      (SobolevSection.formPullbackEquivL φ A B μ p k).symm_apply_apply _)

/-- The underlying one-form of the pullback of a Sobolev `(0,1)`-form. -/
@[simp]
theorem coe_zeroOnePullbackEquivL_apply (w : zeroOneSobolevSections B μ p k) :
    (zeroOnePullbackEquivL A B μ p k hφ w : SobolevSection A.tangentHom μ p k) =
      SobolevSection.formPullbackEquivL φ A B μ p k w :=
  (rfl)

/-- The underlying one-form of the image of a Sobolev `(0,1)`-form under the inverse of the
pullback. -/
@[simp]
theorem coe_zeroOnePullbackEquivL_symm_apply (w : zeroOneSobolevSections A μ p k) :
    ((zeroOnePullbackEquivL A B μ p k hφ).symm w : SobolevSection B.tangentHom μ p k) =
      (SobolevSection.formPullbackEquivL φ A B μ p k).symm w :=
  (rfl)

variable [∀ y, ContinuousSMul ℂ (V y)] in
/-- **Pullback of Sobolev `(0,1)`-forms is complex linear.** -/
theorem zeroOnePullbackEquivL_almostComplexStructure (w : zeroOneSobolevSections B μ p k) :
    zeroOnePullbackEquivL A B μ p k hφ (zeroOneSobolevSections.almostComplexStructure B μ p k w) =
      zeroOneSobolevSections.almostComplexStructure A μ p k
        (zeroOnePullbackEquivL A B μ p k hφ w) := by
  obtain ⟨θ, hθ⟩ := SobolevSection.exists_ae_eq_coord (w : SobolevSection B.tangentHom μ p k)
  refine Subtype.ext (SobolevSection.eq_of_ae_eq_coord
    (s := Complex.I • formPullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ θ) (fun i ↦ ?_) fun i ↦ ?_)
  · rw [coe_zeroOnePullbackEquivL_apply, zeroOneSobolevSections.almostComplexStructure_apply,
      ← formPullback_const_smul]
    exact SobolevSection.Represents.formPullbackEquivL φ
      (fun j ↦ zeroOneSobolevSections.chartValueL_complexStructureL_ae_coord (hθ j)) i
  · rw [zeroOneSobolevSections.almostComplexStructure_apply]
    refine zeroOneSobolevSections.chartValueL_complexStructureL_ae_coord ?_
    rw [coe_zeroOnePullbackEquivL_apply]
    exact SobolevSection.Represents.formPullbackEquivL φ hθ i

end TauCeti
