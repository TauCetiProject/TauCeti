/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.SectionMap
import TauCeti.Geometry.Manifold.VectorBundle.Pullback

/-!
# Pulling Sobolev sections and one-forms back along a diffeomorphism

Let `φ : M → N` be a diffeomorphism of closed manifolds and `V → N` a smooth real vector bundle of
finite rank. Pullback of sections `s ↦ s ∘ φ`, from `V` to `φ^* V`, and of one-forms
`θ ↦ θ ∘ dφ`, from `Hom(TN, V)` to `Hom(TM, φ^* V)`, are smooth maps of sections covering `φ`
whose inverses are smooth maps of sections covering `φ⁻¹`. So they induce isomorphisms of Banach
spaces of Sobolev sections (`TauCeti.SobolevSection.sectionPullbackEquivL`) and of Sobolev one-forms
(`TauCeti.SobolevSection.formPullbackEquivL`), for bundles that need not be trivial and for any
finite bundle atlases on either side. If `s` represents `w`, then `s ∘ φ` represents the pullback
of `w`, and similarly for one-forms and for the inverses. Continuous representatives pull back to
continuous representatives (`TauCeti.SobolevSection.toSection_sectionPullbackEquivL`,
`TauCeti.SobolevSection.HasContinuousRepresentatives.pullback`).

For a complex vector bundle over a Riemann surface, the pullback of Sobolev sections commutes with
multiplication by `i` (`TauCeti.SobolevSection.sectionPullbackEquivL_almostComplexStructure`).

## Main definitions

* `TauCeti.SobolevSection.sectionPullbackEquivL`: the pullback of Sobolev sections.
* `TauCeti.SobolevSection.formPullbackEquivL`: the pullback of Sobolev one-forms.

## References

* R. S. Palais, *Foundations of Global Non-linear Analysis*, Benjamin (1968), §9.
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped Manifold ENNReal ContDiff TauCeti.ComplexManifold

universe u

namespace TauCeti.SobolevSection

section Real

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : N → Type*} [TopologicalSpace (TotalSpace F V)] [∀ y, AddCommGroup (V y)]
  [∀ y, Module ℝ (V y)] [∀ y, TopologicalSpace (V y)] [∀ y, IsTopologicalAddGroup (V y)]
  [∀ y, ContinuousSMul ℝ (V y)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] (φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N)

local instance instContMDiffVectorBundleSobolevPullback :
    ContMDiffVectorBundle ∞ F ((φ : M → N) *ᵖ V) 𝓘(ℝ, E) :=
  Bundle.Pullback.contMDiffVectorBundle φ.contMDiff

variable (A : FiniteBundleAtlas E M F ((φ : M → N) *ᵖ V)) (B : FiniteBundleAtlas E N F V)
  (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-- **Pullback of Sobolev sections.** The isomorphism of Banach spaces
`W^{k,p}(N, V) ≃ W^{k,p}(M, φ^* V)` induced by a diffeomorphism `φ : M → N`, sending the class of a
section `s` to the class of `s ∘ φ` (`TauCeti.SobolevSection.Represents.sectionPullbackEquivL`). -/
def sectionPullbackEquivL : SobolevSection B μ p k ≃L[ℝ] SobolevSection A μ p k :=
  sectionMapEquivL A B (isSmoothSectionMap_sectionPullbackLinearEquiv φ)
    (isSmoothSectionMap_sectionPullbackLinearEquiv_symm φ) μ p k

/-- **Pullback of Sobolev one-forms.** The isomorphism of Banach spaces of `W^{k,p}` one-forms with
values in `V` and in `φ^* V` induced by a diffeomorphism `φ : M → N`, sending the class of a
one-form `θ` to the class of `θ ∘ dφ` (`TauCeti.SobolevSection.Represents.formPullbackEquivL`). -/
def formPullbackEquivL :
    SobolevSection B.tangentHom μ p k ≃L[ℝ] SobolevSection A.tangentHom μ p k :=
  sectionMapEquivL A.tangentHom B.tangentHom
    (isSmoothSectionMap_formPullbackEquiv φ) (isSmoothSectionMap_formPullbackEquiv_symm φ) μ p k

variable {A B μ p k}

/-- If `s` represents `w`, then `s ∘ φ` represents the pullback of `w`. -/
theorem Represents.sectionPullbackEquivL {w : SobolevSection B μ p k} {s : ∀ y, V y}
    (hs : w.Represents s) :
    (SobolevSection.sectionPullbackEquivL φ A B μ p k w).Represents
      (φ.toEquiv.sectionPullbackEquiv s) := by
  simpa [SobolevSection.sectionPullbackEquivL] using Represents.sectionMapL (A := A)
    (hT := isSmoothSectionMap_sectionPullbackLinearEquiv φ) hs

/-- If a section `s` of `φ^* V` represents `w`, then `s ∘ φ⁻¹` represents the image of `w` under the
inverse of the pullback. -/
theorem Represents.sectionPullbackEquivL_symm {w : SobolevSection A μ p k}
    {s : ∀ x, ((φ : M → N) *ᵖ V) x} (hs : w.Represents s) :
    ((SobolevSection.sectionPullbackEquivL φ A B μ p k).symm w).Represents
      ((φ.toEquiv.sectionPullbackEquiv (V := V)).symm s) := by
  simpa [SobolevSection.sectionPullbackEquivL] using Represents.sectionMapL (A := B)
    (hT := isSmoothSectionMap_sectionPullbackLinearEquiv_symm φ) hs

/-- If a one-form `θ` represents `w`, then `θ ∘ dφ` represents the pullback of `w`. -/
theorem Represents.formPullbackEquivL {w : SobolevSection B.tangentHom μ p k}
    {θ : ∀ y, TangentSpace 𝓘(ℝ, E) y →L[ℝ] V y} (hθ : w.Represents θ) :
    (SobolevSection.formPullbackEquivL φ A B μ p k w).Represents
      (formPullback 𝓘(ℝ, E) 𝓘(ℝ, E) φ θ) := by
  simpa [SobolevSection.formPullbackEquivL] using Represents.sectionMapL (A := A.tangentHom)
    (hT := isSmoothSectionMap_formPullbackEquiv φ) hθ

/-- If a one-form `θ` on `M` represents `w`, then its image under the inverse of the pullback of
one-forms represents the image of `w` under the inverse of the pullback of Sobolev one-forms. -/
theorem Represents.formPullbackEquivL_symm {w : SobolevSection A.tangentHom μ p k}
    {θ : ∀ x, TangentSpace 𝓘(ℝ, E) x →L[ℝ] ((φ : M → N) *ᵖ V) x} (hθ : w.Represents θ) :
    ((SobolevSection.formPullbackEquivL φ A B μ p k).symm w).Represents
      ((φ.formPullbackEquiv (V := V)).symm θ) := by
  simpa [SobolevSection.formPullbackEquivL] using Represents.sectionMapL (A := B.tangentHom)
    (hT := isSmoothSectionMap_formPullbackEquiv_symm φ) hθ

/-- The continuous representative of the pullback of `w` is that of `w` composed with `φ`. -/
@[simp]
theorem toSection_sectionPullbackEquivL (hc : HasContinuousRepresentatives B μ p k)
    (w : SobolevSection B μ p k) :
    toSection (sectionPullbackEquivL φ A B μ p k w) =
      φ.toEquiv.sectionPullbackEquiv (toSection w) := by
  simpa [SobolevSection.sectionPullbackEquivL] using
    toSection_sectionMapL (A := A) (hT := isSmoothSectionMap_sectionPullbackLinearEquiv φ) hc w

/-- The continuous representative of the image of `w` under the inverse of the pullback is that of
`w` composed with `φ⁻¹`. -/
@[simp]
theorem toSection_sectionPullbackEquivL_symm (hc : HasContinuousRepresentatives A μ p k)
    (w : SobolevSection A μ p k) :
    toSection ((sectionPullbackEquivL φ A B μ p k).symm w) =
      (φ.toEquiv.sectionPullbackEquiv (V := V)).symm (toSection w :) := by
  simpa [SobolevSection.sectionPullbackEquivL] using
    toSection_sectionMapL (A := B) (hT := isSmoothSectionMap_sectionPullbackLinearEquiv_symm φ) hc w

/-- If the elements of `W^{k,p}(N, V)` have continuous representatives, so do those of
`W^{k,p}(M, φ^* V)`. -/
theorem HasContinuousRepresentatives.pullback (hc : HasContinuousRepresentatives B μ p k) :
    HasContinuousRepresentatives A μ p k :=
  hc.of_isSmoothSectionMap (isSmoothSectionMap_sectionPullbackLinearEquiv φ)
    (isSmoothSectionMap_sectionPullbackLinearEquiv_symm φ)

end Real

/-! ### Complex vector bundles over Riemann surfaces -/

section Complex

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) ∞ N] [T2Space N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : N → Type*} [TopologicalSpace (TotalSpace F V)] [∀ y, AddCommGroup (V y)]
  [∀ y, Module ℝ (V y)] [∀ y, Module ℂ (V y)] [∀ y, IsScalarTower ℝ ℂ (V y)]
  [∀ y, TopologicalSpace (V y)] [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealSobolevPullback : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] (φ : M ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ N)

local instance instContMDiffVectorBundleSobolevPullbackComplex :
    ContMDiffVectorBundle ∞ F ((φ : M → N) *ᵖ V) 𝓘(ℝ, ℂ) :=
  Bundle.Pullback.contMDiffVectorBundle φ.contMDiff

variable {A : FiniteBundleAtlas ℂ M F ((φ : M → N) *ᵖ V)} {B : FiniteBundleAtlas ℂ N F V}
  {μ : Measure ℂ} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

/-- **Pullback of Sobolev sections is complex linear.** -/
theorem sectionPullbackEquivL_almostComplexStructure (w : SobolevSection B μ p k) :
    sectionPullbackEquivL φ A B μ p k (almostComplexStructure B μ p k w) =
      almostComplexStructure A μ p k (sectionPullbackEquivL φ A B μ p k w) := by
  obtain ⟨s, hs⟩ := exists_ae_eq_coord w
  refine eq_of_ae_eq_coord (s := fun x ↦ Complex.I • φ.toEquiv.sectionPullbackEquiv s x)
    (fun i ↦ ?_) fun i ↦ ?_
  · rw [almostComplexStructure_apply]
    have h := Represents.sectionPullbackEquivL (A := A) φ
      (w := complexStructureL B μ p k w) (s := fun y ↦ Complex.I • s y)
      (fun j ↦ chartValueL_complexStructureL_ae_coord (hs j)) i
    have hI : (φ.toEquiv.sectionPullbackEquiv fun y ↦ Complex.I • s y) =
        fun x ↦ Complex.I • φ.toEquiv.sectionPullbackEquiv s x := by
      funext x
      simp only [Equiv.sectionPullbackEquiv_apply]
      -- Both sides are `i • s (φ x)` in the fibre `V (φ x)`.
      rfl
    rwa [hI] at h
  · rw [almostComplexStructure_apply]
    exact chartValueL_complexStructureL_ae_coord (Represents.sectionPullbackEquivL φ hs i)

end Complex

end TauCeti.SobolevSection
