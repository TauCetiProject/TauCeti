/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.SectionMap.Representation
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Basic
public import TauCeti.RepresentationTheory.Continuous.Subrepresentation

/-!
# Group actions on Sobolev `(0,1)`-forms

Let a group `Γ` act on a closed Riemann surface `M`, and on the one-forms with values in a complex
vector bundle `V → M` by smooth maps of sections `ρ' g` which preserve the type `(0,1)`. Then `Γ`
acts on the Sobolev spaces `W^{k,p}(M, Λ^{0,1} ⊗ V)` of `(0,1)`-forms by continuous linear maps: the
action on Sobolev one-forms (`TauCeti.SobolevSection.representation`) restricts to them.

## Main definitions

* `TauCeti.zeroOneSobolevSections.representation`: the action on Sobolev `(0,1)`-forms.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ENNReal ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealZeroOneRepresentation : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)]
  {Γ : Type*} [Group Γ] [MulAction Γ M] [ContMDiffConstSMul 𝓘(ℝ, ℂ) ∞ Γ M]
  (A : FiniteBundleAtlas ℂ M F V)
  {ρ' : Representation ℝ Γ (∀ x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x)}
  (hρ' : ∀ g, IsSmoothSectionMap ℂ (ℂ →L[ℝ] F) (ℂ →L[ℝ] F) (fun x : M ↦ g⁻¹ • x) (ρ' g))
  (h01 : ∀ g θ, (∀ x, (ofComplexManifold ℂ M).IsZeroOneForm (θ x)) →
    ∀ x, (ofComplexManifold ℂ M).IsZeroOneForm (ρ' g θ x))
  (μ : Measure ℂ) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-- **Group actions on Sobolev `(0,1)`-forms.** The action on `W^{k,p}(M, Λ^{0,1} ⊗ V)` induced by
an action of `Γ` on `V`-valued one-forms by smooth maps of sections which preserve the type `(0,1)`:
the restriction of the action on Sobolev one-forms (`TauCeti.SobolevSection.representation`). -/
def zeroOneSobolevSections.representation :
    ContRepresentation ℝ Γ (zeroOneSobolevSections A μ p k) :=
  (SobolevSection.representation A.tangentHom hρ' μ p k).subrepresentation _ fun g w hw ↦ by
    obtain ⟨θ, hθ, hwθ⟩ := SobolevSection.exists_isZeroOneForm_represents ⟨w, hw⟩
    exact mem_zeroOneSobolevSections_of_isZeroOneForm
      (SobolevSection.Represents.representation hwθ g) (h01 g θ hθ)

/-- The one-form underlying the image of a Sobolev `(0,1)`-form under the action of `g`. -/
@[simp]
theorem zeroOneSobolevSections.coe_representation_apply (g : Γ)
    (w : zeroOneSobolevSections A μ p k) :
    (representation A hρ' h01 μ p k g w : SobolevSection A.tangentHom μ p k) =
      SobolevSection.representation A.tangentHom hρ' μ p k g w :=
  ContRepresentation.coe_subrepresentation_apply g w

end TauCeti
