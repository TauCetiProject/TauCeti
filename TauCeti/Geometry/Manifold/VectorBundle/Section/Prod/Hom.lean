/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.HomExtension
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Prod

/-!
# The inclusion of a summand of a direct-sum bundle as a smooth bundle map

Let `W₀` and `W` be smooth vector bundles over a manifold. The inclusion of the second summand
`W → W₀ ×ᵇ W`, `w ↦ (0, w)`, is a smooth section of the bundle `Hom(W, W₀ ×ᵇ W)`
(`ContMDiffSection.inrSection`). Applied to a smooth section of `W`, it is
`ContMDiffSection.inrLinearMap`. Composing a smooth fibrewise bilinear map `E₁ × E₂ → W` with it
and a scalar gives a smooth fibrewise bilinear map `E₁ × E₂ → W₀ ×ᵇ W` with values in the second
summand
(`ContMDiffSection.inrBilin`), built from the composition of bundle maps
(`ContMDiffSection.compSection`).

## Main definitions

* `ContMDiffSection.inrSection`: the inclusion `W → W₀ ×ᵇ W` as a smooth hom-bundle section.
* `ContMDiffSection.inrBilin`: a smooth fibrewise bilinear map followed by this inclusion.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace ContMDiffSection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {G₀ : Type*} [NormedAddCommGroup G₀] [NormedSpace ℝ G₀]
  {W₀ : M → Type*} [∀ x, AddCommGroup (W₀ x)] [∀ x, Module ℝ (W₀ x)]
  [∀ x, TopologicalSpace (W₀ x)] [TopologicalSpace (TotalSpace G₀ W₀)] [FiberBundle G₀ W₀]
  [VectorBundle ℝ G₀ W₀] [ContMDiffVectorBundle ∞ G₀ W₀ I]
  [∀ x, IsTopologicalAddGroup (W₀ x)] [∀ x, ContinuousSMul ℝ (W₀ x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)] [FiberBundle G W]
  [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]

variable (I G₀ W₀ G W) in
/-- **The inclusion of the second summand of a direct sum of vector bundles**, `w ↦ (0, w)`, as a
smooth section of `Hom(W, W₀ ×ᵇ W)`. -/
def inrSection : Cₛ^∞⟮I; G →L[ℝ] G₀ × G, fun x ↦ W x →L[ℝ] (W₀ ×ᵇ W) x⟯ where
  toFun x := ContinuousLinearMap.inr ℝ (W₀ x) (W x)
  contMDiff_toFun := by
    rw [TauCeti.Manifold.contMDiff_hom_iff]
    exact fun α hα ↦ (inrLinearMap ℝ I G₀ G ∞ W₀ W ⟨α, hα⟩).contMDiff.congr fun x ↦ by simp

@[simp]
theorem inrSection_apply (x : M) (w : W x) : inrSection I G₀ W₀ G W x w = (0, w) := by
  simp [inrSection]

/-- Applying `ContMDiffSection.inrSection` to a smooth section `s` of `W` gives the section
`(0, s)` of `W₀ ×ᵇ W`. -/
@[simp]
theorem clmApply_inrSection (s : Cₛ^∞⟮I; G, W⟯) :
    (inrSection I G₀ W₀ G W).clmApply s = inrLinearMap ℝ I G₀ G ∞ W₀ W s :=
  ContMDiffSection.ext fun x ↦ by simp

section Bilin

variable [FiniteDimensional ℝ G₀]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {E₁ : M → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℝ (E₁ x)]
  [∀ x, TopologicalSpace (E₁ x)] [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁]
  [VectorBundle ℝ F₁ E₁] [ContMDiffVectorBundle ∞ F₁ E₁ I]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {E₂ : M → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module ℝ (E₂ x)]
  [∀ x, TopologicalSpace (E₂ x)] [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂]
  [VectorBundle ℝ F₂ E₂] [ContMDiffVectorBundle ∞ F₂ E₂ I]
  [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul ℝ (E₂ x)]

variable (G₀ W₀) in
/-- **A multiple of a smooth fibrewise bilinear map, with values in the second summand**: the
composite of a smooth fibrewise bilinear map `q : E₁ × E₂ → W` with `c` times the inclusion
`W → W₀ ×ᵇ W`, so that `ContMDiffSection.inrBilin G₀ W₀ c q x v w = (0, c • q x v w)`. -/
def inrBilin (c : ℝ) (q : Cₛ^∞⟮I; F₁ →L[ℝ] F₂ →L[ℝ] G, fun x ↦ E₁ x →L[ℝ] E₂ x →L[ℝ] W x⟯) :
    Cₛ^∞⟮I; F₁ →L[ℝ] F₂ →L[ℝ] G₀ × G, fun x ↦ E₁ x →L[ℝ] E₂ x →L[ℝ] (W₀ ×ᵇ W) x⟯ :=
  ((compSection I ∞ G W (G₀ × G) (W₀ ×ᵇ W) F₂ E₂).clmApply (c • inrSection I G₀ W₀ G W)).clmComp q

omit [FiniteDimensional ℝ G₀] [ContMDiffVectorBundle ∞ F₁ E₁ I] [ContMDiffVectorBundle ∞ F₂ E₂ I]
  [∀ x, IsTopologicalAddGroup (E₂ x)] in
@[simp]
theorem inrBilin_apply (c : ℝ)
    (q : Cₛ^∞⟮I; F₁ →L[ℝ] F₂ →L[ℝ] G, fun x ↦ E₁ x →L[ℝ] E₂ x →L[ℝ] W x⟯) (x : M) (v : E₁ x)
    (w : E₂ x) : inrBilin G₀ W₀ c q x v w = (0, c • q x v w) := by
  simp [inrBilin]

end Bilin

end ContMDiffSection
