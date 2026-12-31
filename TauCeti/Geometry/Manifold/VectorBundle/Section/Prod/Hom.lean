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
`W → W₀ ×ᵇ W`, `w ↦ (0, w)`, is a `C^n` section of the bundle `Hom(W, W₀ ×ᵇ W)`
(`ContMDiffSection.inrSection`), over any complete nontrivially normed field and for `W` of finite
rank. Applied to a `C^n` section of `W`, it is `ContMDiffSection.inrLinearMap`. Composing a `C^n`
fibrewise bilinear map `E₁ × E₂ → W` with it and a scalar gives a `C^n` fibrewise bilinear map
`E₁ × E₂ → W₀ ×ᵇ W` with values in the second summand
(`ContMDiffSection.inrBilin`), built from the composition of bundle maps
(`ContMDiffSection.compSection`).

## Main definitions

* `ContMDiffSection.inrSection`: the inclusion `W → W₀ ×ᵇ W` as a `C^n` hom-bundle section.
* `ContMDiffSection.inrBilin`: a `C^n` fibrewise bilinear map followed by this inclusion.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace ContMDiffSection

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ∞ω}
  {G₀ : Type*} [NormedAddCommGroup G₀] [NormedSpace 𝕜 G₀]
  {W₀ : M → Type*} [∀ x, AddCommGroup (W₀ x)] [∀ x, Module 𝕜 (W₀ x)]
  [∀ x, TopologicalSpace (W₀ x)] [TopologicalSpace (TotalSpace G₀ W₀)] [FiberBundle G₀ W₀]
  [VectorBundle 𝕜 G₀ W₀] [∀ x, IsTopologicalAddGroup (W₀ x)] [∀ x, ContinuousSMul 𝕜 (W₀ x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)] [FiberBundle G W]
  [VectorBundle 𝕜 G W] [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul 𝕜 (W x)]

variable (I n G₀ W₀ G W) in
/-- **The inclusion of the second summand of a direct sum of vector bundles**, `w ↦ (0, w)`, as a
`C^n` section of `Hom(W, W₀ ×ᵇ W)`. -/
def inrSection : Cₛ^n⟮I; G →L[𝕜] G₀ × G, fun x ↦ W x →L[𝕜] (W₀ ×ᵇ W) x⟯ where
  toFun x := ContinuousLinearMap.inr 𝕜 (W₀ x) (W x)
  contMDiff_toFun := (TauCeti.contMDiff_hom_bundle_iff _).2 Bundle.Prod.contMDiff_inr

@[simp]
theorem inrSection_apply (x : M) (w : W x) : inrSection I n G₀ W₀ G W x w = (0, w) := by
  simp [inrSection]

/-- Applying `ContMDiffSection.inrSection` to a `C^n` section `s` of `W` gives the section
`(0, s)` of `W₀ ×ᵇ W`. -/
@[simp]
theorem clmApply_inrSection (s : Cₛ^n⟮I; G, W⟯) :
    (inrSection I n G₀ W₀ G W).clmApply s = inrLinearMap 𝕜 I G₀ G n W₀ W s :=
  ContMDiffSection.ext fun x ↦ by simp

section Bilin

variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  {E₁ : M → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [∀ x, TopologicalSpace (E₁ x)] [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁]
  [VectorBundle 𝕜 F₁ E₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]
  {E₂ : M → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [∀ x, TopologicalSpace (E₂ x)] [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂]
  [VectorBundle 𝕜 F₂ E₂] [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]

variable (G₀ W₀) in
/-- **A multiple of a `C^n` fibrewise bilinear map, with values in the second summand**: the
composite of a `C^n` fibrewise bilinear map `q : E₁ × E₂ → W` with `c` times the inclusion
`W → W₀ ×ᵇ W`, so that `ContMDiffSection.inrBilin G₀ W₀ c q x v w = (0, c • q x v w)`. -/
def inrBilin (c : 𝕜) (q : Cₛ^n⟮I; F₁ →L[𝕜] F₂ →L[𝕜] G, fun x ↦ E₁ x →L[𝕜] E₂ x →L[𝕜] W x⟯) :
    Cₛ^n⟮I; F₁ →L[𝕜] F₂ →L[𝕜] G₀ × G, fun x ↦ E₁ x →L[𝕜] E₂ x →L[𝕜] (W₀ ×ᵇ W) x⟯ :=
  ((compSection I n G W (G₀ × G) (W₀ ×ᵇ W) F₂ E₂).clmApply
    (c • inrSection I n G₀ W₀ G W)).clmComp q

omit [∀ x, IsTopologicalAddGroup (E₂ x)] in
@[simp]
theorem inrBilin_apply (c : 𝕜)
    (q : Cₛ^n⟮I; F₁ →L[𝕜] F₂ →L[𝕜] G, fun x ↦ E₁ x →L[𝕜] E₂ x →L[𝕜] W x⟯) (x : M) (v : E₁ x)
    (w : E₂ x) : inrBilin G₀ W₀ c q x v w = (0, c • q x v w) := by
  simp [inrBilin]

end Bilin

end ContMDiffSection
