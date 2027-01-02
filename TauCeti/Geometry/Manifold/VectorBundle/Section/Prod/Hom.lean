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
# Smooth bundle maps and bilinear maps of direct-sum bundles

Let `W₀` and `W` be smooth vector bundles over a manifold. The inclusion of the second summand
`W → W₀ ×ᵇ W`, `w ↦ (0, w)`, is a `C^n` section of the bundle `Hom(W, W₀ ×ᵇ W)`
(`ContMDiffSection.inrSection`), over any complete nontrivially normed field and for `W` of finite
rank. Applied to a `C^n` section of `W`, it is `ContMDiffSection.inrLinearMap`. When both bundles
have finite rank, the inclusion of the first summand and the two projections are `C^n` bundle maps
in the same way (`ContMDiffSection.inlSection`, `ContMDiffSection.fstSection`,
`ContMDiffSection.sndSection`). Composing a `C^n` fibrewise bilinear map `E₁ × E₂ → W` with the
inclusion of the second summand and a scalar gives a `C^n` fibrewise bilinear map
`E₁ × E₂ → W₀ ×ᵇ W` with values in the second summand (`ContMDiffSection.inrBilin`), built from the
composition of bundle maps (`ContMDiffSection.compSection`).

Two fibrewise bilinear maps `q : E₂ × E₂ → W₀` and `h : E₁ × E₂ → W` combine to the fibrewise
bilinear map `((v, w), (v', w')) ↦ (q(w, w'), h(v, w'))` on `E₁ ×ᵇ E₂` with values in `W₀ ×ᵇ W`
(`ContMDiffSection.prodBilin`). Its restriction to the diagonal is the quadratic map
`(v, w) ↦ (q(w, w), h(v, w))`, the form of the quadratic terms in equations for a connection `v` and
a section `w` of an associated bundle.

## Main definitions

* `ContMDiffSection.inrSection`: the inclusion `W → W₀ ×ᵇ W` as a `C^n` hom-bundle section.
* `ContMDiffSection.inlSection`, `ContMDiffSection.fstSection`, `ContMDiffSection.sndSection`: the
  inclusion `W₀ → W₀ ×ᵇ W` and the projections of `W₀ ×ᵇ W` as `C^n` hom-bundle sections.
* `ContMDiffSection.inrBilin`: a `C^n` fibrewise bilinear map followed by the inclusion of `W`.
* `ContMDiffSection.prodBilin`: the fibrewise bilinear map
  `((v, w), (v', w')) ↦ (q(w, w'), h(v, w'))` on a direct sum.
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

section FiniteDimensional

variable [FiniteDimensional 𝕜 G₀]

variable (I n G₀ W₀ G W) in
/-- **The inclusion of the first summand of a direct sum of vector bundles**, `w ↦ (w, 0)`, as a
`C^n` section of `Hom(W₀, W₀ ×ᵇ W)`. -/
def inlSection : Cₛ^n⟮I; G₀ →L[𝕜] G₀ × G, fun x ↦ W₀ x →L[𝕜] (W₀ ×ᵇ W) x⟯ where
  toFun x := ContinuousLinearMap.inl 𝕜 (W₀ x) (W x)
  contMDiff_toFun := (TauCeti.contMDiff_hom_bundle_iff _).2 Bundle.Prod.contMDiff_inl

omit [FiniteDimensional 𝕜 G] in
@[simp]
theorem inlSection_apply (x : M) (w : W₀ x) : inlSection I n G₀ W₀ G W x w = (w, 0) := by
  simp [inlSection]

omit [FiniteDimensional 𝕜 G] in
/-- Applying `ContMDiffSection.inlSection` to a `C^n` section `s` of `W₀` gives the section
`(s, 0)` of `W₀ ×ᵇ W`. -/
@[simp]
theorem clmApply_inlSection (s : Cₛ^n⟮I; G₀, W₀⟯) :
    (inlSection I n G₀ W₀ G W).clmApply s = inlLinearMap 𝕜 I G₀ G n W₀ W s :=
  ContMDiffSection.ext fun x ↦ by simp

variable (I n G₀ W₀ G W) in
/-- **The projection of a direct sum of vector bundles onto its first summand**, `(v, w) ↦ v`, as a
`C^n` section of `Hom(W₀ ×ᵇ W, W₀)`. -/
def fstSection : Cₛ^n⟮I; G₀ × G →L[𝕜] G₀, fun x ↦ (W₀ ×ᵇ W) x →L[𝕜] W₀ x⟯ where
  toFun x := ContinuousLinearMap.fst 𝕜 (W₀ x) (W x)
  contMDiff_toFun := (TauCeti.contMDiff_hom_bundle_iff _).2 Bundle.Prod.contMDiff_fst

omit [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul 𝕜 (W x)] in
@[simp]
theorem fstSection_apply (x : M) (v : (W₀ ×ᵇ W) x) : fstSection I n G₀ W₀ G W x v = v.1 := by
  simp [fstSection]

omit [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul 𝕜 (W x)] in
/-- Applying `ContMDiffSection.fstSection` to a `C^n` section `s` of `W₀ ×ᵇ W` gives its first
component. -/
@[simp]
theorem clmApply_fstSection (s : Cₛ^n⟮I; G₀ × G, W₀ ×ᵇ W⟯) :
    (fstSection I n G₀ W₀ G W).clmApply s = fstLinearMap 𝕜 I G₀ G n W₀ W s :=
  ContMDiffSection.ext fun x ↦ by simp

variable (I n G₀ W₀ G W) in
/-- **The projection of a direct sum of vector bundles onto its second summand**, `(v, w) ↦ w`, as
a `C^n` section of `Hom(W₀ ×ᵇ W, W)`. -/
def sndSection : Cₛ^n⟮I; G₀ × G →L[𝕜] G, fun x ↦ (W₀ ×ᵇ W) x →L[𝕜] W x⟯ where
  toFun x := ContinuousLinearMap.snd 𝕜 (W₀ x) (W x)
  contMDiff_toFun := (TauCeti.contMDiff_hom_bundle_iff _).2 Bundle.Prod.contMDiff_snd

omit [∀ x, IsTopologicalAddGroup (W₀ x)] [∀ x, ContinuousSMul 𝕜 (W₀ x)] in
@[simp]
theorem sndSection_apply (x : M) (v : (W₀ ×ᵇ W) x) : sndSection I n G₀ W₀ G W x v = v.2 := by
  simp [sndSection]

omit [∀ x, IsTopologicalAddGroup (W₀ x)] [∀ x, ContinuousSMul 𝕜 (W₀ x)] in
/-- Applying `ContMDiffSection.sndSection` to a `C^n` section `s` of `W₀ ×ᵇ W` gives its second
component. -/
@[simp]
theorem clmApply_sndSection (s : Cₛ^n⟮I; G₀ × G, W₀ ×ᵇ W⟯) :
    (sndSection I n G₀ W₀ G W).clmApply s = sndLinearMap 𝕜 I G₀ G n W₀ W s :=
  ContMDiffSection.ext fun x ↦ by simp

end FiniteDimensional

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

variable [FiniteDimensional 𝕜 F₁] [∀ x, IsTopologicalAddGroup (E₁ x)]
  [∀ x, ContinuousSMul 𝕜 (E₁ x)] [FiniteDimensional 𝕜 G₀]

/-- **A bilinear map on a direct sum of vector bundles.** For `C^n` fibrewise bilinear maps
`q : E₂ × E₂ → W₀` and `h : E₁ × E₂ → W`, the `C^n` fibrewise bilinear map
`((v, w), (v', w')) ↦ (q(w, w'), h(v, w'))` on `E₁ ×ᵇ E₂` with values in `W₀ ×ᵇ W`. -/
def prodBilin (q : Cₛ^n⟮I; F₂ →L[𝕜] F₂ →L[𝕜] G₀, fun x ↦ E₂ x →L[𝕜] E₂ x →L[𝕜] W₀ x⟯)
    (h : Cₛ^n⟮I; F₁ →L[𝕜] F₂ →L[𝕜] G, fun x ↦ E₁ x →L[𝕜] E₂ x →L[𝕜] W x⟯) :
    Cₛ^n⟮I; F₁ × F₂ →L[𝕜] F₁ × F₂ →L[𝕜] G₀ × G,
      fun x ↦ (E₁ ×ᵇ E₂) x →L[𝕜] (E₁ ×ᵇ E₂) x →L[𝕜] (W₀ ×ᵇ W) x⟯ :=
  compBilin (inlSection I n G₀ W₀ G W) q (sndSection I n F₁ E₁ F₂ E₂)
      (sndSection I n F₁ E₁ F₂ E₂) +
    compBilin (inrSection I n G₀ W₀ G W) h (fstSection I n F₁ E₁ F₂ E₂)
      (sndSection I n F₁ E₁ F₂ E₂)

@[simp]
theorem prodBilin_apply (q : Cₛ^n⟮I; F₂ →L[𝕜] F₂ →L[𝕜] G₀, fun x ↦ E₂ x →L[𝕜] E₂ x →L[𝕜] W₀ x⟯)
    (h : Cₛ^n⟮I; F₁ →L[𝕜] F₂ →L[𝕜] G, fun x ↦ E₁ x →L[𝕜] E₂ x →L[𝕜] W x⟯) (x : M)
    (v w : E₁ x × E₂ x) : prodBilin q h x v w = (q x v.2 w.2, h x v.1 w.2) := by
  simp [prodBilin]

end Bilin

end ContMDiffSection
