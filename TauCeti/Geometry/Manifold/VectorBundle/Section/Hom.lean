/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# Sections, dual sections and the trivial line

Smooth sections of a vector bundle `V` and of its dual `Hom(V, ℝ)` give smooth sections of hom
bundles to and from the trivial line `Bundle.Trivial M ℝ`:

* a section `e` of `V` is the bundle homomorphism `ℝ → V`, `r ↦ r e`
  (`ContMDiffSection.toSpanSingleton`);
* a section `σ` of the dual of `V` pulls back along a smooth map `g` to the section `x ↦ σ (g x)`
  of the dual of the pullback bundle `g*V` (`ContMDiffSection.pullbackDual`);
* a section `σ` of the dual of `V` and a section `e` of `V` pair to the smooth function
  `x ↦ σ x (e x)` (`ContMDiffSection.dualPairing`).
-/

public noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace ContMDiffSection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

/-- The pairing `x ↦ σ x (e x)` of a smooth section `σ` of the dual of `V` with a smooth section
`e` of `V`, a smooth function. -/
def dualPairing (σ : Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] Trivial M ℝ x⟯) (e : Cₛ^∞⟮I; F, V⟯) :
    C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ σ x (e x), (Bundle.Trivial.contMDiff_mk_iff.1 (σ.contMDiff.clm_bundle_apply
    e.contMDiff)).2⟩

@[simp]
theorem dualPairing_apply (σ : Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] Trivial M ℝ x⟯)
    (e : Cₛ^∞⟮I; F, V⟯) (x : M) : σ.dualPairing e x = σ x (e x) :=
  (rfl)

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]

/-- A smooth section `e` of a vector bundle `V`, read as the smooth bundle homomorphism
`ℝ → V`, `r ↦ r e`, from the trivial line bundle. -/
def toSpanSingleton [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    [ContMDiffVectorBundle ∞ F V I] (e : Cₛ^∞⟮I; F, V⟯) :
    Cₛ^∞⟮I; ℝ →L[ℝ] F, fun x ↦ Trivial M ℝ x →L[ℝ] V x⟯ where
  toFun x := ContinuousLinearMap.toSpanSingleton ℝ (e x)
  contMDiff_toFun := (TauCeti.Manifold.contMDiff_hom_iff _).2 fun _ hg ↦
    (Bundle.Trivial.contMDiff_mk_iff.1 hg).2.smul_section e.contMDiff

@[simp]
theorem toSpanSingleton_apply [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    [ContMDiffVectorBundle ∞ F V I] (e : Cₛ^∞⟮I; F, V⟯) (x : M) :
    e.toSpanSingleton x = ContinuousLinearMap.toSpanSingleton ℝ (e x) :=
  (rfl)

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [T2Space N] [IsManifold I' ∞ N] [FiniteDimensional ℝ F] [IsManifold I ∞ M]
  [ContMDiffVectorBundle ∞ F V I]

/-- The pullback `x ↦ σ (g x)` of a smooth section `σ` of the dual bundle `Hom(V, ℝ)` along a smooth
map `g`, a smooth section of the dual `Hom(g*V, ℝ)` of the pullback bundle. -/
def pullbackDual (σ : Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] Trivial M ℝ x⟯)
    (g : C^∞⟮I', N; I, M⟯) :
    Cₛ^∞⟮I'; F →L[ℝ] ℝ, fun x ↦ ((g : C(N, M)) *ᵖ V) x →L[ℝ] Trivial N ℝ x⟯ where
  toFun x := σ (g x)
  contMDiff_toFun := (TauCeti.Manifold.contMDiff_hom_iff (V := (g : C(N, M)) *ᵖ V)
    (W := Trivial N ℝ) _).2 fun _ hs ↦ Bundle.Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id,
      (Bundle.Trivial.contMDiff_mk_iff.1 ((σ.contMDiff.comp g.contMDiff).clm_bundle_apply
        ((Bundle.Pullback.contMDiff_iff (g : C(N, M)) g.contMDiff).1 hs).2)).2⟩

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [IsManifold I ∞ M] in
@[simp]
theorem pullbackDual_apply (σ : Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] Trivial M ℝ x⟯)
    (g : C^∞⟮I', N; I, M⟯) (x : N) :
    σ.pullbackDual g x = σ (g x) :=
  (rfl)

end ContMDiffSection
