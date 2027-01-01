/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Pullback

/-!
# The pullback of the connection on a Hom bundle

Connections on `V` and `W` induce a connection on `Hom(V, W)` (`CovariantDerivative.hom`), and pull
back along a map `f : N → M` to `f *ᵖ V` and `f *ᵖ W` (`CovariantDerivative.pullback`). The two
constructions commute: for a section `A` of `Hom(V, W)`, the covariant derivative of `A ∘ f`, a
section of `Hom(f *ᵖ V, f *ᵖ W)`, is `∇ (A ∘ f) = (∇ A) ∘ df`
(`CovariantDerivative.hom_pullback_comp`). In particular the pullback of a parallel homomorphism,
such as a parallel complex structure, is parallel (`CovariantDerivative.hom_pullback_eq_zero`).
-/

public section

open Bundle
open scoped Manifold

noncomputable section

namespace CovariantDerivative

open TauCeti TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [ContMDiffVectorBundle 1 F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul 𝕜 (W x)]
  [FiberBundle G W] [VectorBundle 𝕜 G W] [ContMDiffVectorBundle 1 G W I]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  (covV : CovariantDerivative I F V) (covW : CovariantDerivative I G W)

/-- **The induced connection on a Hom bundle commutes with pullback.** For a map `f` differentiable
at `x` and a section `A` of `Hom(V, W)` differentiable at `f x`, the covariant derivative of the
section `A ∘ f` of `Hom(f *ᵖ V, f *ᵖ W)` is the covariant derivative of `A` composed with the
differential of `f`. -/
theorem hom_pullback_comp (f : C(N, M)) [ContMDiffVectorBundle 1 F ((f : N → M) *ᵖ V) J]
    {A : Π y : M, V y →L[𝕜] W y} {x : N} (hf : MDifferentiableAt J I f x)
    (hA : MDifferentiableAt I (I.prod 𝓘(𝕜, F →L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun z ↦ V z →L[𝕜] W z) y (A y)) (f x)) :
    (covV.pullback (J := J) f).hom (covW.pullback (J := J) f) (fun y ↦ A (f y)) x =
      (covV.hom covW A (f x)).comp (mfderiv J I f x) := by
  have hAf := (Bundle.Pullback.mdifferentiableAt_hom_section_iff (V := V) (W := W) f hf
    fun y ↦ A (f y)).2 (hA.comp x hf)
  ext v w
  -- Every vector of `f *ᵖ V` is the value of a pulled back section `s ∘ f`.
  obtain ⟨s, hs, hsf, rfl⟩ := exists_mdifferentiableAt_sectionPullback_eq (F₀ := F) f hf w
  simp only [sectionPullback_apply] at hsf
  refine ((covV.pullback (J := J) f).hom_apply (covW.pullback (J := J) f) hAf hsf v).trans ?_
  -- The fibres of the pullback bundles at `x` are `V (f x)` and `W (f x)` by definition, but `rw`
  -- does not identify them, so the equations are chained through the original fibres.
  refine Eq.trans ?_ (hom_apply covV covW hA hs (mfderiv J I f x v)).symm
  exact congrArg₂ (· - ·)
    (DFunLike.congr_fun (covW.pullback_apply_comp f hf (hA.clm_bundle_apply hs)) v)
    (congrArg (A (f x)) (DFunLike.congr_fun (covV.pullback_apply_comp f hf hs) v))

/-- **The pullback of a parallel homomorphism is parallel.** For a map `f` differentiable at `x` and
a section `A` of `Hom(V, W)` differentiable and parallel at `f x`, the section `A ∘ f` of
`Hom(f *ᵖ V, f *ᵖ W)` is parallel at `x`. -/
theorem hom_pullback_eq_zero (f : C(N, M)) [ContMDiffVectorBundle 1 F ((f : N → M) *ᵖ V) J]
    {A : Π y : M, V y →L[𝕜] W y} {x : N} (hf : MDifferentiableAt J I f x)
    (hA : MDifferentiableAt I (I.prod 𝓘(𝕜, F →L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun z ↦ V z →L[𝕜] W z) y (A y)) (f x))
    (hpar : covV.hom covW A (f x) = 0) :
    (covV.pullback (J := J) f).hom (covW.pullback (J := J) f) (fun y ↦ A (f y)) x = 0 := by
  refine (hom_pullback_comp covV covW f hf hA).trans ?_
  rw [hpar]
  -- The zero maps into `V (f x) →L[𝕜] W (f x)` and into the fibre of the pullback agree by
  -- definition.
  exact ContinuousLinearMap.zero_comp _

end CovariantDerivative
