/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.CauchyRiemann
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Pullback

/-!
# The operator `∂bar` and holomorphic pullbacks

Let `V` be a holomorphic vector bundle over a complex manifold `M` and `f : N → M` a holomorphic map
of complex manifolds. The Cauchy–Riemann operators of `V` and of the pullback bundle `f *ᵖ V`
commute with pulling back, `∂bar (s ∘ f) = (∂bar s) ∘ df` (`MDifferentiableAt.dbarSection_comp`).

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter V, §12.
-/

public section

open Bundle FiberBundle
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {N : Type*} [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]

/-- **`∂bar` commutes with holomorphic pullback.** For a map `f` complex differentiable at `x` and a
section `s` real differentiable at `f x`, `∂bar (s ∘ f) = (∂bar s) ∘ df` at `x`. -/
theorem _root_.MDifferentiableAt.dbarSection_comp [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
    [VectorBundle ℂ F V] [∀ x, IsScalarTower ℝ ℂ (V x)] [ContMDiffVectorBundle 1 F V 𝓘(ℂ, E)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
    {f : C(N, M)} [ContMDiffVectorBundle 1 F ((f : N → M) *ᵖ V) 𝓘(ℂ, E')] {s : Π x : M, V x} {x : N}
    (hf : MDifferentiableAt 𝓘(ℂ, E') 𝓘(ℂ, E) f x)
    (hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) (f x))
    (v : TangentSpace 𝓘(ℝ, E') x) :
    dbarSection E' F (V := (f : N → M) *ᵖ V) (fun y ↦ s (f y)) x v =
      dbarSection E F s (f x) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) f x v) := by
  let e := trivializationAt F V (f x)
  have hx : f x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (f x)
  have hsf : MDifferentiableAt 𝓘(ℝ, E') (𝓘(ℝ, E').prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (f : N → M) *ᵖ V) y (s (f y))) x := by
    simpa only [sectionPullback_apply] using
      Manifold.mdifferentiableAt_sectionPullback f (hf.restrictScalars_modelWithCornersSelf ℝ) hs
  -- The coordinates of `s ∘ f` are those of `s`, composed with `f`.
  have hcoord : (fun y ↦ (e.pullback f ⟨y, s (f y)⟩).2) = (fun y ↦ (e ⟨y, s y⟩).2) ∘ f :=
    funext fun y ↦ by
      rw [Trivialization.pullback_apply, Pullback.lift_mk, Function.comp_apply]
  rw [dbarSection_eq_symmL_comp_dbarFunction e hx hs,
    dbarSection_eq_symmL_comp_dbarFunction (e.pullback f) hx hsf, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Trivialization.symmL_apply _ hx,
    Trivialization.symmL_apply (e.pullback f) hx, hcoord, Trivialization.symm_pullback e f hx]
  have h := dbarFunction_comp_of_isPseudoholomorphicAt
    (isPseudoholomorphicAt_ofComplexManifold_iff.2 hf)
    ((e.mdifferentiableAt_section_iff _ s hx).1 hs)
  -- The fibre of `f *ᵖ V` at `x` is `V (f x)` by definition, so `e.symm (f x)` has values in both.
  exact congrArg (e.symm (f x)) (DFunLike.congr_fun h v)

end TauCeti
