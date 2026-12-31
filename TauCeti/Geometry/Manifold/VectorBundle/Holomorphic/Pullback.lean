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
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Pullback

/-!
# The operator `∂bar` and holomorphic pullbacks

Let `V` be a holomorphic vector bundle over a complex manifold `M` and `f : N → M` a holomorphic map
of complex manifolds. The Cauchy–Riemann operators of `V` and of the pullback bundle `f *ᵖ V`
commute with pulling back, `∂bar (s ∘ f) = (∂bar s) ∘ df` (`TauCeti.dbarSection_comp`).

More generally, for a pseudoholomorphic map `f` of almost complex manifolds the `(0,1)`-part of the
pulled back one-form `η ∘ df` with values in `f *ᵖ V` is the pullback `η^{0,1} ∘ df` of the
`(0,1)`-part of `η`
(`TauCeti.SmoothAlmostComplexStructure.zeroOnePart_comp_mfderiv_apply_of_isPseudoholomorphicAt`).

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter V, §12.
-/

public section

open Bundle FiberBundle
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

namespace SmoothAlmostComplexStructure

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℂ (V x)]

/-- **The `(0,1)`-part commutes with pseudoholomorphic pullback**: `(η ∘ df)^{0,1} = η^{0,1} ∘ df`
for a one-form `η` at `f x` with values in `V`, where `η ∘ df` has values in `f *ᵖ V`. -/
theorem zeroOnePart_comp_mfderiv_apply_of_isPseudoholomorphicAt
    {j : SmoothAlmostComplexStructure I' N} {J : SmoothAlmostComplexStructure I M} {f : N → M}
    {x : N} (hf : IsPseudoholomorphicAt j J f x) (η : TangentSpace I (f x) →L[ℝ] V (f x))
    (v : TangentSpace I' x) :
    j.zeroOnePart (V := f *ᵖ V) (η.comp (mfderiv I' I f x)) v =
      J.zeroOnePart η (mfderiv I' I f x v) := by
  refine (zeroOnePart_apply (V := f *ᵖ V) _ v).trans ?_
  -- The fibre of `f *ᵖ V` at `x` is `V (f x)` by definition, with the same operations. `rw` does
  -- not identify them, so both sides are first restated in `V (f x)`.
  change (2⁻¹ : ℝ) • (η (mfderiv I' I f x v) + Complex.I • η (mfderiv I' I f x (j x v))) =
    J.zeroOnePart η (mfderiv I' I f x v)
  rw [zeroOnePart_apply, hf.mfderiv_apply_commute]

end SmoothAlmostComplexStructure

open SmoothAlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {N : Type*} [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]

/-- **`∂bar` commutes with holomorphic pullback.** For a map `f` complex differentiable at `x` and a
section `s` real differentiable at `f x`, `∂bar (s ∘ f) = (∂bar s) ∘ df` at `x`. -/
theorem dbarSection_comp [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
    [∀ x, IsScalarTower ℝ ℂ (V x)] [ContMDiffVectorBundle 1 F V 𝓘(ℂ, E)]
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
