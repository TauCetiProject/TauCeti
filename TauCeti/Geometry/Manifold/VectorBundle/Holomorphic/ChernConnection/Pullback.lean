/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.ChernConnection.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ChernConnection.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Pullback.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.Pullback

/-!
# The Chern connection of a holomorphic pullback

Let `V` be a holomorphic vector bundle with a Hermitian metric over a complex manifold `M`, and let
`f : N → M` be a holomorphic map of complex manifolds. The pullback bundle `f *ᵖ V` is a holomorphic
vector bundle over `N` with the pulled back metric. Since `∂bar` commutes with pulling back
(`MDifferentiableAt.dbarSection_comp`), the Chern connection of `f *ᵖ V` is the pullback of the
Chern connection of `V` (`TauCeti.isChernConnection_pullback_chernConnection`,
`TauCeti.chernConnection_pullback_apply`). On a pulled back section it is `∇ (s ∘ f) = (∇ s) ∘ df`
(`TauCeti.chernConnection_pullback_comp`), and its curvature is `R(df u, df v)`
(`TauCeti.curvatureTensor_chernConnection_pullback`).

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter V, (12.1)–(12.4).
-/

public section

open Bundle Set
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {N : Type*} [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  (hV : ∀ x (v w : V x), inner ℝ (Complex.I • v) (Complex.I • w) = inner ℝ v w)

section Connection

variable [ContMDiffVectorBundle 1 F V 𝓘(ℂ, E)] [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 F V]
  {f : C(N, M)} [ContMDiffVectorBundle 1 F ((f : N → M) *ᵖ V) 𝓘(ℂ, E')]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E') 1 F ((f : N → M) *ᵖ V)]

/-- **The pullback of the Chern connection is the Chern connection of the pullback.** Along a
holomorphic map `f`, the pullback of the Chern connection of a Hermitian holomorphic vector bundle
`V` is complex linear, preserves the pulled back metric and has `(0,1)`-part the operator `∂bar` of
`f *ᵖ V`. -/
theorem isChernConnection_pullback_chernConnection (hf : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) f) :
    IsChernConnection (ofComplexManifold E' N) (dbarSection E' F (V := (f : N → M) *ᵖ V))
      ((chernConnection E F V hV).pullback (J := 𝓘(ℝ, E')) f) :=
  (isChernConnection_chernConnection hV).pullback
    (isPseudoholomorphic_ofComplexManifold_iff.2 hf)
    (isRealCauchyRiemannOperator_dbarSection (V := (f : N → M) *ᵖ V))
    fun _ x hs v ↦ (hf x).dbarSection_comp hs v

/-- **The Chern connection of a holomorphic pullback** is the pullback of the Chern connection, on
the sections real differentiable at the point. -/
theorem chernConnection_pullback_apply (hf : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) f)
    {σ : Π x : N, ((f : N → M) *ᵖ V) x} {x : N}
    (hσ : MDifferentiableAt 𝓘(ℝ, E') (𝓘(ℝ, E').prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (f : N → M) *ᵖ V) y (σ y)) x) :
    chernConnection E' F ((f : N → M) *ᵖ V) (fun x ↦ hV (f x)) σ x =
      (chernConnection E F V hV).pullback (J := 𝓘(ℝ, E')) f σ x :=
  ((isChernConnection_pullback_chernConnection hV hf).apply_eq_chernConnection
    (V := (f : N → M) *ᵖ V) (fun x ↦ hV (f x)) hσ).symm

/-- The Chern connection of a holomorphic pullback on a pulled back section:
`∇ (s ∘ f) = (∇ s) ∘ df`. -/
theorem chernConnection_pullback_comp (hf : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) f)
    {s : Π x : M, V x} {x : N}
    (hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) (f x)) :
    chernConnection E' F ((f : N → M) *ᵖ V) (fun x ↦ hV (f x)) (fun y ↦ s (f y)) x =
      (chernConnection E F V hV s (f x)).comp (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) f x) := by
  have hfℝ := (hf x).restrictScalars_modelWithCornersSelf ℝ
  have hsf := Manifold.mdifferentiableAt_sectionPullback f hfℝ hs
  simp only [sectionPullback_apply] at hsf
  rw [chernConnection_pullback_apply hV hf hsf]
  exact CovariantDerivative.pullback_apply_comp _ f hfℝ hs

end Connection

section Curvature

variable [FiniteDimensional ℂ E'] [T2Space N] {f : C(N, M)}
  [ContMDiffVectorBundle ∞ F ((f : N → M) *ᵖ V) 𝓘(ℂ, E')]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E') ∞ F ((f : N → M) *ᵖ V)]

/-- The Chern connection of a holomorphic pullback of a bundle with a smooth metric is smooth. This
is `TauCeti.contMDiffCovariantDerivative_chernConnection` for the bundle `f *ᵖ V`, which instance
search does not apply to it. -/
instance contMDiffCovariantDerivative_chernConnection_pullback :
    (chernConnection E' F ((f : N → M) *ᵖ V)
      (fun x ↦ hV (f x))).ContMDiffCovariantDerivative ∞ :=
  contMDiffCovariantDerivative_chernConnection (V := (f : N → M) *ᵖ V) _

/-- **The curvature of a holomorphic pullback.** For a smooth Hermitian metric on `V` and a
holomorphic map `f`, the curvature of the Chern connection of `f *ᵖ V` at `x` on `u` and `v` is the
curvature of the Chern connection of `V` at `f x` on `df u` and `df v`. -/
theorem curvatureTensor_chernConnection_pullback [FiniteDimensional ℂ E] [T2Space M]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)] [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ F V]
    (hf : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) f) (x : N) (u v : TangentSpace 𝓘(ℝ, E') x)
    (w : V (f x)) :
    (chernConnection E' F ((f : N → M) *ᵖ V) (fun x ↦ hV (f x))).curvatureTensor x u v w =
      (chernConnection E F V hV).curvatureTensor (f x) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) f x u)
        (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) f x v) w := by
  have hfℝ : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ f := hf.contMDiff_real
  have := CovariantDerivative.contMDiffCovariantDerivative_pullback (chernConnection E F V hV) hfℝ
  rw [CovariantDerivative.curvatureTensor_congr _ (fun σ hσ y ↦
    chernConnection_pullback_apply hV hf (hσ.mdifferentiable (by simp) y)) x]
  exact CovariantDerivative.curvatureTensor_pullback (chernConnection E F V hV) ⟨f, hfℝ⟩ x u v w

end Curvature

end TauCeti
