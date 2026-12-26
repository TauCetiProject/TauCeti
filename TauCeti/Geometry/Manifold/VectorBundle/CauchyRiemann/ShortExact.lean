/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex.Splitting
public import TauCeti.Topology.VectorBundle.RestrictScalars

/-!
# Short exact sequences of operators on complex vector bundles

Let `0 → V₁ -j→ V₂ -q→ V₃ → 0` be a short exact sequence of smooth complex vector bundles over a
Riemann surface, and let `D₁`, `D₂`, `D₃` be operators on their sections with `D₂ (j s) = j ∘ D₁ s`
and `D₃ (q s) = q ∘ D₂ s` for `C¹` sections `s`. The structure `TauCeti.CauchyRiemannShortExact`
extends the short exact sequence of bundles `TauCeti.ComplexBundleShortExact` by these intertwining
relations, for arbitrary operators `D₁`, `D₂` and `D₃` on sections; that they are smooth real
Cauchy–Riemann operators is a separate hypothesis of the results that need it. The sequence of
bundles has a smooth complex linear splitting
(`TauCeti.ComplexBundleShortExact.exists_complexSplitting`), which need not be compatible with the
operators.

The Sobolev realizations of such a sequence, its six-term exact sequence of kernels and cokernels,
the additivity of the index and the isomorphism of determinant lines are in
`TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.ShortExact`.

## Main definitions

* `TauCeti.CauchyRiemannShortExact`: short exact sequences of complex bundle maps that intertwine
  three operators on sections.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedSpace ℂ F₁]
  [IsScalarTower ℝ ℂ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)]
  [∀ x, Module ℝ (V₁ x)] [∀ x, Module ℂ (V₁ x)] [∀ x, IsScalarTower ℝ ℂ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, ContinuousSMul ℝ (V₁ x)] [FiberBundle F₁ V₁] [VectorBundle ℂ F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedSpace ℂ F₂]
  [IsScalarTower ℝ ℂ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, AddCommGroup (V₂ x)]
  [∀ x, Module ℝ (V₂ x)] [∀ x, Module ℂ (V₂ x)] [∀ x, IsScalarTower ℝ ℂ (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℝ (V₂ x)] [FiberBundle F₂ V₂] [VectorBundle ℂ F₂ V₂]
  {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [NormedSpace ℂ F₃]
  [IsScalarTower ℝ ℂ F₃] [FiniteDimensional ℝ F₃]
  {V₃ : M → Type*} [TopologicalSpace (TotalSpace F₃ V₃)] [∀ x, AddCommGroup (V₃ x)]
  [∀ x, Module ℝ (V₃ x)] [∀ x, Module ℂ (V₃ x)] [∀ x, IsScalarTower ℝ ℂ (V₃ x)]
  [∀ x, TopologicalSpace (V₃ x)] [∀ x, IsTopologicalAddGroup (V₃ x)]
  [∀ x, ContinuousSMul ℝ (V₃ x)] [FiberBundle F₃ V₃] [VectorBundle ℂ F₃ V₃]

local instance instVectorBundleRealShortExact₁ : VectorBundle ℝ F₁ V₁ :=
  VectorBundle.restrictScalars ℝ ℂ F₁ V₁

local instance instVectorBundleRealShortExact₂ : VectorBundle ℝ F₂ V₂ :=
  VectorBundle.restrictScalars ℝ ℂ F₂ V₂

local instance instVectorBundleRealShortExact₃ : VectorBundle ℝ F₃ V₃ :=
  VectorBundle.restrictScalars ℝ ℂ F₃ V₃

variable (F₁ F₂ F₃) in
/-- **Short exact sequences of operators on complex bundles.** The smooth, fibrewise complex linear
maps `j : V₁ → V₂` and `q : V₂ → V₃` form a short exact sequence in every fibre and intertwine the
operators `D₁`, `D₂` and `D₃`: `D₂ (j s) = j ∘ D₁ s` and `D₃ (q s) = q ∘ D₂ s` for all `C¹`
sections `s`. The operators are arbitrary maps from sections to one-forms. The results on Sobolev
realizations assume in addition that they are smooth real Cauchy–Riemann operators
(`TauCeti.IsRealCauchyRiemannOperator`, `ContMDiffCovariantDerivativeOn`). -/
structure CauchyRiemannShortExact (j : ∀ x, V₁ x →L[ℂ] V₂ x) (q : ∀ x, V₂ x →L[ℂ] V₃ x)
    (D₁ : (Π x : M, V₁ x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V₁ x)
    (D₂ : (Π x : M, V₂ x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V₂ x)
    (D₃ : (Π x : M, V₃ x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V₃ x) : Prop
    extends ComplexBundleShortExact 𝓘(ℝ, ℂ) F₁ F₂ F₃ ∞ j q where
  /-- The first map intertwines the operators on `C¹` sections. -/
  map_left : ∀ s : Cₛ^1⟮𝓘(ℝ, ℂ); F₁, V₁⟯, ∀ x,
    D₂ (fun y ↦ j y (s y)) x = ((j x).restrictScalars ℝ).comp (D₁ s x)
  /-- The second map intertwines the operators on `C¹` sections. -/
  map_right : ∀ s : Cₛ^1⟮𝓘(ℝ, ℂ); F₂, V₂⟯, ∀ x,
    D₃ (fun y ↦ q y (s y)) x = ((q x).restrictScalars ℝ).comp (D₂ s x)

end TauCeti
