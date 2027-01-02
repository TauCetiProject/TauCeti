/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LieAlgebroid.ChevalleyEilenberg
public import TauCeti.Geometry.Manifold.LieAlgebroid.Tangent
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Differential

/-!
# The Chevalley–Eilenberg differential of the tangent Lie algebroid

On a finite-dimensional Hausdorff real manifold, the differential of the tangent Lie algebroid in
degree zero is the differential `f ↦ df` of smooth functions
(`ContMDiffMap.tangent_extDeriv_zero_constOfIsEmptyEquiv`).
-/

public section

open Manifold TauCeti
open scoped ContDiff

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- On the tangent Lie algebroid, the differential of a smooth function `f`, as a cochain of degree
zero, is the covector field `df`, as a cochain of degree one. -/
theorem ContMDiffMap.tangent_extDeriv_zero_constOfIsEmptyEquiv (f : C^∞⟮I, M; ℝ⟯) :
    (LieAlgebroid.tangent I M).extDeriv 0
        (ContMDiffSection.constOfIsEmptyEquiv I E ∞ (TangentSpace I : M → Type _) (Fin 0) f) =
      ContMDiffSection.ofSubsingletonEquiv I E ∞ (TangentSpace I : M → Type _) (Fin 1) 0
        (mvfderivDerivation I M f) := by
  ext x v
  simp
