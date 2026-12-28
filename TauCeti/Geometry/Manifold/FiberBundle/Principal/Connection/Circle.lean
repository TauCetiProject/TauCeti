/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.Circle
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection

/-!
# Connection forms on principal circle bundles

Let `A` be a connection form on a principal circle bundle. Reading its values through the
coordinate `TauCeti.circleGroupLieAlgebraEquiv` of the Lie algebra of the circle, which sends the
generator `ξ` of `t ↦ exp (i t)` to `1`, makes it a real form `a`. On the vertical generator `V`,
the fundamental vector field of `ξ`, this real form takes the value `1`:
`a(V) = 1`, in namespace `TauCeti.PrincipalBundle.IsConnectionForm`
(`circleGroupLieAlgebraEquiv_apply_rightFundamentalVectorField_circleGroupLieAlgebraGenerator`).
-/

public section

open Bundle Manifold
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle.IsConnectionForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {A : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) (EuclideanSpace ℝ (Fin 1)) 1}

/-- The real connection form takes the value `1` on the vertical generator: `a(V) = 1`. -/
@[simp]
theorem circleGroupLieAlgebraEquiv_apply_rightFundamentalVectorField_circleGroupLieAlgebraGenerator
    (hA : IsConnectionForm A) (p : ManifoldTotalSpace Circle P) :
    circleGroupLieAlgebraEquiv
        (A.val p ![rightFundamentalVectorField (I := 𝓡 1) (G := Circle)
          (I.prod (𝓡 1)) circleGroupLieAlgebraGenerator p]) = 1 :=
  -- The connection value is read in the model space `EuclideanSpace ℝ (Fin 1)`, which is the Lie
  -- algebra `GroupLieAlgebra (𝓡 1) Circle` by definition.
  (congrArg circleGroupLieAlgebraEquiv (hA.apply_rightFundamentalVectorField p _)).trans
    circleGroupLieAlgebraEquiv_circleGroupLieAlgebraGenerator

end TauCeti.PrincipalBundle.IsConnectionForm
