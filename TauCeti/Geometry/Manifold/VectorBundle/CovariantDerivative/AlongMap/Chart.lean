/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Covariant differentiation along a map, read in a chart

Let `∇` be a connection on the tangent bundle of `M`, `f : N → M` a map from a boundaryless
manifold and `V` a vector field along `f`. In the preferred trivialization at `f x`, the covariant
derivative `∇_v V` at `x` is the derivative, in the extended chart at `x`, of the coordinate reading
of `V`, plus the Christoffel form `Γ(V x, df v)`
(`CovariantDerivative.alongMap_apply_sub_christoffelForm`). The preferred trivialization of the
tangent bundle at a point is the identity on its own fibre, so no change of fibre appears.
-/

public section

open Bundle
open scoped Manifold

noncomputable section

namespace CovariantDerivative

open TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  {F G N : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 F G} [TopologicalSpace N] [ChartedSpace G N] [J.Boundaryless]

/-- **The covariant derivative along a map in a chart.** In the preferred trivialization at `f x`,
the covariant derivative at `x` of a vector field `V` along `f`, minus the Christoffel form
`Γ(V x, df v)`, is the derivative in the chart at `x` of the coordinate reading of `V`. -/
theorem alongMap_apply_sub_christoffelForm
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (f : N → M)
    (V : ∀ x, TangentSpace I (f x)) (x : N) (v : TangentSpace J x) :
    cov.alongMap J f V x v - christoffelForm (Module.finBasis 𝕜 E) (cov.isCovariantDerivativeOn
          (s := (trivializationAt E (TangentSpace I) (f x)).baseSet)) (f x) (V x)
            (mfderiv J I f x v) =
      fderiv 𝕜 (sectionCoord 𝕜 (F := E) f V (f x) ∘ (extChartAt J x).symm)
        (extChartAt J x x) v := by
  rw [alongMap_apply, TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm, add_sub_cancel_right]
  exact symmL_trivializationAt_self (I := I) (f x) _

end CovariantDerivative
