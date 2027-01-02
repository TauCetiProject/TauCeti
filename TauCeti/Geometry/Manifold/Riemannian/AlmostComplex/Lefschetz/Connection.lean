/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.AlmostComplex.Lefschetz.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Wedge
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.EndomorphismForm

/-!
# Covariant differentiation of the Lefschetz operator

For a metric connection preserving the almost complex structure, wedging with the fundamental
form commutes with the induced connection on forms. The covariant product rule
reduces this to parallelism of the fundamental form.
-/

public section

noncomputable section

open TauCeti Bundle FiberBundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace CovariantDerivative

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] {k : ℕ}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {J : SmoothAlmostComplexStructure I M}

/-- The Lefschetz operator commutes with covariant differentiation in direction `u` at
`x` for a metric connection when the orthogonal almost complex structure is parallel
in that direction at `x`. -/
theorem continuousAlternatingMap_lefschetz
    (hJ : ∀ (x : M) (v w : TangentSpace I x), ⟪J x v, J x w⟫ = ⟪v, w⟫)
    (hm : cov.IsMetricCompatible (M := M) (V := TangentSpace I))
    (a : SmoothForm I M ℝ k) (x : M) (u : TangentSpace I x)
    (hp : cov.hom cov J.toEndomorphism x u = 0) :
    cov.continuousAlternatingMap (Fin (k + 2)) (trivial ℝ) (J.lefschetz hJ k a).val x u =
      (J.almostComplexStructureAt x).formLefschetz k
        (cov.continuousAlternatingMap (Fin k) (trivial ℝ) a.val x u) := by
  rw [J.lefschetz_apply, cov.continuousAlternatingMap_wedge,
    AlmostComplexStructure.formLefschetz_apply, ← J.kahlerTwoForm_apply hJ,
    ← ContinuousAlternatingMap.wedge_def, ← ContinuousAlternatingMap.wedge_def]
  suffices hh : cov.continuousAlternatingMap (Fin 2) (trivial ℝ)
      (J.kahlerTwoForm hJ).val x u = 0 by
    rw [hh, ContinuousAlternatingMap.wedge_zero_right, add_zero]
  ext v
  have hv : v = ![v 0, v 1] := by
    funext j
    fin_cases j <;> rfl
  rw [hv, hm.continuousAlternatingMap_apply_eq_inner_hom_apply
    (J.mdifferentiableAt_toEndomorphism x) ((J.kahlerTwoForm hJ).mdifferentiableAt x)
    (Filter.Eventually.of_forall (J.kahlerTwoForm_apply_two hJ)),
    hp, zero_apply, inner_zero_left, zero_apply]

end CovariantDerivative
