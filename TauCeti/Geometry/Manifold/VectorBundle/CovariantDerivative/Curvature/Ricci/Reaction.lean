/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Endomorphism
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann

/-!
# Ricci reaction contractions

The raised Ricci tensor pairs by trace with the raised middle-slot curvature form.
The orthonormal coordinate formula computes this trace.

* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
-/

public noncomputable section

open Bundle TauCeti TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- The trace of the composite of the raised Ricci and curvature forms is the orthonormal
coefficient contraction in the two middle slots of curvature. -/
theorem trace_ricciEndomorphism_comp_riemannCurvatureTensorMiddleSlice_eq_sum
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (hg : ∀ a c : TangentSpace I x, g x a c = ⟪a, c⟫) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x)
        ((cov.ricciEndomorphism g x).toLinearMap ∘ₗ
          bilinFormToEnd (cov.riemannCurvatureTensorMiddleSlice x u v)) =
      ∑ i, ∑ j, cov.ricciTensor x (b j) (b i) *
        ⟪cov.curvatureTensor x u (b i) (b j), v⟫ := by
  rw [cov.ricciEndomorphism_toLinearMap_eq_bilinFormToEnd g x hg,
    LinearMap.BilinForm.trace_bilinFormToEnd_comp_bilinFormToEnd b]
  simp only [riemannCurvatureTensorMiddleSlice_apply]

end CovariantDerivative
