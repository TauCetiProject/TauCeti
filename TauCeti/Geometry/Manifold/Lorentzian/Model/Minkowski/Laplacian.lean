/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.Operator
public import TauCeti.Geometry.Manifold.Lorentzian.Model.Minkowski
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.ModelSpace
import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Minkowski.Trace

/-!
# The Laplacian of the Minkowski metric

On Minkowski space `ℝ × E`, with the metric `-dt² + ⟪dx, dx⟫`, the operator `∇^μ ∇_μ` of the
Levi-Civita connection is `-∂ₜ² + Δ`, minus the d'Alembertian `TauCeti.dAlembertian`. This fixes the
sign of `TauCeti.Manifold.ContMDiffNondegenerateMetric.laplacian` for Lorentzian metrics.

## Main results

* `TauCeti.Manifold.laplacian_minkowskiMetric`: `∇^μ ∇_μ u = -□u` on Minkowski space.

## References

* B. O'Neill, *Semi-Riemannian Geometry*, Academic Press, 1983, Chapter 3: the natural connection of
  semi-Euclidean space.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.Manifold

open ContMDiffNondegenerateMetric LorentzianMetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ∞ω}
  {cov : CovariantDerivative 𝓘(ℝ, ℝ × E) (ℝ × E) (fun x : ℝ × E ↦ TangentSpace 𝓘(ℝ, ℝ × E) x)}

/-- **The Laplacian of Minkowski space** is minus the d'Alembertian, `∇^μ ∇_μ u = -∂ₜ²u + Δu`, at a
point where `u` is `C²`. -/
theorem laplacian_minkowskiMetric (hcov : (minkowskiMetric E k).val.IsLeviCivitaConnection cov)
    (hk : 1 ≤ k) {u : ℝ × E → ℝ} {p : ℝ × E} (hu : ContDiffAt ℝ 2 u p) :
    (minkowskiMetric E k).val.laplacian cov u p = -dAlembertian u p := by
  let g := (minkowskiMetric E k).val
  let b := stdOrthonormalBasis ℝ E
  have hH (v w : ℝ × E) : g p (cov (g.gradient u) p v) w = fderiv ℝ (fderiv ℝ u) p v w :=
    hcov.isMetricCompatible.apply_gradient_eq_fderiv_fderiv_of_forall_apply_eq hcov.isTorsionFree
      hk (B := lorentzForm) (fun q v w ↦ by
        rw [val_apply, minkowskiMetric_apply, ← toBilinForm_lorentzForm]
        -- The tangent vectors `v` and `w` are elements of `ℝ × E` by definition.
        exact ContinuousLinearMap.toBilinForm_apply lorentzForm v w) hu v w
  -- The value of the Hessian form. `TangentSpace 𝓘(ℝ, ℝ × E) p` is `ℝ × E` by definition.
  have hC (v w : ℝ × E) :
      (g p ∘L cov (g.gradient u) p).toBilinForm v w = fderiv ℝ (fderiv ℝ u) p v w :=
    (ContinuousLinearMap.toBilinForm_apply _ v w).trans (hH v w)
  -- The trace formula for the Minkowski form, for a form `B` which is only propositionally equal to
  -- it, as the metric at `p` is.
  have htr (B C : LinearMap.BilinForm ℝ (ℝ × E)) (hB : B.Nondegenerate)
      (h : B = minkowskiForm E) :
      B.traceOf hB C = ∑ i, C (0, b i) (0, b i) - C (1, 0) (1, 0) := by
    subst h
    exact b.traceOf_minkowskiForm C
  rw [laplacian_eq_traceOf, dAlembertian_eq_sub_sum b hu, neg_sub]
  refine (htr _ _ _ (by rw [val_apply, toBilinForm_minkowskiMetric])).trans ?_
  exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ ↦ hC _ _) (hC _ _)

end TauCeti.Manifold
