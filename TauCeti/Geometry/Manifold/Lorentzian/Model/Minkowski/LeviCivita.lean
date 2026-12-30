/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Model.Minkowski
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Geodesic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Flat.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.ModelSpace

/-!
# The Levi-Civita connection of Minkowski space

Minkowski space `ℝ × E`, with the constant metric `-dt² + ⟪dx, dx⟫`, is flat: its Levi-Civita
connection is the Fréchet derivative on differentiable vector fields. So its curvature tensor
vanishes and its affine lines are geodesics.

## Main results

* `TauCeti.Manifold.leviCivita_minkowskiMetric_eq_fderiv`: Minkowski space is flat.
* `TauCeti.Manifold.curvatureTensor_minkowskiMetric`: its curvature tensor vanishes.
* `TauCeti.Manifold.isGeodesicOn_add_smul_minkowskiMetric`: affine lines are geodesics.

## References

* B. O'Neill, *Semi-Riemannian Geometry*, Academic Press, 1983, Chapter 3: the natural connection of
  semi-Euclidean space.
-/

public section

noncomputable section

open Set CovariantDerivative
open scoped ContDiff Manifold

namespace TauCeti.Manifold

open ContMDiffNondegenerateMetric LorentzianMetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ∞ω}
  {cov : CovariantDerivative 𝓘(ℝ, ℝ × E) (ℝ × E) (fun x : ℝ × E ↦ TangentSpace 𝓘(ℝ, ℝ × E) x)}

/-- **Minkowski space is flat**: its Levi-Civita connection is the Fréchet derivative on vector
fields differentiable at the point. -/
theorem leviCivita_minkowskiMetric_eq_fderiv
    (hcov : (minkowskiMetric E k).val.IsLeviCivitaConnection cov)
    {V : Π p : ℝ × E, TangentSpace 𝓘(ℝ, ℝ × E) p} {p : ℝ × E} (hV : DifferentiableAt ℝ V p)
    (v : TangentSpace 𝓘(ℝ, ℝ × E) p) : cov V p v = fderiv ℝ V p v :=
  hcov.isMetricCompatible.eq_fderiv_of_forall_apply_eq hcov.isTorsionFree (B := lorentzForm)
    (fun q v w ↦ by
      rw [val_apply, minkowskiMetric_apply, ← toBilinForm_lorentzForm]
      exact ContinuousLinearMap.toBilinForm_apply lorentzForm v w) hV v

/-- The curvature tensor of Minkowski space vanishes. -/
theorem curvatureTensor_minkowskiMetric [ContMDiffCovariantDerivative cov ∞]
    (hcov : (minkowskiMetric E k).val.IsLeviCivitaConnection cov) (p : ℝ × E) :
    cov.curvatureTensor p = 0 := by
  -- Extend the three tangent vectors to constant vector fields, which are smooth and parallel.
  let X (a : ℝ × E) (q : ℝ × E) : TangentSpace 𝓘(ℝ, ℝ × E) q := a
  have hX (a : ℝ × E) :
      ContMDiff 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ × E)).tangent ∞ (T% (X a)) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  have hpar (a : ℝ × E) : cov (X a) = 0 := by
    ext q v
    rw [leviCivita_minkowskiMetric_eq_fderiv hcov (differentiableAt_const a) v]
    exact congrArg (· v) (fderiv_const_apply (𝕜 := ℝ) (E := ℝ × E) (x := q) a)
  have h0 : (fun q : ℝ × E ↦ (0 : TangentSpace 𝓘(ℝ, ℝ × E) q)) = X 0 := rfl
  have hR (a b c : ℝ × E) : cov.curvatureOperator (X a) (X b) (X c) p = 0 := by
    rw [curvatureOperator_apply]
    simp only [hpar, Pi.zero_apply, zero_apply]
    rw [h0, hpar]
    simp
  ext u v w
  exact (cov.curvatureTensor_apply p (hX u) (hX v) (hX w)).trans (hR u v w)

/-- **Affine lines are geodesics** of Minkowski space. -/
theorem isGeodesicOn_add_smul_minkowskiMetric
    (hcov : (minkowskiMetric E k).val.IsLeviCivitaConnection cov) (p v : ℝ × E) :
    cov.IsGeodesicOn (fun s : ℝ ↦ p + s • v) univ :=
  isGeodesicOn_add_smul_of_eq_fderiv
    (fun _ _ v hV ↦ leviCivita_minkowskiMetric_eq_fderiv hcov hV v) p v

end TauCeti.Manifold
