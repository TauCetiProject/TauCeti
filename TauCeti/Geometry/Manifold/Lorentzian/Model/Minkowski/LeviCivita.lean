/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Model.Minkowski
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Geodesic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.IntegralCurve
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.ModelSpace
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The Levi-Civita connection of Minkowski space

Minkowski space `ℝ × E`, with the constant metric `-dt² + ⟪dx, dx⟫`, is flat: its Levi-Civita
connection is the Fréchet derivative. So its affine lines are geodesics.

## Main results

* `TauCeti.Manifold.leviCivita_minkowskiMetric_eq_fderiv`: Minkowski space is flat.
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
  hcov.eq_fderiv_of_forall_apply_eq (B := lorentzForm) (fun q v w ↦ by
    rw [val_apply, minkowskiMetric_apply, ← toBilinForm_lorentzForm]
    exact ContinuousLinearMap.toBilinForm_apply lorentzForm v w) hV v

/-- **Affine lines are geodesics** of Minkowski space. -/
theorem isGeodesicOn_add_smul_minkowskiMetric
    (hcov : (minkowskiMetric E k).val.IsLeviCivitaConnection cov) (p v : ℝ × E) :
    cov.IsGeodesicOn (fun s : ℝ ↦ p + s • v) univ := by
  let X : Π q : ℝ × E, TangentSpace 𝓘(ℝ, ℝ × E) q := fun _ ↦ v
  have hX : IsMIntegralCurveOn (fun s : ℝ ↦ p + s • v) X univ :=
    isMIntegralCurveOn_iff_isIntegralCurveOn.2 fun t _ ↦
      (((hasDerivAt_id' t).smul_const v).const_add p).congr_deriv (one_smul ℝ v) |>.hasDerivWithinAt
  refine isGeodesicOn_of_isMIntegralCurveOn hX uniqueDiffOn_univ
    (fun _ _ ↦ contMDiffAt_vectorSpace_iff_contDiffAt.2 contDiffAt_const)
    fun t _ ↦ ?_
  rw [leviCivita_minkowskiMetric_eq_fderiv hcov (differentiableAt_const v)]
  exact congrArg (· v) (fderiv_const_apply (𝕜 := ℝ) (x := p + t • v) v)

end TauCeti.Manifold
