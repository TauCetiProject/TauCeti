/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Model.Minkowski
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.Conformal
import TauCeti.Examples.Geometry.Manifold.VectorBundle.NondegenerateMetric.Conformal.Connection
import TauCeti.Geometry.Manifold.Lorentzian.Model.Minkowski.LeviCivita
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Flat

/-!
# The Ricci tensor of a conformal change of the Minkowski metric

For the Minkowski metric `g = −dt² + ⟪dx, dx⟫` on `ℝ × E`, with `dim E = n`, and the function
`u = t`, the gradient `grad u = −∂_t` is parallel and `g(grad u, grad u) = −1`. By the conformal
transformation law, the Ricci tensor of `ĝ = e^{2t} g` is
`(n − 1) (dt² + g) = (n − 1) ⟪dx, dx⟫`.

This agrees with a direct computation. With `τ = e^t`, the metric is the Robertson–Walker metric
`ĝ = −dτ² + τ² ⟪dx, dx⟫` with flat slices and scale factor `a(τ) = τ`. Its Ricci tensor is
`−n (a'' / a) dτ² + (a a'' + (n − 1) a'²) ⟪dx, dx⟫ = (n − 1) ⟪dx, dx⟫`. The check pins down the
signs of the terms in `du ⊗ du` and `g(grad u, grad u) g`.
-/

public section

noncomputable section

open CovariantDerivative TauCeti TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.Examples.ConformalCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ∞ω}
  {cov cov' : CovariantDerivative 𝓘(ℝ, ℝ × E) (ℝ × E)
    (fun x : ℝ × E ↦ TangentSpace 𝓘(ℝ, ℝ × E) x)}

/-- **Check.** For the Minkowski metric `g = −dt² + ⟪dx, dx⟫` on `ℝ × E`, with `dim E = n`, the
Ricci tensor of `e^{2t} g` is `(n − 1) ⟪dx, dx⟫`. -/
theorem ricciTensor_conformal_minkowski_fst [ContMDiffCovariantDerivative cov ∞]
    [ContMDiffCovariantDerivative cov' ∞]
    (h : (minkowskiMetric E k).val.IsLeviCivitaConnection cov)
    (h' : ((minkowskiMetric E k).val.conformal Prod.fst
      (contMDiff_iff_contDiff.2 contDiff_fst)).IsLeviCivitaConnection cov')
    (hk : 2 ≤ k) (p v w : ℝ × E) :
    cov'.ricciTensor p ((NormedSpace.fromTangentSpace p).symm v)
        ((NormedSpace.fromTangentSpace p).symm w) =
      (Module.finrank ℝ E - 1) * ⟪v.2, w.2⟫_ℝ := by
  have hgrad (q : ℝ × E) : (minkowskiMetric E k).val.gradient Prod.fst q =
      (NormedSpace.fromTangentSpace q).symm (-1, 0) := by
    rw [← inverse_mvfderiv, ConformalConnection.inverse_minkowski_mvfderiv_fst]
  -- The gradient is a constant vector field, so it is parallel.
  have hpar : cov ((minkowskiMetric E k).val.gradient Prod.fst) p = 0 := by
    have hconst : (minkowskiMetric E k).val.gradient Prod.fst = fun _ ↦ ((-1, 0) : ℝ × E) :=
      funext hgrad
    rw [hconst, apply_const_eq_zero_of_eq_fderiv
      fun _ _ v hV ↦ leviCivita_minkowskiMetric_eq_fderiv h hV v, Pi.zero_apply]
  rw [h.ricciTensor_conformal h' hk, laplacian_def, hpar, hgrad,
    ricciTensor_eq_zero_of_curvatureTensor_eq_zero _ p (curvatureTensor_minkowskiMetric h p)]
  simp only [LinearMap.zero_apply, zero_apply, map_zero, LorentzianMetric.val_apply,
    minkowskiMetric_apply, mvfderiv_eq_fderiv_apply, fderiv_fst, Module.finrank_prod,
    Module.finrank_self]
  simp [NormedSpace.fromTangentSpace_symm_apply]
  ring

end TauCeti.Examples.ConformalCurvature
