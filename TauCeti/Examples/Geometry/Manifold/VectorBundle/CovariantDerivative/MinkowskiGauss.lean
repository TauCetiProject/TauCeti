/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Model.Minkowski
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Gauss
import TauCeti.Geometry.Manifold.Lorentzian.Model.Minkowski.LeviCivita
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Flat.Gauss

/-!
# The Gauss lemma on Minkowski space

On Minkowski space `ℝ × E`, with metric `-dt² + ⟪dx, dx⟫`, the exponential map at the origin is the
identity, and the normal quadratic function is `q (t, x) = -t² + ‖x‖²`. It takes both signs, so it
is not the square of a distance; the Gauss lemma nevertheless gives `dq = 2 g(P, ·)` with position
vector field `P (t, x) = (t, x)`.
-/

public section

open Set TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric
open scoped ContDiff Manifold

namespace TauCeti.Examples.MinkowskiGauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ∞ω} {cov : CovariantDerivative 𝓘(ℝ, ℝ × E) (ℝ × E)
    (fun x : ℝ × E ↦ TangentSpace 𝓘(ℝ, ℝ × E) x)}

/-- The normal quadratic function at the origin of Minkowski space is `-t² + ‖x‖²`. -/
example (h : (minkowskiMetric E k).val.IsLeviCivitaConnection cov) (x : ℝ × E) :
    (minkowskiMetric E k).val.normalQuadratic cov 0 univ x = -x.1 ^ 2 + ‖x.2‖ ^ 2 := by
  rw [normalQuadratic_eq_apply_sub_of_eq_fderiv
    (fun _ _ v hV ↦ leviCivita_minkowskiMetric_eq_fderiv h hV v), LorentzianMetric.val_apply,
    minkowskiMetric_apply_eq_inner, sub_zero, real_inner_self_eq_norm_sq]
  ring

/-- The Gauss lemma at the origin of Minkowski space. -/
example (h : (minkowskiMetric E k).val.IsLeviCivitaConnection cov) (x y : ℝ × E) :
    mvfderiv 𝓘(ℝ, ℝ × E) ((minkowskiMetric E k).val.normalQuadratic cov 0 univ) x y =
      2 * (-(x.1 * y.1) + inner ℝ x.2 y.2) := by
  rw [mvfderiv_normalQuadratic_of_eq_fderiv
    (fun _ _ v hV ↦ leviCivita_minkowskiMetric_eq_fderiv h hV v), LorentzianMetric.val_apply,
    minkowskiMetric_apply_eq_inner, sub_zero]

end TauCeti.Examples.MinkowskiGauss
