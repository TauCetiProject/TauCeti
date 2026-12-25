/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Model.Minkowski
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.ConstantMetric

/-!
# The Gauss lemma on Minkowski space

On Minkowski space `ℝ × E`, with metric `-dt² + ⟪dx, dx⟫`, the exponential map at the origin is the
identity, and the normal quadratic function is `q (t, x) = -t² + ‖x‖²`. It takes both signs, so it
is not the square of a distance; the Gauss lemma nevertheless gives `dq = 2 g(P, ·)` with position
vector field `P (t, x) = (t, x)`.
-/

public section

open Set TauCeti.Manifold
open scoped ContDiff Manifold

namespace TauCeti.Examples.MinkowskiGauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {cov : CovariantDerivative 𝓘(ℝ, ℝ × E) (ℝ × E)
    (fun x : ℝ × E ↦ TangentSpace 𝓘(ℝ, ℝ × E) x)}

/-- The Minkowski metric is the constant metric given by its value at the origin. -/
theorem exists_minkowskiMetric_eq_const :
    ∃ (B : (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ) (hsymm : B.toBilinForm.IsSymm)
      (hnd : B.toBilinForm.Nondegenerate),
      (minkowskiMetric E).val = .const B hsymm hnd ∧
        ∀ v w, B v w = -(v.1 * w.1) + inner ℝ v.2 w.2 := by
  have hB : (minkowskiMetric E ∞ (0 : ℝ × E)).toBilinForm = minkowskiForm E :=
    toBilinForm_minkowskiMetric 0
  refine ⟨minkowskiMetric E ∞ (0 : ℝ × E), hB ▸ isSymm_minkowskiForm,
    hB ▸ nondegenerate_minkowskiForm, ContMDiffNondegenerateMetric.ext fun x v w ↦ ?_,
    minkowskiMetric_apply_eq_inner 0⟩
  exact (congrArg (fun φ ↦ φ v w) ((minkowskiMetric E).val_apply x)).trans <|
    (minkowskiMetric_apply_eq_inner x v w).trans <|
      (minkowskiMetric_apply_eq_inner 0 v w).symm.trans
        (ContMDiffNondegenerateMetric.const_apply _ _ _ x v w).symm

/-- The normal quadratic function at the origin of Minkowski space is `-t² + ‖x‖²`. -/
example (h : (minkowskiMetric E).val.IsLeviCivitaConnection cov) (x : ℝ × E) :
    (minkowskiMetric E).val.normalQuadratic cov 0 univ x = -x.1 ^ 2 + ‖x.2‖ ^ 2 := by
  obtain ⟨B, hsymm, hnd, heq, hB⟩ := exists_minkowskiMetric_eq_const (E := E)
  rw [heq] at h ⊢
  rw [h.normalQuadratic_const, hB, sub_zero, real_inner_self_eq_norm_sq, sq x.1]

/-- The Gauss lemma at the origin of Minkowski space. -/
example (h : (minkowskiMetric E).val.IsLeviCivitaConnection cov) (x y : ℝ × E) :
    mvfderiv 𝓘(ℝ, ℝ × E) ((minkowskiMetric E).val.normalQuadratic cov 0 univ) x y =
      2 * (-(x.1 * y.1) + inner ℝ x.2 y.2) := by
  obtain ⟨B, hsymm, hnd, heq, hB⟩ := exists_minkowskiMetric_eq_const (E := E)
  rw [heq] at h ⊢
  rw [← hB]
  exact h.mvfderiv_normalQuadratic_const 0 x y |>.trans (by rw [sub_zero])

end TauCeti.Examples.MinkowskiGauss
