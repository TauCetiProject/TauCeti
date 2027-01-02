/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Riemannian metric coefficients on a model space

The metric on the tangent bundle of a real normed space is a field of continuous bilinear
forms on the model space. Its coefficients have the regularity of the metric, and its
Christoffel symbols lose at most one derivative.
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [RiemannianBundle (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x)]

variable (E) in
/-- The tangent metric on a model space, read as a field of continuous bilinear forms. -/
noncomputable def metricCoeff (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (RiemannianBundle.g (E := fun x : E ↦ TangentSpace 𝓘(ℝ, E) x)).inner x

/-- The metric coefficients evaluate to the tangent metric under the model identification. -/
theorem inner_eq_metricCoeff (x : E) (v w : TangentSpace 𝓘(ℝ, E) x) :
    inner ℝ v w = metricCoeff E x (tangentSpaceCastModel 𝓘(ℝ, E) x v)
      (tangentSpaceCastModel 𝓘(ℝ, E) x w) := by
  rfl

omit [RiemannianBundle (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- With the given metric installed as the tangent bundle metric, its coefficients are
the evaluations of its bilinear form. -/
theorem metricCoeff_of_metric
    (g : RiemannianMetric (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x)) (x v w : E) :
    letI : RiemannianBundle (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g⟩
    metricCoeff E x v w = g.inner x v w := by
  rfl

/-- The metric coefficients are symmetric at each point. -/
theorem metricCoeff_comm (x u v : E) : metricCoeff E x u v = metricCoeff E x v u := by
  simpa only [inner_eq_metricCoeff, ContinuousLinearEquiv.apply_symm_apply] using
    real_inner_comm ((tangentSpaceCastModel 𝓘(ℝ, E) x).symm v)
      ((tangentSpaceCastModel 𝓘(ℝ, E) x).symm u)

/-- The metric coefficients are positive on the diagonal at every nonzero vector. -/
theorem metricCoeff_self_pos (x : E) {v : E} (hv : v ≠ 0) : 0 < metricCoeff E x v v :=
  (real_inner_self_pos.2 (by simpa using hv)).trans_eq
    ((inner_eq_metricCoeff x ((tangentSpaceCastModel 𝓘(ℝ, E) x).symm v) _).trans (by simp))

variable [FiniteDimensional ℝ E]

/-- On a finite-dimensional model space, the metric coefficients define an invertible map
to the continuous dual at each point. -/
theorem isInvertible_metricCoeff (x : E) : (metricCoeff E x).IsInvertible :=
  ContinuousLinearMap.isInvertible_of_pos fun _ ↦ metricCoeff_self_pos x

/-- The metric coefficients in the canonical coordinates of a model space have the
regularity of the Riemannian metric. -/
theorem contDiff_metricCoeff {n : ℕ∞ω}
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) n E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x)] :
    ContDiff ℝ n (metricCoeff E) := by
  refine contDiff_clm_apply_iff.2 fun v ↦ contDiff_clm_apply_iff.2 fun w ↦ ?_
  rw [← contDiffOn_univ]
  have h := (contMDiff_id : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) (n + 1) (id : E → E)).contMDiffOn
    |>.contDiffOn_inner_mfderiv le_rfl isOpen_univ v w
  simp only [mfderiv_id] at h
  exact h.congr fun _ _ ↦ rfl

/-- The Christoffel symbols of a `C^m` Riemannian metric on a model space are `C^n`
when `n + 1 ≤ m`. -/
theorem contDiff_christoffelSecondKind_metricCoeff {m n : ℕ∞ω}
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) m E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x)]
    (hnm : n + 1 ≤ m) :
    ContDiff ℝ n (christoffelSecondKind (metricCoeff E)) := by
  exact contDiff_iff_contDiffAt.2 fun x ↦ contDiffAt_christoffelSecondKind
    (contDiff_metricCoeff (n := m)).contDiffAt hnm
    (ContinuousLinearMap.isInvertible_iff_nondegenerate_toBilinForm.mp (isInvertible_metricCoeff x))

end TauCeti.Manifold
