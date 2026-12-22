/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Riemannian curve reparametrization

The squared speed of a curve reparametrized by division by `c` is scaled by `(c⁻¹)²`.
-/

public section

open Bundle TauCeti.Manifold
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Dividing the curve parameter by `c` scales its squared speed by `(c⁻¹)²`.
This also holds at nondifferentiable points and when `c = 0`. -/
theorem Bundle.RiemannianMetric.inner_curveVelocity_comp_div
    (g : RiemannianMetric (fun x : M ↦ TangentSpace I x)) (γ : ℝ → M) (c t : ℝ) :
    g.inner (γ (t / c)) (curveVelocity I (fun s ↦ γ (s / c)) t)
      (curveVelocity I (fun s ↦ γ (s / c)) t) =
    (c⁻¹) ^ 2 * g.inner (γ (t / c)) (curveVelocity I γ (t / c)) (curveVelocity I γ (t / c)) := by
  simp only [curveVelocity_comp_div, map_smul, smul_apply, smul_eq_mul, pow_two, mul_assoc]
