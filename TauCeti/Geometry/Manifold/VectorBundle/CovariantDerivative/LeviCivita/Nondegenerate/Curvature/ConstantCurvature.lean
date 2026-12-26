/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.Einstein
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.Symmetry

/-!
# The constant-curvature equation for nondegenerate metrics

A nondegenerate metric `g` of any signature has constant curvature `κ` at `x` when

`R(u, v) w = κ (g(v, w) u - g(u, w) v)`

on `T_x M`, where `R` is the curvature tensor of a smooth connection. This file proves this
equation from less, in low dimensions, and gives its consequence for the vacuum Einstein equation.

In dimension at most one both sides vanish, for every `κ`. In dimension two, for a smooth connection
compatible with `g`, the equation holds for all `w` as soon as it holds for one nonzero vector
`w = e₁`: skew-symmetry of `R(u, v)` determines its values on a second vector `e₂` which spans the
plane together with `e₁`.

If the equation holds at every point of a manifold of dimension `d`, then `Ric = (d - 1) κ g`, and
`g` solves the vacuum Einstein equation `G + Λ g = 0` with `Λ = κ (d - 1) (d - 2) / 2`.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `curvatureTensor_eq_smul_apply_sub_of_finrank_le_one`: the equation in dimension at most one.
* `IsMetricCompatible.curvatureTensor_eq_smul_apply_sub_of_span_pair`: the reduction to
  one vector in dimension two.
* `isVacuumEinstein_of_curvatureTensor_eq_smul_apply_sub`: the vacuum Einstein equation.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 3.
-/

public section

open Bundle CovariantDerivative Manifold
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞]

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {k : ℕ∞ω} {g : ContMDiffNondegenerateMetric (I := I) (M := M) k}

/-- In dimension at most one, every nondegenerate metric satisfies the constant-curvature equation
with every constant `κ`, both sides being zero. -/
theorem curvatureTensor_eq_smul_apply_sub_of_finrank_le_one
    (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) (x : M)
    (hdim : Module.finrank ℝ (TangentSpace I x) ≤ 1) (κ : ℝ) (u v w : TangentSpace I x) :
    cov.curvatureTensor x u v w = κ • (g x v w • u - g x u w • v) := by
  obtain ⟨e, he⟩ := finrank_le_one_iff.mp hdim
  obtain ⟨a, rfl⟩ := he u
  obtain ⟨b, rfl⟩ := he v
  rw [cov.curvatureTensor_eq_zero_of_finrank_le_one x hdim, LinearMap.zero_apply,
    LinearMap.zero_apply, LinearMap.zero_apply]
  simp only [map_smul, smul_apply, smul_eq_mul]
  module

/-- **Constant curvature in dimension two.** Let `∇` be a smooth connection compatible with the
nondegenerate metric `g`, bundled in a class `C^k` with `2 ≤ k`, and let `e₁`, `e₂` span the tangent
space at `x`. If `R(u, v) e₁ = κ (g(v, e₁) u - g(u, e₁) v)` for all `u`, `v`, then
`R(u, v) w = κ (g(v, w) u - g(u, w) v)` for all `u`, `v`, `w`. -/
theorem IsMetricCompatible.curvatureTensor_eq_smul_apply_sub_of_span_pair
    (h : g.IsMetricCompatible cov) (hk : 2 ≤ k) {x : M} {κ : ℝ} {e₁ e₂ : TangentSpace I x}
    (hspan : ∀ w, ∃ a b : ℝ, w = a • e₁ + b • e₂)
    (h₁ : ∀ u v, cov.curvatureTensor x u v e₁ = κ • (g x v e₁ • u - g x u e₁ • v))
    (u v w : TangentSpace I x) :
    cov.curvatureTensor x u v w = κ • (g x v w • u - g x u w • v) := by
  have h₂ : cov.curvatureTensor x u v e₂ = κ • (g x v e₂ • u - g x u e₂ • v) := by
    refine sub_eq_zero.mp ((g.nondegenerate x).1 _ fun z ↦ ?_)
    obtain ⟨a, b, rfl⟩ := hspan z
    rw [ContinuousLinearMap.toBilinForm_apply]
    have h1 : g x (cov.curvatureTensor x u v e₂) e₁ =
        -(κ * (g x v e₁ * g x u e₂ - g x u e₁ * g x v e₂)) := by
      rw [h.apply_curvatureTensor_eq_neg hk, h₁, g.apply_comm]
      simp only [map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul]
    have h2 : g x (cov.curvatureTensor x u v e₂) e₂ = 0 :=
      h.apply_curvatureTensor_self_eq_zero hk x u v e₂
    simp only [map_sub, map_add, map_smul, sub_apply, smul_apply, smul_eq_mul, h1, h2]
    ring
  obtain ⟨a, b, rfl⟩ := hspan w
  simp only [map_add, map_smul, h₁, h₂, smul_eq_mul]
  module

/-- A nondegenerate metric of constant curvature `κ` in dimension `d` solves the vacuum Einstein
equation with cosmological constant `κ (d - 1) (d - 2) / 2`. -/
theorem isVacuumEinstein_of_curvatureTensor_eq_smul_apply_sub {κ : ℝ}
    (h : ∀ x (u v w : TangentSpace I x),
      cov.curvatureTensor x u v w = κ • (g x v w • u - g x u w • v)) :
    g.IsVacuumEinstein cov
      (κ * ((Module.finrank ℝ E - 1) * (Module.finrank ℝ E - 2)) / 2) := by
  rw [isVacuumEinstein_def]
  intro x
  rw [einsteinTensor_def, g.ricciTensor_eq_of_curvatureTensor_eq_smul_apply_sub (h x),
    g.scalarCurvature_eq_of_curvatureTensor_eq_smul_apply_sub (h x)]
  module

end TauCeti.Manifold.ContMDiffNondegenerateMetric
