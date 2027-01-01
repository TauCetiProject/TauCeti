/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Norm
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Topology.MetricSpace.Lipschitz.Limit

/-!
# The norm of a section with bounded covariant derivative is Lipschitz

Let `σ` be a `C¹` section of a Riemannian vector bundle with a metric connection `∇`, over a
Riemannian manifold. If `|∇_v σ| ≤ C |v|` for every tangent vector `v`, then `|σ|` is
`C`-Lipschitz for the Riemannian distance.

The norm `|σ|` need not be differentiable at the zeros of `σ`, so the bound on the differential is
applied to the regularizations `√(|σ|² + ε)`, `ε > 0`: metric compatibility gives
`d√(|σ|² + ε)(v) = ⟪∇_v σ, σ⟫ / √(|σ|² + ε)`, which is at most `|∇_v σ|`.

## Main results

* `CovariantDerivative.IsMetricCompatible.lipschitzWith_norm`: a bound on `∇σ` is a Lipschitz
  constant of `|σ|`.

## References

* P. Petersen, *Riemannian Geometry*, 3rd ed., Chapter 9.
-/

public section

open Bundle Filter
open scoped ContDiff Manifold NNReal RealInnerProductSpace Topology

namespace CovariantDerivative.IsMetricCompatible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I] [IsContMDiffRiemannianBundle I 1 F V]
  {cov : CovariantDerivative I F V} {σ : Π x : M, V x}

/-- **The norm of a section with bounded covariant derivative is Lipschitz.** For a metric
connection `∇` and a `C¹` section `σ` with `|∇_v σ| ≤ C |v|` for every tangent vector `v`, the
function `|σ|` is `C`-Lipschitz for the Riemannian distance. -/
theorem lipschitzWith_norm (hcov : cov.IsMetricCompatible) (hσ : CMDiff 1 (T% σ)) {C : ℝ≥0}
    (hC : ∀ x (v : TangentSpace I x), ‖cov σ x v‖ ≤ C * ‖v‖) :
    LipschitzWith C fun x ↦ ‖σ x‖ := by
  have hd (x : M) : MDiffAt (T% σ) x := hσ.mdifferentiable one_ne_zero x
  have hsq : ContMDiff I 𝓘(ℝ) 1 fun x ↦ ‖σ x‖ ^ 2 :=
    (TauCeti.contMDiff_norm_sq_bundle I 1 F V).comp hσ
  -- The regularization `√(|σ|² + ε)` is `C`-Lipschitz.
  have hreg {ε : ℝ} (hε : 0 < ε) : LipschitzWith C fun x ↦ √(‖σ x‖ ^ 2 + ε) := by
    refine TauCeti.IsRiemannianManifold.lipschitzWith_of_norm_mfderiv_le_of_pseudoMetricSpace
      (I := I) (J := 𝓘(ℝ)) ?_ fun x v ↦ ?_
    · exact (hsq.add contMDiff_const).sqrt fun x ↦ (by positivity : 0 < ‖σ x‖ ^ 2 + ε).ne'
    · have h := hcov.mvfderiv_sqrt_norm_sq_add (hd x) hε v
      have hpos : 0 < √(‖σ x‖ ^ 2 + ε) := Real.sqrt_pos.2 (by positivity)
      have hle : ‖σ x‖ ≤ √(‖σ x‖ ^ 2 + ε) := Real.le_sqrt_of_sq_le (by linarith)
      rw [norm_tangentSpace_vectorSpace,
        ← mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply (fun y ↦ √(‖σ y‖ ^ 2 + ε)), h, norm_div,
        Real.norm_of_nonneg hpos.le, div_le_iff₀ hpos]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul (hC x v) hle (norm_nonneg _) (by positivity))
  -- Let `ε → 0`.
  have hlim (z : M) : Tendsto (fun ε : ℝ ↦ √(‖σ z‖ ^ 2 + ε)) (𝓝[>] 0) (𝓝 ‖σ z‖) := by
    have h : Continuous fun ε : ℝ ↦ √(‖σ z‖ ^ 2 + ε) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  exact TauCeti.lipschitzWith_of_tendsto hlim tendsto_const_nhds
    (eventually_nhdsWithin_of_forall fun ε hε ↦ hreg hε)

end CovariantDerivative.IsMetricCompatible
