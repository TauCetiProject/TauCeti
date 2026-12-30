/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.Sectional
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.ContractedBianchi

/-!
# Schur's theorem for nondegenerate metrics

Let `∇` be a smooth torsion-free connection compatible with a nondegenerate metric `g` of any
signature on a manifold of dimension `d ≥ 3`. **Schur's theorem**: if at every point `x` all planes
on which `g` is nondegenerate have the same sectional curvature `κ x`, then `κ` is constant when the
manifold is connected.

Indeed `Ric = (d - 1) κ g`, and the factor `(d - 1) κ` is constant since `d ≠ 2`
(`IsMetricCompatible.eq_of_ricciTensor_eq_smul`). In dimension two every tangent space has only one
plane, so the hypothesis always holds, and the conclusion fails for a surface of nonconstant
curvature.

The Riemannian theorem `CovariantDerivative.eq_of_forall_hasSectionalCurvatureAt` is the
positive-definite case.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `IsMetricCompatible.hasMFDerivAt_zero_of_hasSectionalCurvatureAt`: Schur's theorem at a point,
  `dκ = 0`.
* `IsMetricCompatible.eq_of_forall_hasSectionalCurvatureAt` and
  `IsMetricCompatible.hasConstantSectionalCurvature_of_forall_hasSectionalCurvatureAt`: Schur's
  theorem on a preconnected manifold.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 3.
-/

public section

open Bundle Module
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {k : ℕ∞ω}
  {g : ContMDiffNondegenerateMetric (I := I) (M := M) k}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] {κ : M → ℝ} {x : M}

/-- **Schur's theorem**, at a point. Let a torsion-free connection compatible with a nondegenerate
metric have, at every point `y` near `x`, the same sectional curvature `κ y` on all nondegenerate
planes, in dimension at least three. Then `κ` has derivative `0` at `x`. -/
theorem IsMetricCompatible.hasMFDerivAt_zero_of_hasSectionalCurvatureAt
    (hcov : g.IsMetricCompatible cov) (hk : 2 ≤ k) (ht : cov.torsion = 0)
    (hd : 3 ≤ finrank ℝ E) (hκ : ∀ᶠ y in 𝓝 x, g.HasSectionalCurvatureAt cov y (κ y)) :
    HasMFDerivAt I 𝓘(ℝ) κ x 0 := by
  have hd' : (finrank ℝ E : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hd
    linarith
  have h := hcov.hasMFDerivAt_zero_of_ricciTensor_eq_smul hk ht (by omega)
    (a := ((finrank ℝ E : ℝ) - 1) • κ) (hκ.mono fun y hy ↦ hy.ricciTensor_eq hcov hk ht)
  have hzero : ((finrank ℝ E : ℝ) - 1) • mvfderiv I κ x = 0 := by
    rw [← mvfderiv_const_smul_field, mvfderiv_eq_zero_iff.2 h.mfderiv]
  have h0 : mfderiv I 𝓘(ℝ) κ x = 0 :=
    mvfderiv_eq_zero_iff.1 ((smul_eq_zero.1 hzero).resolve_left hd')
  simpa [h0] using ((mdifferentiableAt_const_smul_iff₀ hd').1 h.mdifferentiableAt).hasMFDerivAt

/-- **Schur's theorem.** Let a torsion-free connection compatible with a nondegenerate metric, on a
preconnected manifold of dimension at least three, have at every point `x` the same sectional
curvature `κ x` on all nondegenerate planes. Then `κ` is constant. -/
theorem IsMetricCompatible.eq_of_forall_hasSectionalCurvatureAt [PreconnectedSpace M]
    (hcov : g.IsMetricCompatible cov) (hk : 2 ≤ k) (ht : cov.torsion = 0)
    (hd : 3 ≤ finrank ℝ E) (hκ : ∀ x, g.HasSectionalCurvatureAt cov x (κ x)) (x y : M) :
    κ x = κ y :=
  have h (z : M) : HasMFDerivAt I 𝓘(ℝ) κ z 0 :=
    hcov.hasMFDerivAt_zero_of_hasSectionalCurvatureAt hk ht hd (.of_forall hκ)
  MDifferentiable.apply_eq_of_mfderiv_eq_zero (fun z ↦ (h z).mdifferentiableAt)
    (fun z ↦ (h z).mfderiv) x y

/-- **Schur's theorem** in terms of constant sectional curvature: under the same hypotheses the
metric has constant sectional curvature `κ x₀` for every point `x₀`. -/
theorem IsMetricCompatible.hasConstantSectionalCurvature_of_forall_hasSectionalCurvatureAt
    [PreconnectedSpace M] (hcov : g.IsMetricCompatible cov) (hk : 2 ≤ k) (ht : cov.torsion = 0)
    (hd : 3 ≤ finrank ℝ E) (hκ : ∀ x, g.HasSectionalCurvatureAt cov x (κ x)) (x₀ : M) :
    g.HasConstantSectionalCurvature cov (κ x₀) :=
  (g.hasConstantSectionalCurvature_def cov _).2 fun x ↦
    hcov.eq_of_forall_hasSectionalCurvatureAt hk ht hd hκ x x₀ ▸ hκ x

end TauCeti.Manifold.ContMDiffNondegenerateMetric
