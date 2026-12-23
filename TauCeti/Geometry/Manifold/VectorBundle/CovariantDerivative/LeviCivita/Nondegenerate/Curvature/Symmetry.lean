/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Algebra.ArraySymmetry
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Pairing

/-!
# Curvature symmetries for nondegenerate metrics

For a connection compatible with a symmetric nondegenerate metric `g` of any signature,
`g(R(X, Y)σ, τ)` is skew in `(σ, τ)`. If the connection is also torsion free, then
`g(R(u, v)w, z)` is unchanged when the pairs `(u, v)` and `(w, z)` are interchanged, and the Ricci
tensor is symmetric. The first statement holds on Banach manifolds and for weak metrics.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `IsMetricCompatible.apply_curvatureOperator_eq_neg`: `g(R(X, Y)σ, τ) = -g(σ, R(X, Y)τ)` for
  vector fields.
* `IsMetricCompatible.apply_curvatureTensor_eq_neg`,
  `IsMetricCompatible.apply_curvatureTensor_self_eq_zero`: the curvature tensor of a smooth
  connection is skew in its last pair.
* `IsMetricCompatible.apply_curvatureTensor_swap_pairs`: pair interchange, for zero torsion.
* `IsMetricCompatible.ricciTensor_comm`, `IsMetricCompatible.ricciTensor_isSymm`: symmetry of the
  Ricci tensor, for zero torsion.

The analogues for Riemannian bundles are
`CovariantDerivative.IsMetricCompatible.inner_curvatureTensor_eq_neg`,
`CovariantDerivative.IsMetricCompatible.inner_curvatureTensor_swap_pairs` and
`CovariantDerivative.IsMetricCompatible.ricciTensor_comm`.
-/

public section

open Bundle Filter FiberBundle Module VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ∞ω}
  {g : ContMDiffNondegenerateMetric (I := I) (M := M) k}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

/-- `g(σ, τ)`, written with the bilinear form of `g`, is differentiable where `σ` and `τ` are. -/
private theorem mdifferentiableAt_toBilinForm_apply (hk : k ≠ 0) ⦃x : M⦄
    ⦃σ τ : Π x : M, TangentSpace I x⦄ (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    MDiffAt (fun y ↦ (g y).toBilinForm (σ y) (τ y)) x := by
  simpa only [ContinuousLinearMap.toBilinForm_apply] using g.mdifferentiableAt_apply hk hσ hτ

/-- The product rule for a compatible connection, written with the bilinear form of `g`. -/
private theorem IsMetricCompatible.mvfderiv_toBilinForm_eq (hcov : g.IsMetricCompatible cov) ⦃x : M⦄
    ⦃σ τ : Π x : M, TangentSpace I x⦄ (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ (g y).toBilinForm (σ y) (τ y)) x v =
      (g x).toBilinForm (cov σ x v) (τ x) + (g x).toBilinForm (σ x) (cov τ x v) := by
  simpa only [ContinuousLinearMap.toBilinForm_apply] using hcov.mvfderiv_eq hσ hτ v

section Operator

variable {X Y σ τ : Π x : M, TangentSpace I x} {x : M}

/-- **Skew symmetry of the curvature operator in its last pair**, at every signature. Let `cov` be
compatible with a symmetric nondegenerate metric `g` of class `C^k`, `k ≥ 2`, strong or weak, on a
manifold modelled on a Banach space. If the fields are differentiable, the sections are `C²` and
their covariant derivatives along the fields are differentiable at `x`, then
`g(R(X, Y)σ, τ) = -g(σ, R(X, Y)τ)` there. -/
theorem IsMetricCompatible.apply_curvatureOperator_eq_neg [CompleteSpace E]
    (hcov : g.IsMetricCompatible cov) (hk : 2 ≤ k)
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x)
    (hσ : CMDiffAt 2 (T% σ) x) (hτ : CMDiffAt 2 (T% τ) x)
    (hXσ : MDiffAt (T% (fun y ↦ cov σ y (X y))) x) (hYσ : MDiffAt (T% (fun y ↦ cov σ y (Y y))) x)
    (hXτ : MDiffAt (T% (fun y ↦ cov τ y (X y))) x)
    (hYτ : MDiffAt (T% (fun y ↦ cov τ y (Y y))) x) :
    g x (cov.curvatureOperator X Y σ x) (τ x) = -g x (σ x) (cov.curvatureOperator X Y τ x) := by
  have : IsManifold I 2 M := .of_le (n := ∞) (by simp)
  have hk0 : k ≠ 0 := (zero_lt_two.trans_le hk).ne'
  have hev {ρ : Π x : M, TangentSpace I x} (hρ : CMDiffAt 2 (T% ρ) x) :
      ∀ᶠ y in 𝓝 x, MDiffAt (T% ρ) y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hρ).mono fun _ h ↦
      h.mdifferentiableAt two_ne_zero
  simpa only [ContinuousLinearMap.toBilinForm_apply] using
    CovariantDerivative.pairing_curvatureOperator_eq_neg (b := fun y ↦ (g y).toBilinForm)
      (mdifferentiableAt_toBilinForm_apply hk0) hcov.mvfderiv_toBilinForm_eq
      hX hY (hev hσ) (hev hτ) hXσ hYσ hXτ hYτ
      (by simpa only [ContinuousLinearMap.toBilinForm_apply] using g.contMDiffAt_apply hk hσ hτ)

end Operator

section Tensor

variable [FiniteDimensional ℝ E] [T2Space M]
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- `g(R(u, v)w, z)` is skew in `w` and `z`, at every signature. -/
theorem IsMetricCompatible.apply_curvatureTensor_eq_neg (hcov : g.IsMetricCompatible cov)
    (hk : 2 ≤ k) (x : M) (u v w z : TangentSpace I x) :
    g x (cov.curvatureTensor x u v w) z = -g x w (cov.curvatureTensor x u v z) := by
  have hk0 : k ≠ 0 := (zero_lt_two.trans_le hk).ne'
  simpa only [ContinuousLinearMap.toBilinForm_apply] using
    CovariantDerivative.pairing_curvatureTensor_eq_neg (b := fun y ↦ (g y).toBilinForm)
      (mdifferentiableAt_toBilinForm_apply hk0) hcov.mvfderiv_toBilinForm_eq
      (fun σ τ hσ hτ y ↦ by
        simpa only [ContinuousLinearMap.toBilinForm_apply] using
          g.contMDiffAt_apply hk ((hσ y).of_le (by simp)) ((hτ y).of_le (by simp)))
      x u v w z

/-- `g(R(u, v)w, w) = 0`, at every signature. -/
theorem IsMetricCompatible.apply_curvatureTensor_self_eq_zero (hcov : g.IsMetricCompatible cov)
    (hk : 2 ≤ k) (x : M) (u v w : TangentSpace I x) :
    g x (cov.curvatureTensor x u v w) w = 0 := by
  have h := hcov.apply_curvatureTensor_eq_neg hk x u v w w
  rw [g.apply_comm x w] at h
  linarith

/-- **Pair interchange** `g(R(u, v)w, z) = g(R(w, z)u, v)`, at every signature. -/
theorem IsMetricCompatible.apply_curvatureTensor_swap_pairs (hcov : g.IsMetricCompatible cov)
    (hk : 2 ≤ k) (ht : cov.torsion = 0) (x : M) (u v w z : TangentSpace I x) :
    g x (cov.curvatureTensor x u v w) z = g x (cov.curvatureTensor x w z u) v := by
  refine FourTensor.swap_pairs_of_antisymm_of_cyclic_eq_zero
    (nsmul_right_injective two_ne_zero) (fun a b c d ↦ g x (cov.curvatureTensor x a b c) d)
    (fun a b c d ↦ ?_) (fun a b c d ↦ ?_) (fun a b c d ↦ ?_) u v w z
  · rw [cov.curvatureTensor_antisymm x a b, LinearMap.neg_apply, map_neg, _root_.neg_apply]
  · rw [hcov.apply_curvatureTensor_eq_neg hk, g.apply_comm]
  · simpa using congrArg (fun q ↦ g x q d) (cov.curvatureTensor_cyclic_eq_zero ht x a b c)

/-- The Ricci tensor of a torsion-free connection compatible with a nondegenerate metric is
symmetric, at every signature. -/
theorem IsMetricCompatible.ricciTensor_comm (hcov : g.IsMetricCompatible cov)
    (hk : 2 ≤ k) (ht : cov.torsion = 0) (x : M) (u v : TangentSpace I x) :
    cov.ricciTensor x u v = cov.ricciTensor x v u := by
  refine cov.ricciTensor_comm_of_nondegenerate (g.nondegenerate x) (fun u v w z ↦ ?_)
    (fun u v w z ↦ ?_) u v
  · simpa only [ContinuousLinearMap.toBilinForm_apply] using
      hcov.apply_curvatureTensor_eq_neg hk x u v w z
  · simpa only [ContinuousLinearMap.toBilinForm_apply] using
      hcov.apply_curvatureTensor_swap_pairs hk ht x u v w z

/-- The Ricci tensor of a torsion-free connection compatible with a nondegenerate metric is a
symmetric bilinear form, at every signature. -/
theorem IsMetricCompatible.ricciTensor_isSymm (hcov : g.IsMetricCompatible cov)
    (hk : 2 ≤ k) (ht : cov.torsion = 0) (x : M) : (cov.ricciTensor x).IsSymm :=
  ⟨hcov.ricciTensor_comm hk ht x⟩

end Tensor

end TauCeti.Manifold.ContMDiffNondegenerateMetric
