/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Algebra.ArraySymmetry
import TauCeti.LinearAlgebra.Charpoly.Trace
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Curvature symmetries for nondegenerate metrics

For a connection compatible with a symmetric nondegenerate metric `g` of any signature,
`g(R(X, Y)σ, τ)` is skew in `(σ, τ)`. If the connection is also torsion free, then
`g(R(u, v)w, z)` is unchanged when the pairs `(u, v)` and `(w, z)` are interchanged, and the Ricci
tensor is symmetric. The first statement holds on Banach manifolds and for weak metrics.

The proofs generalize those for Riemannian bundles in Tau Ceti, which are, in the namespace
`CovariantDerivative`:

* `IsMetricCompatible.mvfderiv_mvfderiv_inner` (`Metric/Basic.lean`), for the second derivative of
  `g(σ, τ)`;
* `IsMetricCompatible.inner_curvatureOperator_eq_neg`,
  `IsMetricCompatible.inner_curvatureTensor_eq_neg` and
  `IsMetricCompatible.inner_curvatureTensor_self_eq_zero` (`Curvature/Metric.lean`), for skew
  symmetry in the last pair;
* `IsMetricCompatible.inner_curvatureTensor_swap_pairs` (`Curvature/Bianchi.lean`), for pair
  interchange;
* `IsMetricCompatible.ricciTensor_comm` and `IsMetricCompatible.ricciTensor_isSymm`
  (`Curvature/Ricci.lean`), for the symmetry of the Ricci tensor.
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

section Operator

variable {X Y σ τ : Π x : M, TangentSpace I x} {x : M}

/-- The second derivative of `g(σ, τ)` along `Y` and then `v`, for a compatible connection. -/
private theorem IsMetricCompatible.mvfderiv_mvfderiv_apply (hcov : g.IsMetricCompatible cov)
    (hk : k ≠ 0) (hσ : CMDiffAt 2 (T% σ) x) (hτ : CMDiffAt 2 (T% τ) x)
    (hYσ : MDiffAt (T% (fun y ↦ cov σ y (Y y))) x) (hYτ : MDiffAt (T% (fun y ↦ cov τ y (Y y))) x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ mvfderiv I (fun z ↦ g z (σ z) (τ z)) y (Y y)) x v =
      g x (cov (fun y ↦ cov σ y (Y y)) x v) (τ x) + g x (cov σ x (Y x)) (cov τ x v) +
        (g x (cov σ x v) (cov τ x (Y x)) + g x (σ x) (cov (fun y ↦ cov τ y (Y y)) x v)) := by
  have : IsManifold I 2 M := .of_le (n := ∞) (by simp)
  have hσ1 := hσ.mdifferentiableAt two_ne_zero
  have hτ1 := hτ.mdifferentiableAt two_ne_zero
  have hev : (fun y ↦ mvfderiv I (fun z ↦ g z (σ z) (τ z)) y (Y y)) =ᶠ[𝓝 x] fun y ↦
      g y (cov σ y (Y y)) (τ y) + g y (σ y) (cov τ y (Y y)) := by
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hσ,
      (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hτ] with y hy hy'
    exact hcov.mvfderiv_eq (hy.mdifferentiableAt two_ne_zero) (hy'.mdifferentiableAt two_ne_zero) _
  rw [hev.mvfderiv_eq, mvfderiv_fun_add (g.mdifferentiableAt_apply hk hYσ hτ1)
    (g.mdifferentiableAt_apply hk hσ1 hYτ), _root_.add_apply, hcov.mvfderiv_eq hYσ hτ1,
    hcov.mvfderiv_eq hσ1 hYτ]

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
  have hmin : minSmoothness ℝ 2 = 2 := minSmoothness_of_isRCLikeNormedField
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  have hk0 : k ≠ 0 := (zero_lt_two.trans_le hk).ne'
  have hf : CMDiffAt 2 (fun y ↦ g y (σ y) (τ y)) x := by
    have h := ContMDiffAt.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) (b := id)
      (g.contMDiff.contMDiffAt.of_le hk) hσ hτ
    exact (contMDiffAt_totalSpace_iff.1 h).2
  have hcomm := mvfderiv_mlieBracket hf hmin.le hX hY
  rw [hcov.mvfderiv_eq (hσ.mdifferentiableAt two_ne_zero) (hτ.mdifferentiableAt two_ne_zero),
    hcov.mvfderiv_mvfderiv_apply hk0 hσ hτ hYσ hYτ,
    hcov.mvfderiv_mvfderiv_apply hk0 hσ hτ hXσ hXτ] at hcomm
  simp only [CovariantDerivative.curvatureOperator_apply, map_sub, _root_.sub_apply]
  linarith

end Operator

section Tensor

variable [FiniteDimensional ℝ E] [T2Space M]
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- `g(R(u, v)w, z)` is skew in `w` and `z`, at every signature. -/
theorem IsMetricCompatible.apply_curvatureTensor_eq_neg (hcov : g.IsMetricCompatible cov)
    (hk : 2 ≤ k) (x : M) (u v w z : TangentSpace I x) :
    g x (cov.curvatureTensor x u v w) z = -g x w (cov.curvatureTensor x u v z) := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨σ, hσ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  obtain ⟨τ, hτ, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
  have hd {U ρ : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U)) (hρ : CMDiff ∞ (T% ρ)) :
      MDiffAt (T% (fun y ↦ cov ρ y (U y))) x :=
    (cov.contMDiff_apply hU hρ).mdifferentiable (by simp) x
  rw [cov.curvatureTensor_apply x hX hY hσ, cov.curvatureTensor_apply x hX hY hτ]
  exact hcov.apply_curvatureOperator_eq_neg hk (hX.mdifferentiable (by simp) x)
    (hY.mdifferentiable (by simp) x) (hσ.contMDiffAt.of_le (by simp))
    (hτ.contMDiffAt.of_le (by simp)) (hd hX hσ) (hd hY hσ) (hd hX hτ) (hd hY hτ)

/-- `g(R(u, v)w, w) = 0`, at every signature. -/
theorem IsMetricCompatible.apply_curvatureTensor_self (hcov : g.IsMetricCompatible cov)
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
  · rw [← _root_.add_apply, ← _root_.add_apply, ← map_add, ← map_add,
      cov.curvatureTensor_cyclic_eq_zero ht, map_zero, _root_.zero_apply]

/-- The Ricci tensor of a torsion-free connection compatible with a nondegenerate metric is
symmetric, at every signature. -/
theorem IsMetricCompatible.ricciTensor_comm (hcov : g.IsMetricCompatible cov)
    (hk : 2 ≤ k) (ht : cov.torsion = 0) (x : M) (u v : TangentSpace I x) :
    cov.ricciTensor x u v = cov.ricciTensor x v u := by
  rw [cov.ricciTensor_apply, cov.ricciTensor_apply]
  -- `w ↦ R(w, u)v` and `w ↦ R(w, v)u` are adjoint with respect to `g`.
  refine LinearMap.trace_eq_of_charpoly_eq
    (LinearMap.IsAdjointPair.charpoly_eq (g.nondegenerate x) fun w z ↦ ?_).symm
  simp only [LinearMap.flip_apply, ContinuousLinearMap.toBilinForm_apply]
  rw [hcov.apply_curvatureTensor_swap_pairs hk ht, hcov.apply_curvatureTensor_eq_neg hk,
    cov.curvatureTensor_antisymm x v z, LinearMap.neg_apply, map_neg, neg_neg]

/-- The Ricci tensor of a torsion-free connection compatible with a nondegenerate metric is a
symmetric bilinear form, at every signature. -/
theorem IsMetricCompatible.ricciTensor_isSymm (hcov : g.IsMetricCompatible cov)
    (hk : 2 ≤ k) (ht : cov.torsion = 0) (x : M) : (cov.ricciTensor x).IsSymm :=
  ⟨hcov.ricciTensor_comm hk ht x⟩

end Tensor

end TauCeti.Manifold.ContMDiffNondegenerateMetric
