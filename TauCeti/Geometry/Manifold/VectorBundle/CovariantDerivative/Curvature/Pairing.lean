/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Pairing
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Curvature of a connection which preserves a pairing

Let `b` be a field of bilinear forms on the fibres of a vector bundle `V`, and let `∇` be a
connection on `V` which preserves `b` (`CovariantDerivative.PreservesPairing`), that is,
`v (b(σ, τ)) = b(∇_v σ, τ) + b(σ, ∇_v τ)`. Then the curvature of `∇` is skew for `b`:
`b(R(X, Y)σ, τ) = -b(σ, R(X, Y)τ)`. The form `b` need not be symmetric or nondegenerate. The
curvature symmetries of metric connections on Riemannian bundles and of connections compatible with
a nondegenerate metric of any signature are instances.

* `CovariantDerivative.PreservesPairing.apply_curvatureOperator_eq_neg`: the statement for vector
  fields and sections, on a manifold modelled on a Banach space over any nontrivially normed field.
* `CovariantDerivative.PreservesPairing.apply_curvatureTensor_eq_neg`: the statement for the
  curvature tensor of a `C¹` connection on a finite-dimensional manifold.
-/

public section

open Bundle Filter FiberBundle VectorField
open scoped ContDiff Manifold Topology

namespace CovariantDerivative

section Operator

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] {cov : CovariantDerivative I F V}
  {b : ∀ x, LinearMap.BilinForm 𝕜 (V x)}

/-- **The curvature operator is skew for a pairing preserved by the connection.** Let `b` be a field
of bilinear forms preserved by `cov`. If the fields are differentiable at `x`, the sections are
differentiable near `x`, their covariant derivatives along the fields are differentiable at `x`, and
`b(σ, τ)` is of class `C^(minSmoothness 𝕜 2)` at `x`, which is `C²` over `ℝ` and `ℂ`, then
`b(R(X, Y)σ, τ) = -b(σ, R(X, Y)τ)` there. -/
theorem PreservesPairing.apply_curvatureOperator_eq_neg [CompleteSpace E]
    [IsManifold I (minSmoothness 𝕜 2) M]
    (hcov : cov.PreservesPairing b)
    {X Y : Π x : M, TangentSpace I x} {σ τ : Π x : M, V x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x)
    (hσ : ∀ᶠ y in 𝓝 x, MDiffAt (T% σ) y) (hτ : ∀ᶠ y in 𝓝 x, MDiffAt (T% τ) y)
    (hXσ : MDiffAt (T% (fun y ↦ cov σ y (X y))) x) (hYσ : MDiffAt (T% (fun y ↦ cov σ y (Y y))) x)
    (hXτ : MDiffAt (T% (fun y ↦ cov τ y (X y))) x) (hYτ : MDiffAt (T% (fun y ↦ cov τ y (Y y))) x)
    (hb : CMDiffAt (minSmoothness 𝕜 2) (fun y ↦ b y (σ y) (τ y)) x) :
    b x (cov.curvatureOperator X Y σ x) (τ x) = -b x (σ x) (cov.curvatureOperator X Y τ x) := by
  have hcomm := mvfderiv_mlieBracket hb le_rfl hX hY
  rw [hcov.mvfderiv_eq hσ.self_of_nhds hτ.self_of_nhds,
    hcov.mvfderiv_mvfderiv hσ hτ hYσ hYτ,
    hcov.mvfderiv_mvfderiv hσ hτ hXσ hXτ] at hcomm
  simp only [curvatureOperator_apply, map_sub, LinearMap.sub_apply]
  linear_combination -hcomm

end Operator

section Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] {cov : CovariantDerivative I F V}
  {b : ∀ x, LinearMap.BilinForm ℝ (V x)}

/-- **The curvature tensor is skew for a pairing preserved by the connection**:
`b(R(u, v)w, z) = -b(w, R(u, v)z)` for a `C¹` connection on a finite-dimensional manifold and a
field `b` of bilinear forms which it preserves, if `b(σ, τ)` is `C²` for smooth
sections `σ` and `τ`. -/
theorem PreservesPairing.apply_curvatureTensor_eq_neg [FiniteDimensional ℝ E] [T2Space M]
    [IsManifold I ∞ M] [FiniteDimensional ℝ F] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
    [ContMDiffCovariantDerivative cov 1]
    (hcov : cov.PreservesPairing b)
    (hb : ∀ ⦃σ τ : Π x : M, V x⦄, CMDiff ∞ (T% σ) → CMDiff ∞ (T% τ) →
      CMDiff 2 (fun y ↦ b y (σ y) (τ y)))
    (x : M) (u v : TangentSpace I x) (w z : V x) :
    b x (cov.curvatureTensor x u v w) z = -b x w (cov.curvatureTensor x u v z) := by
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨σ, hσ, rfl⟩ := exists_contMDiff_section_eq I F ∞ w
  obtain ⟨τ, hτ, rfl⟩ := exists_contMDiff_section_eq I F ∞ z
  have hd {U : Π y : M, TangentSpace I y} {ρ : Π y : M, V y} (hU : CMDiff ∞ (T% U))
      (hρ : CMDiff ∞ (T% ρ)) : MDiffAt (T% (fun y ↦ cov ρ y (U y))) x :=
    (cov.contMDiff_apply (n := 1) (hU.of_le (by simp)) (hρ.of_le (by simp))).mdifferentiable
      one_ne_zero x
  rw [cov.curvatureTensor_apply x hX hY hσ, cov.curvatureTensor_apply x hX hY hτ]
  exact hcov.apply_curvatureOperator_eq_neg (hX.mdifferentiable (by simp) x)
    (hY.mdifferentiable (by simp) x) (.of_forall (hσ.mdifferentiable (by simp)))
    (.of_forall (hτ.mdifferentiable (by simp))) (hd hX hσ) (hd hY hσ) (hd hX hτ) (hd hY hτ)
    (by simpa only [minSmoothness_of_isRCLikeNormedField] using hb hσ hτ x)

end Tensor

end CovariantDerivative
