/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import Mathlib.LinearAlgebra.BilinearForm.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Pairing
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Curvature of a connection which preserves a pairing

Let `b` be a field of bilinear forms on the fibres of a vector bundle `V`, and let `∇` be a
connection on `V` which satisfies the product rule
`v (b(σ, τ)) = b(∇_v σ, τ) + b(σ, ∇_v τ)`. Then the curvature of `∇` is skew for `b`:
`b(R(X, Y)σ, τ) = -b(σ, R(X, Y)τ)`. The form `b` need not be symmetric or nondegenerate. The
curvature symmetries of metric connections on Riemannian bundles and of connections compatible with
a nondegenerate metric of any signature are instances.

* `CovariantDerivative.pairing_curvatureOperator_eq_neg`: the statement for vector fields and
  sections, on a manifold modelled on a Banach space.
* `CovariantDerivative.pairing_curvatureTensor_eq_neg`: the statement for the curvature tensor of a
  smooth connection on a finite-dimensional manifold.
-/

public section

open Bundle Filter FiberBundle VectorField
open scoped ContDiff Manifold Topology

namespace CovariantDerivative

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

/-- **The curvature operator is skew for a pairing preserved by the connection.** Let `b` be a field
of bilinear forms such that `b(σ, τ)` is differentiable where `σ` and `τ` are, and satisfies the
product rule for `cov`. If the fields are differentiable at `x`, the sections are differentiable
near `x`, their covariant derivatives along the fields are differentiable at `x`, and `b(σ, τ)` is
`C²` at `x`, then `b(R(X, Y)σ, τ) = -b(σ, R(X, Y)τ)` there. -/
theorem pairing_curvatureOperator_eq_neg [CompleteSpace E] [IsManifold I 2 M]
    (hdiff : ∀ ⦃x : M⦄ ⦃σ τ : Π x : M, V x⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ b y (σ y) (τ y)) x)
    (hcov : ∀ ⦃x : M⦄ ⦃σ τ : Π x : M, V x⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      ∀ v : TangentSpace I x, mvfderiv I (fun y ↦ b y (σ y) (τ y)) x v =
        b x (cov σ x v) (τ x) + b x (σ x) (cov τ x v))
    {X Y : Π x : M, TangentSpace I x} {σ τ : Π x : M, V x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x)
    (hσ : ∀ᶠ y in 𝓝 x, MDiffAt (T% σ) y) (hτ : ∀ᶠ y in 𝓝 x, MDiffAt (T% τ) y)
    (hXσ : MDiffAt (T% (fun y ↦ cov σ y (X y))) x) (hYσ : MDiffAt (T% (fun y ↦ cov σ y (Y y))) x)
    (hXτ : MDiffAt (T% (fun y ↦ cov τ y (X y))) x) (hYτ : MDiffAt (T% (fun y ↦ cov τ y (Y y))) x)
    (hb : CMDiffAt 2 (fun y ↦ b y (σ y) (τ y)) x) :
    b x (cov.curvatureOperator X Y σ x) (τ x) = -b x (σ x) (cov.curvatureOperator X Y τ x) := by
  have hmin : minSmoothness ℝ 2 = 2 := minSmoothness_of_isRCLikeNormedField
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := 2) hmin.le
  have hcomm := mvfderiv_mlieBracket hb hmin.le hX hY
  rw [hcov hσ.self_of_nhds hτ.self_of_nhds,
    mvfderiv_mvfderiv_pairing hdiff hcov hσ hτ hYσ hYτ,
    mvfderiv_mvfderiv_pairing hdiff hcov hσ hτ hXσ hXτ] at hcomm
  simp only [curvatureOperator_apply, map_sub, LinearMap.sub_apply]
  linarith

/-- **The curvature tensor is skew for a pairing preserved by the connection**:
`b(R(u, v)w, z) = -b(w, R(u, v)z)` for a smooth connection on a finite-dimensional manifold and a
field `b` of bilinear forms which satisfies the product rule, if `b(σ, τ)` is `C²` for smooth
sections `σ` and `τ`. -/
theorem pairing_curvatureTensor_eq_neg [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ F] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
    [ContMDiffCovariantDerivative cov ∞]
    (hdiff : ∀ ⦃x : M⦄ ⦃σ τ : Π x : M, V x⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ b y (σ y) (τ y)) x)
    (hcov : ∀ ⦃x : M⦄ ⦃σ τ : Π x : M, V x⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      ∀ v : TangentSpace I x, mvfderiv I (fun y ↦ b y (σ y) (τ y)) x v =
        b x (cov σ x v) (τ x) + b x (σ x) (cov τ x v))
    (hb : ∀ ⦃σ τ : Π x : M, V x⦄, CMDiff ∞ (T% σ) → CMDiff ∞ (T% τ) →
      CMDiff 2 (fun y ↦ b y (σ y) (τ y)))
    (x : M) (u v : TangentSpace I x) (w z : V x) :
    b x (cov.curvatureTensor x u v w) z = -b x w (cov.curvatureTensor x u v z) := by
  have : IsManifold I 2 M := .of_le (n := ∞) (by simp)
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨σ, hσ, rfl⟩ := exists_contMDiff_section_eq I F ∞ w
  obtain ⟨τ, hτ, rfl⟩ := exists_contMDiff_section_eq I F ∞ z
  have hd {U : Π y : M, TangentSpace I y} {ρ : Π y : M, V y} (hU : CMDiff ∞ (T% U))
      (hρ : CMDiff ∞ (T% ρ)) : MDiffAt (T% (fun y ↦ cov ρ y (U y))) x :=
    (cov.contMDiff_apply hU hρ).mdifferentiable (by simp) x
  rw [cov.curvatureTensor_apply x hX hY hσ, cov.curvatureTensor_apply x hX hY hτ]
  exact pairing_curvatureOperator_eq_neg hdiff hcov (hX.mdifferentiable (by simp) x)
    (hY.mdifferentiable (by simp) x) (.of_forall (hσ.mdifferentiable (by simp)))
    (.of_forall (hτ.mdifferentiable (by simp))) (hd hX hσ) (hd hY hσ) (hd hX hτ) (hd hY hτ)
    (hb hσ hτ x)

end CovariantDerivative
