/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Pairings preserved by a connection

Let `b` be a field of bilinear forms on the fibres of a vector bundle `V`. A connection `∇` on `V`
preserves `b` if it satisfies the product rule `v (b(σ, τ)) = b(∇_v σ, τ) + b(σ, ∇_v τ)`. The form
`b` need not be symmetric or nondegenerate, so the notion covers the inner product of a Riemannian
bundle and nondegenerate metrics of any signature.

The regularity of `b` enters only through the functions `b(σ, τ)`: they are differentiable when `σ`
and `τ` are.

## Main definitions and results

* `CovariantDerivative.PreservesPairing`: the connection preserves the pairing `b`.
* `CovariantDerivative.PreservesPairing.mvfderiv_mvfderiv`: the product rule differentiated once
  more.
-/

public section

open Bundle Filter
open scoped Manifold Topology

namespace CovariantDerivative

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

variable (cov b) in
/-- A connection `∇` **preserves the pairing** given by a field `b` of bilinear forms if, for
sections `σ` and `τ` differentiable at a point, `b(σ, τ)` is differentiable there and
`v (b(σ, τ)) = b(∇_v σ, τ) + b(σ, ∇_v τ)` for every tangent vector `v`. For real bundles of finite
rank and a field `b` of continuous forms with the first property, this says that the covariant
derivative `CovariantDerivative.derivBilinearTensor` of `b` vanishes
(`CovariantDerivative.preservesPairing_iff_derivBilinearTensor_eq_zero`). -/
structure PreservesPairing : Prop where
  /-- The pairing of two differentiable sections is differentiable. -/
  mdifferentiableAt : ∀ ⦃x : M⦄ ⦃σ τ : Π x : M, V x⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
    MDiffAt (fun y ↦ b y (σ y) (τ y)) x
  /-- The product rule. -/
  mvfderiv_eq : ∀ ⦃x : M⦄ ⦃σ τ : Π x : M, V x⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
    ∀ v : TangentSpace I x, mvfderiv I (fun y ↦ b y (σ y) (τ y)) x v =
      b x (cov σ x v) (τ x) + b x (σ x) (cov τ x v)

/-- The second derivative of `b(σ, τ)` along `Y` and then `v`, for a field `b` of bilinear forms
preserved by the connection `cov`. -/
theorem PreservesPairing.mvfderiv_mvfderiv (hcov : cov.PreservesPairing b)
    {Y : Π x : M, TangentSpace I x} {σ τ : Π x : M, V x} {x : M}
    (hσ : ∀ᶠ y in 𝓝 x, MDiffAt (T% σ) y) (hτ : ∀ᶠ y in 𝓝 x, MDiffAt (T% τ) y)
    (hYσ : MDiffAt (T% (fun y ↦ cov σ y (Y y))) x) (hYτ : MDiffAt (T% (fun y ↦ cov τ y (Y y))) x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ mvfderiv I (fun z ↦ b z (σ z) (τ z)) y (Y y)) x v =
      b x (cov (fun y ↦ cov σ y (Y y)) x v) (τ x) + b x (cov σ x (Y x)) (cov τ x v) +
        (b x (cov σ x v) (cov τ x (Y x)) + b x (σ x) (cov (fun y ↦ cov τ y (Y y)) x v)) := by
  have hev : (fun y ↦ mvfderiv I (fun z ↦ b z (σ z) (τ z)) y (Y y)) =ᶠ[𝓝 x] fun y ↦
      b y (cov σ y (Y y)) (τ y) + b y (σ y) (cov τ y (Y y)) := by
    filter_upwards [hσ, hτ] with y hy hy'
    exact hcov.mvfderiv_eq hy hy' _
  rw [hev.mvfderiv_eq, mvfderiv_fun_add (hcov.mdifferentiableAt hYσ hτ.self_of_nhds)
      (hcov.mdifferentiableAt hσ.self_of_nhds hYτ), _root_.add_apply,
    hcov.mvfderiv_eq hYσ hτ.self_of_nhds, hcov.mvfderiv_eq hσ.self_of_nhds hYτ]

end CovariantDerivative
