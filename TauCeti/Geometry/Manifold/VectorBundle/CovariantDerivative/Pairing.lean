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
# Second derivatives of a pairing preserved by a connection

Let `b` be a field of bilinear forms on the fibres of a vector bundle `V`, and let `∇` be a
connection on `V` which satisfies the product rule
`v (b(σ, τ)) = b(∇_v σ, τ) + b(σ, ∇_v τ)`. This file differentiates the product rule once more
(`CovariantDerivative.mvfderiv_mvfderiv_pairing`). The form `b` need not be symmetric or
nondegenerate, so the result applies to the inner product of a Riemannian bundle and to
nondegenerate metrics of any signature.

The regularity of `b` enters only through the functions `b(σ, τ)`: they are differentiable when `σ`
and `τ` are.
-/

public section

open Bundle Filter
open scoped Manifold Topology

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

/-- The second derivative of `b(σ, τ)` along `Y` and then `v`, for a field `b` of bilinear forms
that satisfies the product rule for the connection `cov`. -/
theorem mvfderiv_mvfderiv_pairing {b : ∀ x, LinearMap.BilinForm ℝ (V x)}
    (hdiff : ∀ ⦃x : M⦄ ⦃σ τ : Π x : M, V x⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ b y (σ y) (τ y)) x)
    (hcov : ∀ ⦃x : M⦄ ⦃σ τ : Π x : M, V x⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      ∀ v : TangentSpace I x, mvfderiv I (fun y ↦ b y (σ y) (τ y)) x v =
        b x (cov σ x v) (τ x) + b x (σ x) (cov τ x v))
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
    exact hcov hy hy' _
  rw [hev.mvfderiv_eq, mvfderiv_fun_add (hdiff hYσ hτ.self_of_nhds) (hdiff hσ.self_of_nhds hYτ),
    _root_.add_apply, hcov hYσ hτ.self_of_nhds, hcov hσ.self_of_nhds hYτ]

end CovariantDerivative
