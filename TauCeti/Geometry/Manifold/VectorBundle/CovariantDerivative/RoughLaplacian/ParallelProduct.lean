/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The rough Laplacian of a parallel product of sections

Let `V₁`, `V₂` and `V` be vector bundles over a Riemannian manifold `M` with smooth connections
`∇¹`, `∇²` and `∇`, and let `T_x : V₁ x × V₂ x → V x` be a family of bilinear maps, written
`s · t`. Suppose that the product is smooth and parallel: for smooth sections `s` of `V₁` and `t`
of `V₂`, the section `s · t` of `V` is smooth, and

`∇_v (s · t) = ∇¹_v s · t + s · ∇²_v t`.

Examples are the tensor product `V = V₁ ⊗ V₂` with the induced connection, scalar multiplication,
and the identification of the half-spinors of a twisted `Spinᶜ` structure with `W ⊗ E`. This file
proves the second-order Leibniz rules

`∇²(s · t)(u, v) = ∇²s(u, v) · t + ∇_u s · ∇_v t + ∇_v s · ∇_u t + s · ∇²t(u, v)`,

`∇*∇(s · t) = ∇*∇s · t - 2 ∑ᵢ ∇_{eᵢ} s · ∇_{eᵢ} t + s · ∇*∇t`,

the second in an orthonormal basis `eᵢ` of the tangent space. Smoothness and the first-order rule
are only asked for smooth sections, and the fibre maps need no continuity.

## Main results

* `CovariantDerivative.secondCovariantDerivative_parallelProduct`: the rule for `∇²`.
* `CovariantDerivative.roughLaplacian_parallelProduct`: the rule for `∇*∇`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 4
  (the second covariant derivative and product rules for connections).
-/

public section

open Bundle FiberBundle TauCeti
open scoped ContDiff Manifold

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, ContinuousSMul ℝ (V₁ x)] [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℝ (V₂ x)] [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (cov₁ : _root_.CovariantDerivative I F₁ V₁) [ContMDiffCovariantDerivative cov₁ ∞]
  (cov₂ : _root_.CovariantDerivative I F₂ V₂) [ContMDiffCovariantDerivative cov₂ ∞]
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
  {T : Π x : M, V₁ x →ₗ[ℝ] V₂ x →ₗ[ℝ] V x}
  (hT : ∀ {s : Π x : M, V₁ x} {t : Π x : M, V₂ x}, CMDiff ∞ (T% s) → CMDiff ∞ (T% t) →
    CMDiff ∞ (T% fun y ↦ T y (s y) (t y)))
  (hcov : ∀ {s : Π x : M, V₁ x} {t : Π x : M, V₂ x}, CMDiff ∞ (T% s) → CMDiff ∞ (T% t) →
    ∀ x v, cov (fun y ↦ T y (s y) (t y)) x v = T x (cov₁ s x v) (t x) + T x (s x) (cov₂ t x v))
  {s : Π x : M, V₁ x} {t : Π x : M, V₂ x}

include hT hcov in
/-- **Leibniz rule for the second covariant derivative of a parallel product.** For a smooth
parallel family of bilinear maps `T`, written `s · t`, and smooth sections `s` and `t`,
`∇²(s · t)(u, v) = ∇²s(u, v) · t + ∇_u s · ∇_v t + ∇_v s · ∇_u t + s · ∇²t(u, v)`. -/
theorem secondCovariantDerivative_parallelProduct (hs : CMDiff ∞ (T% s)) (ht : CMDiff ∞ (T% t))
    (x : M) (u v : TangentSpace I x) :
    cov.secondCovariantDerivative covT (fun y ↦ T y (s y) (t y)) x u v =
      T x (cov₁.secondCovariantDerivative covT s x u v) (t x) +
        T x (cov₁ s x u) (cov₂ t x v) + T x (cov₁ s x v) (cov₂ t x u) +
          T x (s x) (cov₂.secondCovariantDerivative covT t x u v) := by
  -- Extend `v` to a smooth vector field `Y`; then `∇_Y (s · t) = ∇_Y s · t + s · ∇_Y t`.
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hs' : CMDiff ∞ (T% fun y ↦ cov₁ s y (Y y)) := cov₁.contMDiff_apply hY (by simpa using hs)
  have ht' : CMDiff ∞ (T% fun y ↦ cov₂ t y (Y y)) := cov₂.contMDiff_apply hY (by simpa using ht)
  have hsum : (fun y ↦ cov (fun z ↦ T z (s z) (t z)) y (Y y)) =
      (fun y ↦ T y (cov₁ s y (Y y)) (t y)) + fun y ↦ T y (s y) (cov₂ t y (Y y)) :=
    funext fun y ↦ hcov hs ht y (Y y)
  rw [secondCovariantDerivative_apply cov covT (hT hs ht) x hY,
    secondCovariantDerivative_apply cov₁ covT hs x hY,
    secondCovariantDerivative_apply cov₂ covT ht x hY, hsum,
    cov.isCovariantDerivativeOnUniv.add ((hT hs' ht).mdifferentiable (by simp) x)
      ((hT hs ht').mdifferentiable (by simp) x),
    add_apply, hcov hs' ht, hcov hs ht', hcov hs ht]
  simp only [map_sub, LinearMap.sub_apply]
  abel

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

include hT hcov in
/-- **Leibniz rule for the rough Laplacian of a parallel product.** For a smooth parallel family of
bilinear maps `T`, written `s · t`, smooth sections `s` and `t`, and an orthonormal basis `eᵢ` of
the tangent space at `x`, `∇*∇(s · t) = ∇*∇s · t - 2 ∑ᵢ ∇_{eᵢ} s · ∇_{eᵢ} t + s · ∇*∇t`. -/
theorem roughLaplacian_parallelProduct (hs : CMDiff ∞ (T% s)) (ht : CMDiff ∞ (T% t)) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    cov.roughLaplacian covT (fun y ↦ T y (s y) (t y)) x =
      T x (cov₁.roughLaplacian covT s x) (t x) -
        (2 : ℝ) • ∑ i, T x (cov₁ s x (b i)) (cov₂ t x (b i)) +
          T x (s x) (cov₂.roughLaplacian covT t x) := by
  rw [roughLaplacian_eq_sum cov covT _ x b, roughLaplacian_eq_sum cov₁ covT _ x b,
    roughLaplacian_eq_sum cov₂ covT _ x b]
  simp only [secondCovariantDerivative_parallelProduct cov₁ cov₂ cov covT hT hcov hs ht,
    Finset.sum_add_distrib, map_neg, map_sum, LinearMap.neg_apply, LinearMap.sum_apply]
  module

end CovariantDerivative
