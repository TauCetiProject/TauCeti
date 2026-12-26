/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.PoissonBracket
public import TauCeti.Topology.Stratification.Conical

/-!
# Stratified symplectic spaces

A **stratified symplectic space** in the sense of Sjamaar and Lerman is a stratified space `X`
whose strata are symplectic manifolds, together with an algebra `C^∞(X)` of continuous functions
which is a Poisson algebra, such that restricting to each stratum is a map of Poisson algebras into
the smooth functions of the stratum. The singular reduced spaces of Hamiltonian actions are the
motivating examples
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isStratifiedSymplecticSpace_orbitType`).

This file states this as a predicate `TauCeti.IsStratifiedSymplecticSpace τ A b` on a function
`τ : X → ι` giving the type of a point, a subalgebra `A` of the real functions on `X` and a bracket
`b` on functions. Its conditions are:

* `X` is Hausdorff and `τ` is a cone-charted decomposition of `X`
  (`TauCeti.IsConeChartedDecomposition`), whose strata (`TauCeti.stratum`) are therefore locally
  closed and locally finite and satisfy the frontier condition;
* the functions in `A` are continuous, and `b` restricts to a Poisson bracket on `A`: it is
  bilinear, antisymmetric, a derivation of the product and satisfies the Jacobi identity;
* every stratum is the image of a topological embedding `j : N → X` of a symplectic manifold
  `(N, η)` along which the functions in `A` pull back to smooth functions, with
  `b F₁ F₂ ∘ j = {F₁ ∘ j, F₂ ∘ j}_η`.

This is weaker than the definition of Sjamaar and Lerman in two ways: `X` is not assumed
paracompact, and the links of the cone charts are only compact spaces, not themselves stratified
(see `TauCeti.IsConeChartedDecomposition`).

## Main definitions

* `TauCeti.IsStratifiedSymplecticSpace`: `τ`, `A` and `b` make `X` a stratified symplectic space.

## Main results

* `TauCeti.IsStratifiedSymplecticSpace.bracket_add_right`,
  `TauCeti.IsStratifiedSymplecticSpace.bracket_smul_right`,
  `TauCeti.IsStratifiedSymplecticSpace.bracket_mul_left`,
  `TauCeti.IsStratifiedSymplecticSpace.bracket_self`: the laws of a Poisson bracket that follow from
  antisymmetry.

## References

* R. Sjamaar and E. Lerman, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Definitions 1.1, 1.7 and 1.12.
-/

public section

noncomputable section

open Set Topology
open scoped ContDiff Manifold

namespace TauCeti

universe u v w

variable {X : Type u} [TopologicalSpace X] {ι : Type v}

/-- `X` is a **stratified symplectic space** for the type function `τ : X → ι`, the algebra `A` of
smooth functions and the bracket `b`, after Sjamaar and Lerman, when

* `X` is Hausdorff and `τ` is a cone-charted decomposition of `X`
  (`TauCeti.IsConeChartedDecomposition`), with links in `Type w`;
* the functions in `A` are continuous and `b` is a Poisson bracket on `A`;
* every stratum (`TauCeti.stratum`) is the image of a topological embedding `j : N → X` of a
  symplectic manifold `(N, η)` modelled on a Euclidean space, along which the functions in `A` pull
  back to smooth functions and `b` pulls back to the Poisson bracket of `η`.

Unlike the definition of Sjamaar and Lerman, `X` is not assumed paracompact and the links are not
assumed stratified. -/
structure IsStratifiedSymplecticSpace (τ : X → ι) (A : Subalgebra ℝ (X → ℝ))
    (b : (X → ℝ) → (X → ℝ) → X → ℝ) : Prop where
  /-- The space is Hausdorff. -/
  t2Space : T2Space X
  /-- The type function is a cone-charted decomposition. -/
  isConeChartedDecomposition : IsConeChartedDecomposition.{u, v, w} τ
  /-- The smooth functions are continuous. -/
  continuous_of_mem {F : X → ℝ} : F ∈ A → Continuous F
  /-- The bracket of two smooth functions is smooth. -/
  bracket_mem {F₁ F₂ : X → ℝ} : F₁ ∈ A → F₂ ∈ A → b F₁ F₂ ∈ A
  /-- The bracket is additive in its first argument. -/
  bracket_add_left {F₁ F₂ F₃ : X → ℝ} : F₁ ∈ A → F₂ ∈ A → F₃ ∈ A →
    b (F₁ + F₂) F₃ = b F₁ F₃ + b F₂ F₃
  /-- The bracket is homogeneous in its first argument. -/
  bracket_smul_left {F₁ F₂ : X → ℝ} : F₁ ∈ A → F₂ ∈ A → ∀ r : ℝ, b (r • F₁) F₂ = r • b F₁ F₂
  /-- The bracket is antisymmetric. -/
  neg_bracket {F₁ F₂ : X → ℝ} : F₁ ∈ A → F₂ ∈ A → -b F₂ F₁ = b F₁ F₂
  /-- The bracket is a derivation of the product in its second argument (the Leibniz rule). -/
  bracket_mul_right {F₁ F₂ F₃ : X → ℝ} : F₁ ∈ A → F₂ ∈ A → F₃ ∈ A →
    b F₁ (F₂ * F₃) = F₂ * b F₁ F₃ + F₃ * b F₁ F₂
  /-- The Jacobi identity. -/
  bracket_jacobi {F₁ F₂ F₃ : X → ℝ} : F₁ ∈ A → F₂ ∈ A → F₃ ∈ A →
    b F₁ (b F₂ F₃) + b F₂ (b F₃ F₁) + b F₃ (b F₁ F₂) = 0
  /-- Every stratum is a symplectic manifold, and restricting to it is a map of Poisson
  algebras. -/
  exists_symplectic_stratum (x : X) : ∃ (n : ℕ) (N : Type u) (_ : TopologicalSpace N)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
    (_ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ N)
    (η : SmoothTwoForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N) (j : N → X),
      η.IsSymplectic ∧ IsEmbedding j ∧ range j = stratum τ x ∧
      (∀ F ∈ A, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ (F ∘ j)) ∧
      ∀ F₁ ∈ A, ∀ F₂ ∈ A, b F₁ F₂ ∘ j = η.poissonBracket (F₁ ∘ j) (F₂ ∘ j)

namespace IsStratifiedSymplecticSpace

variable {τ : X → ι} {A : Subalgebra ℝ (X → ℝ)} {b : (X → ℝ) → (X → ℝ) → X → ℝ}
  {F₁ F₂ F₃ : X → ℝ}

/-- The bracket of a stratified symplectic space is additive in its second argument. -/
theorem bracket_add_right (h : IsStratifiedSymplecticSpace.{u, v, w} τ A b) (hF₁ : F₁ ∈ A)
    (hF₂ : F₂ ∈ A) (hF₃ : F₃ ∈ A) : b F₁ (F₂ + F₃) = b F₁ F₂ + b F₁ F₃ := by
  rw [← h.neg_bracket hF₁ (add_mem hF₂ hF₃), h.bracket_add_left hF₂ hF₃ hF₁, neg_add,
    h.neg_bracket hF₁ hF₂, h.neg_bracket hF₁ hF₃]

/-- The bracket of a stratified symplectic space is homogeneous in its second argument. -/
theorem bracket_smul_right (h : IsStratifiedSymplecticSpace.{u, v, w} τ A b) (hF₁ : F₁ ∈ A)
    (hF₂ : F₂ ∈ A) (r : ℝ) : b F₁ (r • F₂) = r • b F₁ F₂ := by
  rw [← h.neg_bracket hF₁ (Subalgebra.smul_mem A hF₂ r), h.bracket_smul_left hF₂ hF₁, ← smul_neg,
    h.neg_bracket hF₁ hF₂]

/-- The bracket of a stratified symplectic space is a derivation of the product in its first
argument. -/
theorem bracket_mul_left (h : IsStratifiedSymplecticSpace.{u, v, w} τ A b) (hF₁ : F₁ ∈ A)
    (hF₂ : F₂ ∈ A) (hF₃ : F₃ ∈ A) : b (F₁ * F₂) F₃ = F₁ * b F₂ F₃ + F₂ * b F₁ F₃ := by
  rw [← h.neg_bracket (mul_mem hF₁ hF₂) hF₃, h.bracket_mul_right hF₃ hF₁ hF₂, neg_add, ← mul_neg,
    ← mul_neg, h.neg_bracket hF₂ hF₃, h.neg_bracket hF₁ hF₃, add_comm]

/-- The bracket of a stratified symplectic space is alternating. -/
theorem bracket_self (h : IsStratifiedSymplecticSpace.{u, v, w} τ A b) (hF : F₁ ∈ A) :
    b F₁ F₁ = 0 := by
  funext x
  have hx := congrFun (h.neg_bracket hF hF) x
  rw [Pi.neg_apply] at hx
  rw [Pi.zero_apply]
  linarith

end IsStratifiedSymplecticSpace

end TauCeti
