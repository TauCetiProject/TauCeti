/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.PoissonBracket
public import TauCeti.RingTheory.Poisson.Basic
public import TauCeti.Topology.Stratification.Conical

/-!
# Stratified symplectic spaces

A **stratified symplectic space** in the sense of Sjamaar and Lerman is a stratified space `X`
whose strata are symplectic manifolds, together with an algebra `C^∞(X)` of continuous functions
which is a Poisson algebra, such that restricting to each stratum is a map of Poisson algebras into
the smooth functions of the stratum. The singular reduced spaces of Hamiltonian actions are the
motivating examples
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isStratifiedSymplecticSpace_orbitType`).

This file states this as a predicate `TauCeti.IsStratifiedSymplecticSpace τ A π` on a function
`τ : X → ι` giving the type of a point, a subalgebra `A` of the real functions on `X` and a Poisson
bracket `π : TauCeti.PoissonBracket ℝ A`. Its conditions are:

* `X` is Hausdorff and `τ` is a cone-charted decomposition of `X`
  (`TauCeti.IsConeChartedDecomposition`), whose strata (`TauCeti.stratum`) are therefore locally
  closed and locally finite and satisfy the frontier condition;
* the functions in `A` are continuous;
* every stratum is the image of a topological embedding `j : N → X` of a symplectic manifold
  `(N, η)` along which the functions in `A` pull back to smooth functions, with
  `π F₁ F₂ ∘ j = {F₁ ∘ j, F₂ ∘ j}_η`.

This is weaker than the definition of Sjamaar and Lerman in two ways: `X` is not assumed
paracompact, and the links of the cone charts are only compact spaces, not themselves stratified
(see `TauCeti.IsConeChartedDecomposition`).

The laws of the bracket, for example that constants are Casimir functions
(`TauCeti.PoissonBracket.map_algebraMap`), are those of `TauCeti.PoissonBracket`.

## Main definitions

* `TauCeti.IsStratifiedSymplecticSpace`: `τ`, `A` and `π` make `X` a stratified symplectic space.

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
smooth functions and the Poisson bracket `π` on `A`, after Sjamaar and Lerman, when

* `X` is Hausdorff and `τ` is a cone-charted decomposition of `X`
  (`TauCeti.IsConeChartedDecomposition`), with links in `Type w`;
* the functions in `A` are continuous;
* every stratum (`TauCeti.stratum`) is the image of a topological embedding `j : N → X` of a
  symplectic manifold `(N, η)` modelled on a Euclidean space, along which the functions in `A` pull
  back to smooth functions and `π` pulls back to the Poisson bracket of `η`.

Unlike the definition of Sjamaar and Lerman, `X` is not assumed paracompact and the links are not
assumed stratified. -/
structure IsStratifiedSymplecticSpace (τ : X → ι) (A : Subalgebra ℝ (X → ℝ))
    (π : PoissonBracket ℝ A) : Prop where
  /-- The space is Hausdorff. -/
  t2Space : T2Space X
  /-- The type function is a cone-charted decomposition. -/
  isConeChartedDecomposition : IsConeChartedDecomposition.{u, v, w} τ
  /-- The smooth functions are continuous. -/
  continuous_of_mem {F : X → ℝ} : F ∈ A → Continuous F
  /-- Every stratum is a symplectic manifold, and restricting to it is a map of Poisson
  algebras. -/
  exists_symplectic_stratum (x : X) : ∃ (n : ℕ) (N : Type u) (_ : TopologicalSpace N)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
    (_ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ N)
    (η : SmoothTwoForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N) (j : N → X),
      η.IsSymplectic ∧ IsEmbedding j ∧ range j = stratum τ x ∧
      (∀ F ∈ A, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ (F ∘ j)) ∧
      ∀ F₁ F₂ : A,
        (π F₁ F₂ : X → ℝ) ∘ j = η.poissonBracket ((F₁ : X → ℝ) ∘ j) ((F₂ : X → ℝ) ∘ j)

end TauCeti
