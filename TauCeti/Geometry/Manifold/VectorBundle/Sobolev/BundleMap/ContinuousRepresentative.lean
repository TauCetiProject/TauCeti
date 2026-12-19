/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Morrey

/-!
# Continuous representatives under smooth bundle maps

Let `Φ x : V x →L[ℝ] W x` be a smooth morphism of smooth real vector bundles over a manifold `M`,
acting on Sobolev sections by `TauCeti.SobolevSection.bundleMapL`, from the space `W^{k,p}(V)` of a
finite bundle atlas `A` of `V` to the space `W^{k,p}(W)` of the atlas `A.ofBaseSet h` of `W`. When
the elements of `W^{k,p}(V)` have continuous representatives
(`TauCeti.SobolevSection.HasContinuousRepresentatives`), the image of `w` has the continuous
representative `x ↦ Φ x (w x)`: applying `Φ` commutes with taking continuous representatives
(`TauCeti.SobolevSection.toSection_bundleMapL`), hence with evaluation at points
(`TauCeti.SobolevSection.evalL_bundleMapL`).

This is what makes quantities defined by evaluating Sobolev sections at points, such as the
incidence sign of a real Cauchy–Riemann operator, invariant under bundle isomorphisms.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ENNReal ContDiff

universe u

namespace TauCeti.SobolevSection

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, E)]
  {A : FiniteBundleAtlas E M F V}
  {h : ∀ i, closure (A.dom i) ⊆ (trivializationAt G W (A.center i)).baseSet}
  {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

section Map

variable {Φ : ∀ x, V x →L[ℝ] W x}
  (hΦ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F →L[ℝ] G)) ∞
    fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x (Φ x))

include hΦ in
/-- **Bundle maps commute with continuous representatives.** When the elements of `W^{k,p}(V)`
have continuous representatives, the image of `w` under the smooth bundle morphism `Φ` has the
continuous representative `x ↦ Φ x (w x)`. -/
@[simp]
theorem toSection_bundleMapL (hc : HasContinuousRepresentatives A μ p k)
    (w : SobolevSection A μ p k) :
    toSection (bundleMapL A h hΦ μ p k w) = fun x ↦ Φ x (toSection w x) :=
  (eq_toSection (w := bundleMapL A h hΦ μ p k w)
    (hΦ.continuous.clm_bundle_apply (continuous_toSection hc w))
    (chartValueL_bundleMapL_ae_coord (chartValueL_ae_eq_coord_toSection hc w))).symm

include hΦ in
/-- **Bundle maps commute with point evaluation.** When the elements of `W^{k,p}(V)` and of
`W^{k,p}(W)` have continuous representatives, evaluating the image of `w` under the smooth bundle
morphism `Φ` at `x` gives `Φ x` applied to the value of `w` at `x`. -/
theorem evalL_bundleMapL (hc : HasContinuousRepresentatives A μ p k)
    (hc' : HasContinuousRepresentatives (A.ofBaseSet h) μ p k) (x : M)
    (w : SobolevSection A μ p k) :
    evalL hc' x (bundleMapL A h hΦ μ p k w) = Φ x (evalL hc x w) := by
  rw [evalL_apply, evalL_apply, toSection_bundleMapL hΦ hc]

end Map

end TauCeti.SobolevSection
