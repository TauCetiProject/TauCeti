/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Distribution
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.CompactSpace

/-!
# Pseudodifferential operators are continuous on smooth sections

Let `M` be a compact manifold modelled on `ℝⁿ`, let `E`, `F` be smooth complex vector bundles over
`M` with finite-dimensional model fibres, and let `P : Γ(E) → Γ(F)` be a classical
pseudodifferential operator (`TauCeti.sectionClassicalPseudodifferentialOperators`). This file
proves that `P` is continuous for the `C^∞` topologies `ContMDiffSection.frameTopology` of the
smooth sections of `E` and `F`, computed in any covering families of smooth frames
(`TauCeti.continuous_of_mem_sectionClassicalPseudodifferentialOperators`).

On a compact manifold the smooth sections are the bundle tests, with the same topology
(`TauCeti.BundleTest.ofCompactSpaceCLE`), and on bundle tests `P` acts as a continuous linear map
(`TauCeti.BundleTest.sectionPseudodifferentialCLM`), so `P` is that continuous map read through
these identifications (`TauCeti.BundleTest.sectionPseudodifferentialCLM_ofCompactSpace`).

Continuity of a linear map between the Fréchet spaces of smooth sections is the statement that
each `C^k` seminorm of `P u` is bounded by a multiple of some `C^l` seminorm of `u`: `P` loses at
most finitely many derivatives. The sharper Hölder estimates, with the loss given by the order of
`P`, are `TauCeti.exists_norm_holderSection_ofContMDiffSection_apply_le`.

## Main results

* `TauCeti.continuous_of_mem_sectionClassicalPseudodifferentialOperators`: classical
  pseudodifferential operators are continuous on smooth sections of a compact manifold.

## References

* M. Taylor, *Pseudodifferential Operators*, Princeton University Press, 1981, Chapter II, §5
  (pseudodifferential operators on compact manifolds, acting on smooth sections).
-/

public noncomputable section

open Bundle TopologicalSpace ContMDiffSection
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}

/-- On a compact manifold, a pseudodifferential operator acts on the bundle test of a smooth
section as it acts on the section. -/
@[simp]
theorem BundleTest.sectionPseudodifferentialCLM_ofCompactSpace
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    BundleTest.sectionPseudodifferentialCLM P hP (BundleTest.ofCompactSpace _ V E s) =
      BundleTest.ofCompactSpace _ W F (P s) :=
  BundleTest.ext fun x ↦ by simp

/-- **Pseudodifferential operators are continuous on smooth sections.** On a compact manifold, a
classical pseudodifferential operator `P : Γ(E) → Γ(F)` is continuous for the `C^∞` topologies
`ContMDiffSection.frameTopology` of any covering families of smooth frames of `E` and of `F`. -/
theorem continuous_of_mem_sectionClassicalPseudodifferentialOperators
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {ι : Type*} (e : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (e i)]
    (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet) (hcover : ∀ x, ∃ i, x ∈ U i)
    {κ : Type*} (e' : κ → Trivialization W (π W F)) [∀ j, MemTrivializationAtlas (e' j)]
    (U' : κ → Opens M) (hU' : ∀ j, (U' j : Set M) ⊆ (e' j).baseSet)
    (hcover' : ∀ x, ∃ j, x ∈ U' j) :
    letI := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e U hU
    letI := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e' U' hU'
    Continuous P := by
  let := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e U hU
  let := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e' U' hU'
  -- Through the identifications of smooth sections with bundle tests, `P` is the continuous
  -- action `BundleTest.sectionPseudodifferentialCLM` of `P` on bundle tests.
  refine ((BundleTest.ofCompactSpaceCLE e' U' hU' hcover').symm.continuous.comp
    ((BundleTest.sectionPseudodifferentialCLM P hP).continuous.comp
      (BundleTest.ofCompactSpaceCLE e U hU hcover).continuous)).congr fun s ↦ ?_
  exact ContMDiffSection.ext fun x ↦ by simp

end TauCeti
