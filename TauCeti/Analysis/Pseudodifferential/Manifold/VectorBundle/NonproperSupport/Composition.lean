/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.NonproperSupport.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.TestLinearMap
import TauCeti.Geometry.Manifold.PartitionOfUnity.Complex

/-!
# Composition of pseudodifferential operators with one properly supported factor

Two classical pseudodifferential operators `A : Γ_c(E) → Γ(F)` and `B : Γ_c(F) → Γ(G)` between
bundles over a noncompact manifold cannot be composed in general, since the values of `A` need not
have compact support. The composition is defined when one of the two factors is properly supported.
If it is the left one, `Q : Γ(F) → Γ(G)`, it acts on all smooth sections and the composition is
`Q ∘ A`. If it is the right one, `Q : Γ(E) → Γ(F)`, it sends compactly supported sections to
compactly supported sections (`TauCeti.IsSectionProperlySupported.testLinearMap`) and the
composition is `A ∘ Q`. This file shows that in both cases the orders add, and that the locally
smoothing operators absorb properly supported operators on either side.

By definition of the order the composition is tested between compactly supported cutoffs `f` and
`g`. Since `Q` is properly supported, `f Q A g = f Q (χ A g)` and `f A Q g = (f A χ) Q g` for a
cutoff `χ` with compact support, and these are compositions of properly supported operators, to
which `TauCeti.comp_mem_sectionClassicalPseudodifferentialOperators` applies.

## Main declarations

* `TauCeti.comp_mem_testSectionClassicalPseudodifferentialOperators`: the order of `Q ∘ A`.
* `TauCeti.comp_testLinearMap_mem_testSectionClassicalPseudodifferentialOperators`: the order of
  `A ∘ Q`.
* `TauCeti.comp_mem_testSectionSmoothingPseudodifferentialOperators_of_left`,
  `TauCeti.comp_mem_testSectionSmoothingPseudodifferentialOperators_of_right`,
  `TauCeti.comp_testLinearMap_mem_testSectionSmoothingPseudodifferentialOperators`:
  compositions with a factor of order `-∞`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I.
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, AddCommGroup (G x)]
  [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, TopologicalSpace (G x)] [FiberBundle U G]
  [VectorBundle ℝ U G] [VectorBundle ℂ U G] [ContMDiffVectorBundle ∞ U G 𝓘(ℝ, CoordinateSpace n)]
  {m m' : ℝ}

/-! ### The properly supported factor on the left -/

section Left

variable {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
  {A : BundleTest 𝓘(ℝ, CoordinateSpace n) V E →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

/-- **Composition with a properly supported operator on the left.** If `Q : Γ(F) → Γ(G)` is a
properly supported classical pseudodifferential operator of order `m'`, and `A` is a classical
pseudodifferential operator of order `m` from the compactly supported sections of `E` to the
sections of `F`, not necessarily properly supported, then `Q ∘ A` has order `m' + m`. -/
theorem comp_mem_testSectionClassicalPseudodifferentialOperators
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hA : A ∈ testSectionClassicalPseudodifferentialOperators m) :
    Q ∘ₗ A ∈ testSectionClassicalPseudodifferentialOperators (m' + m) := by
  refine mem_testSectionClassicalPseudodifferentialOperators_iff.2 fun f g hf hg ↦ ?_
  -- On the support of `f`, `Q` only sees a compactly supported part `χ s` of its input.
  obtain ⟨χ, hχ, hQχ⟩ := (mem_sectionClassicalPseudodifferentialOperators_iff.1
    hQ).1.exists_hasCompactSupport_smul_comp_comp_smul_eq hf
  convert smul_mem_sectionClassicalPseudodifferentialOperators
    (comp_mem_sectionClassicalPseudodifferentialOperators hQ
      (mem_testSectionClassicalPseudodifferentialOperators_iff.1 hA χ g hχ hg)) f using 1
  refine LinearMap.ext fun s ↦ ?_
  simpa using (LinearMap.congr_fun hQχ (A (BundleTest.cutoff V E g hg s))).symm

/-- A properly supported classical pseudodifferential operator composed with a locally smoothing
operator is locally smoothing. -/
theorem comp_mem_testSectionSmoothingPseudodifferentialOperators_of_right
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hA : A ∈ testSectionSmoothingPseudodifferentialOperators) :
    Q ∘ₗ A ∈ testSectionSmoothingPseudodifferentialOperators :=
  mem_testSectionSmoothingPseudodifferentialOperators_iff.2 fun m ↦ by
    simpa using comp_mem_testSectionClassicalPseudodifferentialOperators hQ
      (mem_testSectionSmoothingPseudodifferentialOperators_iff.1 hA (m - m'))

/-- A properly supported operator of order `-∞` composed with a classical pseudodifferential
operator, not necessarily properly supported, is locally smoothing. -/
theorem comp_mem_testSectionSmoothingPseudodifferentialOperators_of_left
    (hQ : Q ∈ sectionSmoothingPseudodifferentialOperators)
    (hA : A ∈ testSectionClassicalPseudodifferentialOperators m) :
    Q ∘ₗ A ∈ testSectionSmoothingPseudodifferentialOperators :=
  mem_testSectionSmoothingPseudodifferentialOperators_iff.2 fun m' ↦ by
    simpa using comp_mem_testSectionClassicalPseudodifferentialOperators
      (mem_sectionSmoothingPseudodifferentialOperators_iff.1 hQ (m' - m)) hA

end Left

/-! ### The properly supported factor on the right -/

section Right

variable {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {A : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}

/-- **Composition with a properly supported operator on the right.** If `Q : Γ(E) → Γ(F)` is a
properly supported classical pseudodifferential operator of order `m`, and `A` is a classical
pseudodifferential operator of order `m'` from the compactly supported sections of `F` to the
sections of `G`, not necessarily properly supported, then `A ∘ Q` is defined on the compactly
supported sections of `E` and has order `m' + m`. -/
theorem comp_testLinearMap_mem_testSectionClassicalPseudodifferentialOperators
    (hA : A ∈ testSectionClassicalPseudodifferentialOperators m')
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) :
    A ∘ₗ (mem_sectionClassicalPseudodifferentialOperators_iff.1 hQ).1.testLinearMap ∈
      testSectionClassicalPseudodifferentialOperators (m' + m) := by
  refine mem_testSectionClassicalPseudodifferentialOperators_iff.2 fun f g hf hg ↦ ?_
  -- `Q` sends the sections supported in the support of `g` to sections supported in a compact `K`.
  obtain ⟨K, hK, hQK, -⟩ := isSectionProperlySupported_iff.1
    (mem_sectionClassicalPseudodifferentialOperators_iff.1 hQ).1 _ hg.isCompact
  obtain ⟨χ, hχ, hχ1⟩ := hK.exists_contMDiffMap_complex_one_nhds_hasCompactSupport
    𝓘(ℝ, CoordinateSpace n)
  convert comp_mem_sectionClassicalPseudodifferentialOperators
    (mem_testSectionClassicalPseudodifferentialOperators_iff.1 hA f χ hf hχ)
    (comp_smul_mem_sectionClassicalPseudodifferentialOperators hQ g) using 1
  refine LinearMap.ext fun s ↦ ?_
  have hs : (mem_sectionClassicalPseudodifferentialOperators_iff.1 hQ).1.testLinearMap
      (BundleTest.cutoff V E g hg s) = BundleTest.cutoff W F χ hχ (Q (g • s)) := by
    have h := BundleTest.cutoff_toSection_eq_self hχ
      (s := (mem_sectionClassicalPseudodifferentialOperators_iff.1 hQ).1.testLinearMap
        (BundleTest.cutoff V E g hg s)) fun x hx ↦ hχ1.self_of_nhdsSet x <| hQK (g • s)
          ((ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra g s).trans
            inter_subset_left)
          ((Q (g • s)).mem_tsupport_of_ne_zero (by simpa using hx))
    rwa [IsSectionProperlySupported.toSection_testLinearMap, BundleTest.toSection_cutoff,
      eq_comm] at h
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, hs, LinearMap.id_apply]

/-- A locally smoothing operator composed with a properly supported classical pseudodifferential
operator on the right is locally smoothing. -/
theorem comp_testLinearMap_mem_testSectionSmoothingPseudodifferentialOperators
    (hA : A ∈ testSectionSmoothingPseudodifferentialOperators)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) :
    A ∘ₗ (mem_sectionClassicalPseudodifferentialOperators_iff.1 hQ).1.testLinearMap ∈
      testSectionSmoothingPseudodifferentialOperators :=
  mem_testSectionSmoothingPseudodifferentialOperators_iff.2 fun m' ↦ by
    simpa using
      comp_testLinearMap_mem_testSectionClassicalPseudodifferentialOperators
        (mem_testSectionSmoothingPseudodifferentialOperators_iff.1 hA (m' - m)) hQ

end Right

end TauCeti
