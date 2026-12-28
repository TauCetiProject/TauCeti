/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Smoothing
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Cutoff
import TauCeti.Geometry.Manifold.PartitionOfUnity.Complex

/-!
# Pseudodifferential operators between bundles without proper support

Let `M` be a manifold modelled on `ℝⁿ` and let `E`, `F` be smooth complex vector bundles over `M`.
The operators of `TauCeti.sectionClassicalPseudodifferentialOperators` act on all smooth sections of
`E`, which is possible because they are properly supported. On a noncompact manifold an integral
operator whose kernel does not vanish far from the diagonal, such as the inverse of `1 - Δ` on `ℝⁿ`,
is in general only defined on sections with compact support, and its values need not have compact
support. This file defines the classical pseudodifferential operators in this generality, following
Hörmander (III, §18.1), as linear maps

`A : Γ_c(E) → Γ(F)`

from the bundle tests `TauCeti.BundleTest` to the smooth sections. The condition is local: `A` has
order `m` when for all smooth functions `f` and `g` with compact support the compression
`s ↦ f A (g s)`, which is defined on all smooth sections and is properly supported, is a classical
pseudodifferential operator of order `m`
(`TauCeti.testSectionClassicalPseudodifferentialOperators`). No continuity of `A` is assumed; the
compressions act continuously on bundle tests by `TauCeti.BundleTest.sectionPseudodifferentialCLM`.
The operators which have every order are the **locally smoothing** ones
(`TauCeti.testSectionSmoothingPseudodifferentialOperators`).

On a properly supported operator the definition changes nothing: `P` has order `m` exactly when its
restriction to compactly supported sections does
(`TauCeti.IsSectionProperlySupported.comp_toSection_mem_iff`). Indeed `g P` only sees its input on a
compact set, so that `g P = g P h` for a compactly supported `h`, and the order is a local property.
Pseudolocality also persists: `f A g` has order `-∞` when `f` and `g` have disjoint compact supports
(`TauCeti.smul_comp_cutoff_mem_sectionSmoothingPseudodifferentialOperators`), because it is
`f (χ A χ') g` for cutoffs `χ` and `χ'`, where `χ A χ'` is properly supported.

## Main definitions

* `TauCeti.testSectionClassicalPseudodifferentialOperators m`: the classical pseudodifferential
  operators of order `m` from the compactly supported sections of `E` to the sections of `F`.
* `TauCeti.testSectionSmoothingPseudodifferentialOperators`: the locally smoothing operators.
* `TauCeti.IsTestSectionProperlySupported`: proper support of an operator defined on compactly
  supported sections.

## Main results

* `TauCeti.mem_testSectionSmoothingPseudodifferentialOperators_iff_forall_smul_comp_cutoff_mem`: an
  operator is locally smoothing exactly when its compressions have order `-∞`.
* `TauCeti.IsSectionProperlySupported.comp_toSection_mem_iff`,
  `TauCeti.IsSectionProperlySupported.comp_toSection_mem_smoothing_iff`: agreement with the
  properly supported classes.
* `TauCeti.smul_comp_cutoff_mem_sectionSmoothingPseudodifferentialOperators`: pseudolocality.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I.
-/

public section

noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  {A : BundleTest 𝓘(ℝ, CoordinateSpace n) V E →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {B : BundleTest 𝓘(ℝ, CoordinateSpace n) V E →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m : ℝ}

/-! ### The compressions of an operator defined on bundle tests -/

/-- The compression `s ↦ f A (g s)` of an operator `A` on bundle tests, evaluated at a point. -/
theorem smul_comp_cutoff_apply (hg : HasCompactSupport g)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) :
    (f • (A ∘ₗ BundleTest.cutoff V E g hg)) s x = f x • A (BundleTest.cutoff V E g hg s) x := by
  simp only [LinearMap.smul_apply, LinearMap.comp_apply,
    ContMDiffSection.smul_apply_of_normedAlgebra]

/-- The compression of the restriction of `P` to bundle tests is the compression of `P`. -/
theorem smul_comp_toSection_comp_cutoff (hg : HasCompactSupport g) :
    f • ((P ∘ₗ BundleTest.toSection ℂ 𝓘(ℝ, CoordinateSpace n) V E) ∘ₗ
      BundleTest.cutoff V E g hg) = f • (P ∘ₗ (g • LinearMap.id)) :=
  LinearMap.ext fun s ↦ by simp

/-- Compressing a compression by smaller cutoffs: if `χ = 1` on the support of `f` and `χ' = 1` on
the support of `g`, then `f (χ A χ') g = f A g`. -/
theorem smul_comp_smul_comp_cutoff {χ χ' : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hχ' : HasCompactSupport χ') (hg : HasCompactSupport g)
    (hf1 : ∀ x ∈ tsupport f, χ x = 1) (hg1 : ∀ x ∈ tsupport g, χ' x = 1) :
    f • ((χ • (A ∘ₗ BundleTest.cutoff V E χ' hχ')) ∘ₗ (g • LinearMap.id)) =
      f • (A ∘ₗ BundleTest.cutoff V E g hg) := by
  refine LinearMap.ext fun s ↦ ContMDiffSection.ext fun x ↦ ?_
  have hs : BundleTest.cutoff V E χ' hχ' (g • s) = BundleTest.cutoff V E g hg s :=
    BundleTest.ext fun y ↦ by
      by_cases hy : y ∈ tsupport g
      · simp [hg1 y hy]
      · simp [image_eq_zero_of_notMem_tsupport hy]
  rw [smul_comp_comp_smul_apply, smul_comp_cutoff_apply, smul_comp_cutoff_apply, hs]
  by_cases hx : x ∈ tsupport f
  · rw [hf1 x hx, one_smul]
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-! ### Proper support of operators defined on bundle tests -/

/-- An operator `A` from the compactly supported smooth sections of `E` to the smooth sections of
`F` is **properly supported** when for every compact set `K` there is a compact set `K'` such that
`A s` is supported in `K'` whenever `s` is supported in `K`, and `A s` vanishes on `K` whenever `s`
vanishes on a neighbourhood of `K'`. This is `TauCeti.IsSectionProperlySupported` for operators
defined only on compactly supported sections. -/
def IsTestSectionProperlySupported
    (A : BundleTest 𝓘(ℝ, CoordinateSpace n) V E →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    Prop :=
  ∀ K : Set M, IsCompact K → ∃ K' : Set M, IsCompact K' ∧
    (∀ s : BundleTest 𝓘(ℝ, CoordinateSpace n) V E,
      closure {x | s x ≠ 0} ⊆ K → (A s).tsupport ⊆ K') ∧
    ∀ s : BundleTest 𝓘(ℝ, CoordinateSpace n) V E, (∀ᶠ y in 𝓝ˢ K', s y = 0) → ∀ x ∈ K, A s x = 0

theorem isTestSectionProperlySupported_iff :
    IsTestSectionProperlySupported A ↔ ∀ K : Set M, IsCompact K → ∃ K' : Set M, IsCompact K' ∧
      (∀ s : BundleTest 𝓘(ℝ, CoordinateSpace n) V E,
        closure {x | s x ≠ 0} ⊆ K → (A s).tsupport ⊆ K') ∧
      ∀ s : BundleTest 𝓘(ℝ, CoordinateSpace n) V E,
        (∀ᶠ y in 𝓝ˢ K', s y = 0) → ∀ x ∈ K, A s x = 0 :=
  Iff.rfl

theorem isTestSectionProperlySupported_zero :
    IsTestSectionProperlySupported (0 : BundleTest 𝓘(ℝ, CoordinateSpace n) V E →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :=
  fun K hK ↦ ⟨K, hK, fun _ _ ↦ by simp [ContMDiffSection.tsupport_zero], fun _ _ _ _ ↦ by simp⟩

theorem IsTestSectionProperlySupported.add (hA : IsTestSectionProperlySupported A)
    (hB : IsTestSectionProperlySupported B) : IsTestSectionProperlySupported (A + B) := by
  intro K hK
  obtain ⟨K₁, hK₁, hA₁, hA₂⟩ := hA K hK
  obtain ⟨K₂, hK₂, hB₁, hB₂⟩ := hB K hK
  refine ⟨K₁ ∪ K₂, hK₁.union hK₂, fun s hs ↦ ?_, fun s hs x hx ↦ ?_⟩
  · rw [LinearMap.add_apply]
    exact (ContMDiffSection.tsupport_add_subset _ _).trans
      (union_subset_union (hA₁ s hs) (hB₁ s hs))
  · rw [LinearMap.add_apply, ContMDiffSection.coe_add, Pi.add_apply,
      hA₂ s (hs.filter_mono (nhdsSet_mono subset_union_left)) x hx,
      hB₂ s (hs.filter_mono (nhdsSet_mono subset_union_right)) x hx, add_zero]

/-- Multiplying a properly supported operator on bundle tests on the left by a complex-valued smooth
function `f` gives a properly supported operator. -/
theorem IsTestSectionProperlySupported.smul_left (hA : IsTestSectionProperlySupported A)
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) : IsTestSectionProperlySupported (f • A) := by
  intro K hK
  obtain ⟨K', hK', hA₁, hA₂⟩ := hA K hK
  refine ⟨K', hK', fun s hs ↦ ?_, fun s hs x hx ↦ ?_⟩
  · rw [LinearMap.smul_apply]
    exact (ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra f (A s)).trans
      (inter_subset_right.trans (hA₁ s hs))
  · simp [hA₂ s hs x hx]

theorem IsTestSectionProperlySupported.smul (hA : IsTestSectionProperlySupported A) (c : ℂ) :
    IsTestSectionProperlySupported (c • A) := by
  have hc : c • A = (ContMDiffMap.const c : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) • A :=
    LinearMap.ext fun s ↦ (ContMDiffSection.const_smul_of_normedAlgebra c (A s)).symm
  rw [hc]
  exact hA.smul_left _

theorem IsTestSectionProperlySupported.sub (hA : IsTestSectionProperlySupported A)
    (hB : IsTestSectionProperlySupported B) : IsTestSectionProperlySupported (A - B) := by
  simpa [sub_eq_add_neg] using hA.add (hB.smul (-1))

/-- **Composition with a properly supported operator on the left.** A properly supported operator
on smooth sections composed with a properly supported operator on bundle tests is properly
supported. -/
theorem IsSectionProperlySupported.comp_isTestSectionProperlySupported {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U] {G : M → Type*} [TopologicalSpace (TotalSpace U G)]
    [∀ x, AddCommGroup (G x)] [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)]
    [∀ x, TopologicalSpace (G x)] [FiberBundle U G] [VectorBundle ℝ U G] [VectorBundle ℂ U G]
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
    (hR : IsSectionProperlySupported R) (hA : IsTestSectionProperlySupported A) :
    IsTestSectionProperlySupported (R ∘ₗ A) := by
  have := ChartedSpace.locallyCompactSpace (CoordinateSpace n) M
  intro K hK
  obtain ⟨K₁, hK₁, hA₁, -⟩ := hA K hK
  obtain ⟨K₂, hK₂, hR₁, -⟩ := isSectionProperlySupported_iff.1 hR K₁ hK₁
  obtain ⟨K₃, hK₃, -, hR₂⟩ := isSectionProperlySupported_iff.1 hR K hK
  obtain ⟨L, hL, hK₃L⟩ := exists_compact_superset hK₃
  obtain ⟨K₄, hK₄, -, hA₂⟩ := hA L hL
  refine ⟨K₂ ∪ K₄, hK₂.union hK₄, fun s hs ↦ (hR₁ _ (hA₁ s hs)).trans subset_union_left,
    fun s hs ↦ hR₂ (A s) ?_⟩
  have hAs := hA₂ s (hs.filter_mono (nhdsSet_mono subset_union_right))
  exact Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 hK₃L) fun y hy ↦
    hAs y (interior_subset hy)

/-- The restriction of a properly supported operator to compactly supported sections is properly
supported. -/
theorem IsSectionProperlySupported.comp_toSection (hP : IsSectionProperlySupported P) :
    IsTestSectionProperlySupported (P ∘ₗ BundleTest.toSection ℂ _ V E) := fun K hK ↦ by
  obtain ⟨K', hK', h₁, h₂⟩ := isSectionProperlySupported_iff.1 hP K hK
  exact ⟨K', hK', fun s hs ↦ h₁ _ ((BundleTest.tsupport_toSection s).trans_subset hs),
    fun s hs ↦ h₂ _ (by simpa using hs)⟩

/-! ### The classes -/

section Classes

variable [T2Space M] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]

/-- The **classical pseudodifferential operators of order `m`, not necessarily properly supported**,
from sections of `E` to sections of `F`: the linear maps `A` from the compactly supported smooth
sections of `E` to the smooth sections of `F` all of whose compressions `s ↦ f A (g s)`, by smooth
functions `f` and `g` with compact support, are classical pseudodifferential operators of order
`m`. -/
def testSectionClassicalPseudodifferentialOperators (m : ℝ) :
    Submodule ℂ
      (BundleTest 𝓘(ℝ, CoordinateSpace n) V E →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) where
  carrier := {A | ∀ (f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯), HasCompactSupport f →
    ∀ hg : HasCompactSupport g,
      f • (A ∘ₗ BundleTest.cutoff V E g hg) ∈ sectionClassicalPseudodifferentialOperators m}
  zero_mem' f g _ hg := by simp
  add_mem' hA hB f g hf hg := by
    rw [LinearMap.add_comp, smul_add]
    exact add_mem (hA f g hf hg) (hB f g hf hg)
  smul_mem' c A hA f g hf hg := by
    rw [LinearMap.smul_comp, smul_comm]
    exact Submodule.smul_mem _ c (hA f g hf hg)

theorem mem_testSectionClassicalPseudodifferentialOperators_iff :
    A ∈ testSectionClassicalPseudodifferentialOperators m ↔
      ∀ (f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯), HasCompactSupport f →
        ∀ hg : HasCompactSupport g,
          f • (A ∘ₗ BundleTest.cutoff V E g hg) ∈ sectionClassicalPseudodifferentialOperators m :=
  Iff.rfl

/-- The **locally smoothing operators** from sections of `E` to sections of `F`: the operators on
bundle tests which are pseudodifferential of every real order, without proper support. -/
def testSectionSmoothingPseudodifferentialOperators :
    Submodule ℂ
      (BundleTest 𝓘(ℝ, CoordinateSpace n) V E →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :=
  ⨅ m : ℝ, testSectionClassicalPseudodifferentialOperators m

theorem mem_testSectionSmoothingPseudodifferentialOperators_iff :
    A ∈ testSectionSmoothingPseudodifferentialOperators ↔
      ∀ m : ℝ, A ∈ testSectionClassicalPseudodifferentialOperators m :=
  Submodule.mem_iInf _

/-- An operator on bundle tests is locally smoothing exactly when all its compressions by smooth
functions with compact support have order `-∞`. -/
theorem mem_testSectionSmoothingPseudodifferentialOperators_iff_forall_smul_comp_cutoff_mem :
    A ∈ testSectionSmoothingPseudodifferentialOperators ↔
      ∀ (f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯), HasCompactSupport f →
        ∀ hg : HasCompactSupport g,
          f • (A ∘ₗ BundleTest.cutoff V E g hg) ∈ sectionSmoothingPseudodifferentialOperators := by
  simp only [mem_testSectionSmoothingPseudodifferentialOperators_iff,
    mem_testSectionClassicalPseudodifferentialOperators_iff,
    mem_sectionSmoothingPseudodifferentialOperators_iff]
  exact ⟨fun h f g hf hg m ↦ h m f g hf hg, fun h m f g hf hg ↦ h f g hf hg m⟩

/-- A locally smoothing operator is a classical pseudodifferential operator of every order. -/
theorem
  testSectionSmoothingPseudodifferentialOperators_le_testSectionClassicalPseudodifferentialOperators
    (m : ℝ) :
    testSectionSmoothingPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E) (W := W)
      (F := F) ≤ testSectionClassicalPseudodifferentialOperators m :=
  iInf_le _ m

/-- An operator on bundle tests of order `m - k`, `k ∈ ℕ`, has order `m`. -/
theorem testSectionClassicalPseudodifferentialOperators_le {m' : ℝ} (k : ℕ) (hk : m' = m - k) :
    testSectionClassicalPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E) (W := W)
      (F := F) m' ≤ testSectionClassicalPseudodifferentialOperators m :=
  fun _ hA f g hf hg ↦ sectionClassicalPseudodifferentialOperators_le k hk (hA f g hf hg)

/-- Restricting a properly supported classical pseudodifferential operator to compactly supported
sections gives an operator of the same order on bundle tests. -/
theorem comp_toSection_mem_testSectionClassicalPseudodifferentialOperators
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    P ∘ₗ BundleTest.toSection ℂ _ V E ∈ testSectionClassicalPseudodifferentialOperators m :=
  fun f g _ hg ↦ by
    rw [smul_comp_toSection_comp_cutoff]
    exact smul_mem_sectionClassicalPseudodifferentialOperators
      (comp_smul_mem_sectionClassicalPseudodifferentialOperators hP g) f

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]

/-- **Proper support and the order on compactly supported sections.** A properly supported operator
between bundles has order `m` as soon as its restriction to compactly supported sections does. -/
theorem IsSectionProperlySupported.comp_toSection_mem_iff (hP : IsSectionProperlySupported P) :
    P ∘ₗ BundleTest.toSection ℂ _ V E ∈ testSectionClassicalPseudodifferentialOperators m ↔
      P ∈ sectionClassicalPseudodifferentialOperators m := by
  refine ⟨fun h ↦ mem_sectionClassicalPseudodifferentialOperators_of_forall_smul_mem hP
    fun K hK ↦ ?_, comp_toSection_mem_testSectionClassicalPseudodifferentialOperators⟩
  obtain ⟨χ, hχ, hχ1⟩ := hK.exists_contMDiffMap_complex_one_nhds_hasCompactSupport
    𝓘(ℝ, CoordinateSpace n)
  -- On the support of `χ`, the operator only sees a compactly supported part `θ s` of its input.
  obtain ⟨θ, hθ, hPθ⟩ := hP.exists_hasCompactSupport_smul_comp_comp_smul_eq hχ
  refine ⟨χ, fun x hx ↦ hχ1.self_of_nhdsSet x hx, ?_⟩
  convert h χ θ hχ hθ using 1
  rw [smul_comp_toSection_comp_cutoff, hPθ]

/-- A properly supported operator between bundles has order `-∞` exactly when its restriction to
compactly supported sections is locally smoothing. -/
theorem IsSectionProperlySupported.comp_toSection_mem_smoothing_iff
    (hP : IsSectionProperlySupported P) :
    P ∘ₗ BundleTest.toSection ℂ _ V E ∈ testSectionSmoothingPseudodifferentialOperators ↔
      P ∈ sectionSmoothingPseudodifferentialOperators := by
  simp only [mem_testSectionSmoothingPseudodifferentialOperators_iff,
    mem_sectionSmoothingPseudodifferentialOperators_iff, hP.comp_toSection_mem_iff]

/-- **Pseudolocality without proper support.** If `f` and `g` have disjoint compact supports, the
compression `s ↦ f A (g s)` of a classical pseudodifferential operator `A` on bundle tests has order
`-∞`. -/
theorem smul_comp_cutoff_mem_sectionSmoothingPseudodifferentialOperators
    (hA : A ∈ testSectionClassicalPseudodifferentialOperators m) (hf : HasCompactSupport f)
    (hg : HasCompactSupport g) (hfg : Disjoint (tsupport f) (tsupport g)) :
    f • (A ∘ₗ BundleTest.cutoff V E g hg) ∈ sectionSmoothingPseudodifferentialOperators := by
  obtain ⟨χ, hχ, hχ1⟩ := hf.isCompact.exists_contMDiffMap_complex_one_nhds_hasCompactSupport
    𝓘(ℝ, CoordinateSpace n)
  obtain ⟨χ', hχ', hχ1'⟩ := hg.isCompact.exists_contMDiffMap_complex_one_nhds_hasCompactSupport
    𝓘(ℝ, CoordinateSpace n)
  rw [← smul_comp_smul_comp_cutoff hχ' hg (fun x hx ↦ hχ1.self_of_nhdsSet x hx)
    fun x hx ↦ hχ1'.self_of_nhdsSet x hx]
  exact smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators (hA χ χ' hχ hχ') hfg

end Classes

end TauCeti
