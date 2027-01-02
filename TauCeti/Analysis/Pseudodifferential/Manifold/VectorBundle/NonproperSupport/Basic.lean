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
* `TauCeti.comp_toSection_mem_testSectionSmoothingPseudodifferentialOperators`: a properly supported
  smoothing operator restricts to a locally smoothing one.
* `TauCeti.isSectionProperlySupported_smul_comp_cutoff`: the compressions are properly supported.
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

/-- Compressing a compression by smaller cutoffs: if `χ = 1` on the support of `f` and `χ' = 1` on
the support of `g`, then `f (χ A χ') g = f A g`. -/
theorem smul_comp_smul_comp_cutoff {χ χ' : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hχ' : HasCompactSupport χ') (hg : HasCompactSupport g)
    (hf1 : ∀ x ∈ tsupport f, χ x = 1) (hg1 : ∀ x ∈ tsupport g, χ' x = 1) :
    f • ((χ • (A ∘ₗ BundleTest.cutoff V E χ' hχ')) ∘ₗ (g • LinearMap.id)) =
      f • (A ∘ₗ BundleTest.cutoff V E g hg) := by
  refine LinearMap.ext fun s ↦ ContMDiffSection.ext fun x ↦ ?_
  have hs : BundleTest.cutoff V E χ' hχ' (g • s) = BundleTest.cutoff V E g hg s := by
    simpa using BundleTest.cutoff_toSection_eq_self hχ' (s := BundleTest.cutoff V E g hg s)
      fun y hy ↦ hg1 y (by_contra fun h ↦ hy (by simp [image_eq_zero_of_notMem_tsupport h]))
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
  IsSectionProperlySupportedAlong (BundleTest.toSection ℂ _ V E) A

theorem isTestSectionProperlySupported_iff :
    IsTestSectionProperlySupported A ↔ ∀ K : Set M, IsCompact K → ∃ K' : Set M, IsCompact K' ∧
      (∀ s : BundleTest 𝓘(ℝ, CoordinateSpace n) V E,
        closure {x | s x ≠ 0} ⊆ K → (A s).tsupport ⊆ K') ∧
      ∀ s : BundleTest 𝓘(ℝ, CoordinateSpace n) V E,
        (∀ᶠ y in 𝓝ˢ K', s y = 0) → ∀ x ∈ K, A s x = 0 := by
  simp only [IsTestSectionProperlySupported, isSectionProperlySupportedAlong_iff,
    ContMDiffSection.tsupport_def, BundleTest.toSection_apply]

/-- Proper support on bundle tests is proper support along the map to smooth sections, so the
lemmas about `TauCeti.IsSectionProperlySupportedAlong` apply to it. -/
theorem isTestSectionProperlySupported_iff_along :
    IsTestSectionProperlySupported A ↔
      IsSectionProperlySupportedAlong (BundleTest.toSection ℂ _ V E) A :=
  Iff.rfl

theorem isTestSectionProperlySupported_zero :
    IsTestSectionProperlySupported (0 : BundleTest 𝓘(ℝ, CoordinateSpace n) V E →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :=
  isSectionProperlySupportedAlong_zero

theorem IsTestSectionProperlySupported.add (hA : IsTestSectionProperlySupported A)
    (hB : IsTestSectionProperlySupported B) : IsTestSectionProperlySupported (A + B) :=
  IsSectionProperlySupportedAlong.add hA hB

/-- Multiplying a properly supported operator on bundle tests on the left by a complex-valued smooth
function `f` gives a properly supported operator. -/
theorem IsTestSectionProperlySupported.smul_left (hA : IsTestSectionProperlySupported A)
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) : IsTestSectionProperlySupported (f • A) :=
  IsSectionProperlySupportedAlong.smul_left hA f

theorem IsTestSectionProperlySupported.smul (hA : IsTestSectionProperlySupported A) (c : ℂ) :
    IsTestSectionProperlySupported (c • A) :=
  IsSectionProperlySupportedAlong.smul hA c

theorem IsTestSectionProperlySupported.sub (hA : IsTestSectionProperlySupported A)
    (hB : IsTestSectionProperlySupported B) : IsTestSectionProperlySupported (A - B) :=
  IsSectionProperlySupportedAlong.sub hA hB

/-- **Composition with a properly supported operator on the left.** A properly supported operator
on smooth sections composed with a properly supported operator on bundle tests is properly
supported. -/
theorem IsSectionProperlySupported.comp_isTestSectionProperlySupported {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U] {G : M → Type*} [TopologicalSpace (TotalSpace U G)]
    [∀ x, AddCommGroup (G x)] [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)]
    [∀ x, TopologicalSpace (G x)] [FiberBundle U G] [VectorBundle ℝ U G] [VectorBundle ℂ U G]
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
    (hR : IsSectionProperlySupported R) (hA : IsTestSectionProperlySupported A) :
    IsTestSectionProperlySupported (R ∘ₗ A) :=
  hR.comp_along hA

/-- The restriction of a properly supported operator to compactly supported sections is properly
supported. -/
theorem IsSectionProperlySupported.comp_toSection (hP : IsSectionProperlySupported P) :
    IsTestSectionProperlySupported (P ∘ₗ BundleTest.toSection ℂ _ V E) :=
  isSectionProperlySupportedAlong_iff.2 fun K hK ↦ by
    obtain ⟨K', hK', h₁, h₂⟩ := isSectionProperlySupported_iff.1 hP K hK
    exact ⟨K', hK', fun s ↦ h₁ _, fun s ↦ h₂ _⟩

/-- **Compressions are properly supported.** For compactly supported `f` and `g`, the compression
`s ↦ f A (g s)` of an operator `A` on bundle tests is properly supported, whatever the supports of
`A`: its values are supported in the support of `f`, and it vanishes when `s` vanishes near the
support of `g`. -/
theorem isSectionProperlySupported_smul_comp_cutoff (hf : HasCompactSupport f)
    (hg : HasCompactSupport g) :
    IsSectionProperlySupported (f • (A ∘ₗ BundleTest.cutoff V E g hg)) :=
  isSectionProperlySupported_iff.2 fun _ _ ↦ ⟨tsupport f ∪ tsupport g,
    hf.isCompact.union hg.isCompact, fun s _ ↦
    (ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra f _).trans
      (inter_subset_left.trans subset_union_left), fun s hs x _ ↦ by
    -- `g s = 0`, since `s` vanishes near the support of `g`.
    have hgs : BundleTest.cutoff V E g hg s = 0 := BundleTest.ext fun y ↦ by
      rw [BundleTest.cutoff_apply]
      by_cases hy : y ∈ tsupport g
      · simp [hs.self_of_nhdsSet y (subset_union_right hy)]
      · simp [image_eq_zero_of_notMem_tsupport hy]
    simp [hgs]⟩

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
    rw [LinearMap.comp_assoc, BundleTest.toSection_comp_cutoff]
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
  rw [LinearMap.comp_assoc, BundleTest.toSection_comp_cutoff, hPθ]

/-- A properly supported operator between bundles has order `-∞` exactly when its restriction to
compactly supported sections is locally smoothing. -/
theorem IsSectionProperlySupported.comp_toSection_mem_smoothing_iff
    (hP : IsSectionProperlySupported P) :
    P ∘ₗ BundleTest.toSection ℂ _ V E ∈ testSectionSmoothingPseudodifferentialOperators ↔
      P ∈ sectionSmoothingPseudodifferentialOperators := by
  simp only [mem_testSectionSmoothingPseudodifferentialOperators_iff,
    mem_sectionSmoothingPseudodifferentialOperators_iff, hP.comp_toSection_mem_iff]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The restriction of a properly supported smoothing operator to bundle tests is a locally
smoothing operator. -/
theorem comp_toSection_mem_testSectionSmoothingPseudodifferentialOperators
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators) :
    P ∘ₗ BundleTest.toSection ℂ _ V E ∈ testSectionSmoothingPseudodifferentialOperators :=
  mem_testSectionSmoothingPseudodifferentialOperators_iff.2 fun m ↦
    comp_toSection_mem_testSectionClassicalPseudodifferentialOperators
      (mem_sectionSmoothingPseudodifferentialOperators_iff.1 hP m)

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
