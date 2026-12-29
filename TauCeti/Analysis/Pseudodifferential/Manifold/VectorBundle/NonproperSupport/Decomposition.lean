/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.NonproperSupport.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.LocallyFiniteSum
import TauCeti.Geometry.Manifold.PartitionOfUnity.Complex
import TauCeti.Topology.Algebra.Support

/-!
# The properly supported part of a pseudodifferential operator between bundles

Let `E`, `F` be smooth complex vector bundles over a σ-compact manifold `M` modelled on `ℝⁿ`. A
classical pseudodifferential operator `A : Γ_c(E) → Γ(F)`, defined only on compactly supported
sections (`TauCeti.testSectionClassicalPseudodifferentialOperators`), is

`A = P + R`

with `P` a properly supported classical pseudodifferential operator of the same order, which acts on
all smooth sections, and `R` locally smoothing (Hörmander III, §18.1). So the symbol
calculus of properly supported operators applies to `A`, up to operators with smooth kernels.

For the proof take smooth functions `gᵢ` with sum `1` and `hᵢ` equal to `1` near the support of
`gᵢ`, with supports in the compact sets of a locally finite family
(`TauCeti.exists_locallyFinite_finsum_complex_eq_one`), and put `P = ∑ᵢ gᵢ A hᵢ`. In terms of
kernels, this multiplies that of `A` by `∑ᵢ gᵢ(x) hᵢ(y)`, which is `1` near the diagonal. Then `P`
is a properly supported operator of order `m`, by the theorem on locally finite sums
(`TauCeti.locallyFiniteSum_mem_sectionClassicalPseudodifferentialOperators`). Between two compactly
supported cutoffs `f` and `γ`, the remainder `A - P` is a finite sum of the operators
`f gᵢ A (1 - hᵢ) γ`, which have order `-∞` by pseudolocality.

The part `P` is unique modulo operators of order `-∞`, so its principal symbol is determined by `A`.
If `A` is itself properly supported, in the sense that it satisfies the two support conditions of
`TauCeti.IsSectionProperlySupported` on compactly supported sections, there is no remainder: `A` is
the restriction of exactly one properly supported operator on all smooth sections, and that operator
has the order of `A`.

## Main results

* `TauCeti.exists_mem_sub_comp_toSection_mem_testSectionSmoothingPseudodifferentialOperators`: the
  decomposition `A = P + R`, with the equivalence
  `mem_testSectionClassicalPseudodifferentialOperators_iff_exists_sub_comp_toSection_mem`.
* `sub_mem_sectionSmoothingPseudodifferentialOperators_of_sub_comp_toSection_mem`: uniqueness of `P`
  modulo order `-∞`, and `TauCeti.sectionClassicalPrincipalSymbol_eq_of_sub_comp_toSection_mem`: its
  principal symbol depends only on `A`.
* `TauCeti.IsTestSectionProperlySupported.existsUnique_comp_toSection_eq`: a properly supported
  operator on compactly supported sections extends uniquely to a properly supported operator on all
  smooth sections, and
  `IsTestSectionProperlySupported.existsUnique_mem_sectionClassicalPseudodifferentialOperators`:
  the extension of an operator of order `m` has order `m`.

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
  {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {m : ℝ}

section Pieces

variable {ι : Type*} {g : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {S : ι → Set M}

/-- Let `gᵢ` have sum `1` and supports in the sets `Sᵢ` of a locally finite family, and let
`P = ∑ᵢ gᵢ A hᵢ`. Between cutoffs `f` and `γ` with compact support, the remainder `A - P` is the
finite sum of the operators `f gᵢ A (1 - hᵢ) γ`. -/
private theorem smul_sub_locallyFiniteSum_comp_toSection_comp_cutoff (hS : LocallyFinite S)
    (hgS : ∀ i, tsupport (g i) ⊆ S i) (hg1 : ∀ x, ∑ᶠ i, g i x = 1)
    {h : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hh : ∀ i, HasCompactSupport (h i))
    {f γ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hf : HasCompactSupport f)
    (hγ : HasCompactSupport γ) (hγh : ∀ i, HasCompactSupport ⇑((1 - h i) * γ)) :
    f • ((A - ContMDiffSection.locallyFiniteSum
        (fun i ↦ g i • (A ∘ₗ BundleTest.cutoff V E (h i) (hh i)))
        (ContMDiffSection.locallyFinite_smul_apply_ne_zero (hS.subset hgS) _) ∘ₗ
          BundleTest.toSection ℂ _ V E) ∘ₗ BundleTest.cutoff V E γ hγ) =
      ∑ i ∈ (hS.finite_nonempty_inter_compact hf.isCompact).toFinset,
        (f * g i) • (A ∘ₗ BundleTest.cutoff V E ((1 - h i) * γ) (hγh i)) := by
  refine LinearMap.ext fun s ↦ ContMDiffSection.ext fun x ↦ ?_
  simp only [LinearMap.coe_sum, Finset.sum_apply, ContMDiffSection.coe_sum,
    smul_comp_cutoff_apply]
  by_cases hx : x ∈ tsupport f
  swap
  · simp [image_eq_zero_of_notMem_tsupport hx]
  set I := (hS.finite_nonempty_inter_compact hf.isCompact).toFinset
  set P := ContMDiffSection.locallyFiniteSum
    (fun i ↦ g i • (A ∘ₗ BundleTest.cutoff V E (h i) (hh i))) _
  set u := BundleTest.cutoff V E γ hγ s
  have hu (i : ι) : BundleTest.cutoff V E ((1 - h i) * γ) (hγh i) s =
      u - BundleTest.cutoff V E (h i) (hh i) (BundleTest.toSection ℂ _ V E u) :=
    BundleTest.ext fun y ↦ by simp [u, sub_mul, sub_smul, mul_smul]
  have hI : ∑ i ∈ I, g i x = 1 := by
    rw [← hg1 x, finsum_eq_sum_of_support_subset (s := I) _ fun i hi ↦
      (hS.finite_nonempty_inter_compact hf.isCompact).mem_toFinset.2
        ⟨x, hgS i (subset_tsupport _ hi), hx⟩]
  have hPu : P (BundleTest.toSection ℂ _ V E u) x = ∑ i ∈ I, g i x •
      A (BundleTest.cutoff V E (h i) (hh i) (BundleTest.toSection ℂ _ V E u)) x := by
    rw [ContMDiffSection.locallyFiniteSum_apply_eq_sum hS (fun i s ↦
        (ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra _ _).trans
          (inter_subset_left.trans (hgS i))) hf.isCompact _ hx]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comp_cutoff_apply _ _ _
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, ContMDiffSection.coe_sub, Pi.sub_apply,
    hPu, hu, map_sub, ContMDiffMap.coe_mul, Pi.mul_apply, mul_smul, smul_sub,
    Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_smul, hI, one_smul]

end Pieces

/-! ### Properly supported operators extend to all smooth sections -/

section Extension

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]

/-- A properly supported operator between bundles is determined by its values on compactly supported
sections. -/
theorem IsSectionProperlySupported.eq_of_comp_toSection_eq (hP : IsSectionProperlySupported P)
    (hQ : IsSectionProperlySupported Q)
    (h : P ∘ₗ BundleTest.toSection ℂ _ V E = Q ∘ₗ BundleTest.toSection ℂ _ V E) : P = Q := by
  refine LinearMap.ext fun s ↦ ContMDiffSection.ext fun x ↦ ?_
  obtain ⟨K₁, hK₁, hP₁⟩ := hP.exists_isCompact_forall_eqOn (isCompact_singleton (x := x))
  obtain ⟨K₂, hK₂, hQ₂⟩ := hQ.exists_isCompact_forall_eqOn (isCompact_singleton (x := x))
  obtain ⟨χ, hχ, hχ1⟩ :=
    (hK₁.union hK₂).exists_contMDiffMap_complex_one_nhds_hasCompactSupport
      𝓘(ℝ, CoordinateSpace n)
  have hs (y : M) (hy : y ∈ K₁ ∪ K₂) : s y = (χ • s) y := by simp [hχ1.self_of_nhdsSet y hy]
  rw [hP₁ s (χ • s) (fun y hy ↦ hs y (.inl hy)) x rfl,
    hQ₂ s (χ • s) (fun y hy ↦ hs y (.inr hy)) x rfl]
  simpa using congrArg (fun u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ ↦ u x)
    (LinearMap.congr_fun h (BundleTest.cutoff V E χ hχ s))

/-- **Properly supported operators act on all smooth sections.** On a σ-compact manifold, a
properly supported operator on compactly supported sections extends to a properly supported operator
on all smooth sections, in exactly one way. -/
theorem IsTestSectionProperlySupported.existsUnique_comp_toSection_eq [SigmaCompactSpace M]
    (hA : IsTestSectionProperlySupported A) :
    ∃! P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      IsSectionProperlySupported P ∧ P ∘ₗ BundleTest.toSection ℂ _ V E = A := by
  obtain ⟨ι, g, _, S, hSc, hS, hgS, -, -, -, -, hg1⟩ :=
    exists_locallyFinite_finsum_complex_eq_one 𝓘(ℝ, CoordinateSpace n) (M := M)
  -- On `Sᵢ`, the operator `A` only sees its input near a compact set `Lᵢ`. Cut off by `χᵢ = 1` near
  -- `Lᵢ`, and take `P s = ∑ᵢ gᵢ A (χᵢ s)`.
  choose L hL _ hAL using fun i ↦ isTestSectionProperlySupported_iff.1 hA (S i) (hSc i)
  choose χ hχ hχ1 using fun i ↦
    (hL i).exists_contMDiffMap_complex_one_nhds_hasCompactSupport
      𝓘(ℝ, CoordinateSpace n)
  set T := fun i ↦ A ∘ₗ BundleTest.cutoff V E (χ i) (hχ i)
  set P := ContMDiffSection.locallyFiniteSum (fun i ↦ g i • T i)
    (ContMDiffSection.locallyFinite_smul_apply_ne_zero (hS.subset hgS) T)
  have hP (s x) : P s x = ∑ᶠ i, g i x • A (BundleTest.cutoff V E (χ i) (hχ i) s) x := by
    simp [P, T]
  have hPA : P ∘ₗ BundleTest.toSection ℂ _ V E = A := by
    refine LinearMap.ext fun s ↦ ContMDiffSection.ext fun x ↦ ?_
    have hterm (i : ι) : g i x • A (BundleTest.cutoff V E (χ i) (hχ i)
        (BundleTest.toSection ℂ _ V E s)) x = g i x • A s x := by
      by_cases hx : x ∈ S i
      · have h := hAL i (BundleTest.cutoff V E (χ i) (hχ i) (BundleTest.toSection ℂ _ V E s) - s)
          ((hχ1 i).mono fun y hy ↦ by simp [hy]) x hx
        rw [map_sub, ContMDiffSection.coe_sub, Pi.sub_apply, sub_eq_zero] at h
        rw [h]
      · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hgS i h)]
    rw [LinearMap.comp_apply, hP, finsum_congr hterm, ← finsum_smul, hg1, one_smul]
  suffices h : IsSectionProperlySupported P from
    ⟨P, ⟨h, hPA⟩, fun Q hQ ↦ hQ.1.eq_of_comp_toSection_eq h (hQ.2.trans hPA.symm)⟩
  refine isSectionProperlySupported_iff.2 fun K hK ↦ ?_
  obtain ⟨K', hK', h₁, h₂⟩ := isTestSectionProperlySupported_iff.1 hA K hK
  refine ⟨K', hK', fun s hs ↦ ?_, fun s hs x hx ↦ ?_⟩
  · -- A section supported in `K` is a bundle test, on which `P` is `A`.
    obtain ⟨s, rfl⟩ := (BundleTest.mem_range_toSection (𝕜 := ℂ)).2
      (hK.of_isClosed_subset s.isClosed_tsupport hs)
    rw [← LinearMap.comp_apply, hPA]
    exact h₁ s (by simpa only [ContMDiffSection.tsupport_def, BundleTest.toSection_apply] using hs)
  · rw [hP]
    refine finsum_eq_zero_of_forall_eq_zero fun i ↦ ?_
    rw [h₂ _ (hs.mono fun y hy ↦ by simp [hy]) x hx, smul_zero]

end Extension

/-! ### The decomposition -/

section Decomposition

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [SigmaCompactSpace M]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]

/-- **The properly supported part of a pseudodifferential operator.** On a σ-compact manifold, every
classical pseudodifferential operator `A` of order `m` from the compactly supported sections of `E`
to the sections of `F` is the sum of (the restriction of) a properly supported one `P`, of the same
order, and a locally smoothing operator. -/
theorem exists_mem_sub_comp_toSection_mem_testSectionSmoothingPseudodifferentialOperators
    (hA : A ∈ testSectionClassicalPseudodifferentialOperators m) :
    ∃ P ∈ sectionClassicalPseudodifferentialOperators m,
      A - P ∘ₗ BundleTest.toSection ℂ _ V E ∈ testSectionSmoothingPseudodifferentialOperators := by
  obtain ⟨ι, g, h, S, hSc, hS, hgS, hhS, -, hgh, -, hg1⟩ :=
    exists_locallyFinite_finsum_complex_eq_one 𝓘(ℝ, CoordinateSpace n) (M := M)
  have hgc (i : ι) : HasCompactSupport (g i) :=
    (hSc i).of_isClosed_subset (isClosed_tsupport _) (hgS i)
  have hhc (i : ι) : HasCompactSupport (h i) :=
    (hSc i).of_isClosed_subset (isClosed_tsupport _) (hhS i)
  -- The properly supported part is `∑ᵢ gᵢ A hᵢ`.
  set T := fun i ↦ A ∘ₗ BundleTest.cutoff V E (h i) (hhc i)
  set P := ContMDiffSection.locallyFiniteSum (fun i ↦ g i • T i)
    (ContMDiffSection.locallyFinite_smul_apply_ne_zero (hS.subset hgS) T)
  have hsupp (i s) : ((g i • T i) s).tsupport ⊆ S i :=
    (ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra _ _).trans
      (inter_subset_left.trans (hgS i))
  refine ⟨P, locallyFiniteSum_mem_sectionClassicalPseudodifferentialOperators hS hSc
    (fun i ↦ mem_testSectionClassicalPseudodifferentialOperators_iff.1 hA _ _ (hgc i) (hhc i))
    hsupp (fun i s hs ↦ ?_), ?_⟩
  · have h0 : BundleTest.cutoff V E (h i) (hhc i) s = 0 := BundleTest.ext fun y ↦ by
      by_cases hy : y ∈ S i
      · simp [hs.self_of_nhdsSet y hy]
      · simp [image_eq_zero_of_notMem_tsupport fun hy' ↦ hy (hhS i hy')]
    simp [T, h0]
  refine mem_testSectionSmoothingPseudodifferentialOperators_iff_forall_smul_comp_cutoff_mem.2
    fun f γ hf hγ ↦ ?_
  -- Compressed by `f` and `γ`, the remainder is the finite sum of the `f gᵢ A (1 - hᵢ) γ`, which
  -- have order `-∞` by pseudolocality.
  have hγc (i : ι) : HasCompactSupport ⇑((1 - h i) * γ) := hγ.mul_left
  rw [smul_sub_locallyFiniteSum_comp_toSection_comp_cutoff hS hgS hg1 hhc hf hγ hγc]
  refine Submodule.sum_mem _ fun i _ ↦
    smul_comp_cutoff_mem_sectionSmoothingPseudodifferentialOperators hA hf.mul_right (hγc i) ?_
  exact (disjoint_tsupport_iff_eventuallyEq.2 ((hgh i).mono fun y hy ↦ by simp [hy])).mono
    tsupport_mul_subset_right tsupport_mul_subset_left

/-- An operator on compactly supported sections is a classical pseudodifferential operator of order
`m` exactly when it differs from a properly supported one by a locally smoothing operator. -/
theorem mem_testSectionClassicalPseudodifferentialOperators_iff_exists_sub_comp_toSection_mem :
    A ∈ testSectionClassicalPseudodifferentialOperators m ↔
      ∃ P ∈ sectionClassicalPseudodifferentialOperators m,
        A - P ∘ₗ BundleTest.toSection ℂ _ V E ∈
          testSectionSmoothingPseudodifferentialOperators := by
  refine ⟨exists_mem_sub_comp_toSection_mem_testSectionSmoothingPseudodifferentialOperators,
    fun ⟨P, hP, hAP⟩ ↦ ?_⟩
  simpa using add_mem (mem_testSectionSmoothingPseudodifferentialOperators_iff.1 hAP m)
    (comp_toSection_mem_testSectionClassicalPseudodifferentialOperators hP)

/-- **Properly supported classical pseudodifferential operators act on all smooth sections.** A
properly supported operator on compactly supported sections which is a classical pseudodifferential
operator of order `m` is the restriction of exactly one operator of
`TauCeti.sectionClassicalPseudodifferentialOperators m`. -/
theorem IsTestSectionProperlySupported.existsUnique_mem_sectionClassicalPseudodifferentialOperators
    (hA : IsTestSectionProperlySupported A)
    (hAm : A ∈ testSectionClassicalPseudodifferentialOperators m) :
    ∃! P, P ∈ sectionClassicalPseudodifferentialOperators m ∧
      P ∘ₗ BundleTest.toSection ℂ _ V E = A := by
  obtain ⟨P, ⟨hP, rfl⟩, huniq⟩ := hA.existsUnique_comp_toSection_eq
  exact ⟨P, ⟨hP.comp_toSection_mem_iff.1 hAm, rfl⟩, fun Q hQ ↦
    huniq Q ⟨(mem_sectionClassicalPseudodifferentialOperators_iff.1 hQ.1).1, hQ.2⟩⟩

end Decomposition

/-! ### Uniqueness of the properly supported part -/

section Uniqueness

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]

/-- **The properly supported part is unique modulo order `-∞`.** If a properly supported operator
`P` and a properly supported operator `Q` both differ from `A` by locally smoothing operators, then
`P - Q` has order `-∞`. -/
theorem sub_mem_sectionSmoothingPseudodifferentialOperators_of_sub_comp_toSection_mem
    (hP : IsSectionProperlySupported P) (hQ : IsSectionProperlySupported Q)
    (hAP : A - P ∘ₗ BundleTest.toSection ℂ _ V E ∈ testSectionSmoothingPseudodifferentialOperators)
    (hAQ : A - Q ∘ₗ BundleTest.toSection ℂ _ V E ∈
      testSectionSmoothingPseudodifferentialOperators) :
    P - Q ∈ sectionSmoothingPseudodifferentialOperators := by
  refine (hP.sub hQ).comp_toSection_mem_smoothing_iff.1 ?_
  simpa [LinearMap.sub_comp] using sub_mem hAQ hAP

/-- The principal symbol of order `m` of a properly supported part of `A` does not depend on the
choice of that part, so it is an invariant of `A`. -/
theorem sectionClassicalPrincipalSymbol_eq_of_sub_comp_toSection_mem [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W] (hP : IsSectionProperlySupported P) (hQ : IsSectionProperlySupported Q)
    (hAP : A - P ∘ₗ BundleTest.toSection ℂ _ V E ∈ testSectionSmoothingPseudodifferentialOperators)
    (hAQ : A - Q ∘ₗ BundleTest.toSection ℂ _ V E ∈ testSectionSmoothingPseudodifferentialOperators)
    (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol m P x ξ = sectionClassicalPrincipalSymbol m Q x ξ :=
  sectionClassicalPrincipalSymbol_eq_of_sub_mem_sub_one
    (mem_sectionSmoothingPseudodifferentialOperators_iff.1
      (sub_mem_sectionSmoothingPseudodifferentialOperators_of_sub_comp_toSection_mem
        hP hQ hAP hAQ) (m - 1)) x ξ

end Uniqueness

end TauCeti
