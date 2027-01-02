/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Cutoff
import TauCeti.Geometry.Manifold.PartitionOfUnity.Complex

/-!
# Properly supported operators between bundles on bundle tests

Let `E`, `F` be complex vector bundles over a manifold `M` modelled on `ℝⁿ`. A properly supported
operator `P : Γ(E) → Γ(F)` (`TauCeti.IsSectionProperlySupported`) sends compactly supported smooth
sections of `E` to compactly supported smooth sections of `F`. So it acts on the bundle tests
`TauCeti.BundleTest`, as a complex-linear map
(`TauCeti.IsSectionProperlySupported.testLinearMap`) which is the action of `P` on the underlying
sections (`TauCeti.IsSectionProperlySupported.toSection_testLinearMap`). No order, finiteness
or σ-compactness assumption is needed; for a classical pseudodifferential operator this map is
continuous for the test topologies, which is
`TauCeti.BundleTest.sectionPseudodifferentialCLM`.

## Main declarations

* `TauCeti.IsSectionProperlySupported.testLinearMap`: the action on bundle tests of a properly
  supported operator, with `TauCeti.IsSectionProperlySupported.testLinearMap_apply`.
* `TauCeti.IsSectionProperlySupported.toSection_testLinearMap`: it is the action of the operator on
  the underlying sections, with the composed form
  `TauCeti.IsSectionProperlySupported.toSection_comp_testLinearMap`.
* `TauCeti.IsSectionProperlySupported.eq_of_comp_toSection_eq`: a properly supported operator is
  determined by its values on compactly supported sections.
* `TauCeti.testLinearMap_id`, `TauCeti.IsSectionProperlySupported.testLinearMap_add`,
  `TauCeti.IsSectionProperlySupported.testLinearMap_smul`,
  `TauCeti.IsSectionProperlySupported.testLinearMap_comp`: the action on bundle tests respects the
  identity, sums, scalar multiples and composites.
-/

public section

noncomputable section

open Bundle ContMDiffSection
open scoped ContDiff Manifold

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
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

/-- **Properly supported operators act on bundle tests.** A properly supported operator
`P : Γ(E) → Γ(F)` sends compactly supported smooth sections of `E` to compactly supported smooth
sections of `F`. This is the resulting complex-linear map; no order of `P` is assumed. -/
def IsSectionProperlySupported.testLinearMap (hP : IsSectionProperlySupported P) :
    BundleTest 𝓘(ℝ, CoordinateSpace n) V E →ₗ[ℂ] BundleTest 𝓘(ℝ, CoordinateSpace n) W F :=
  LinearMap.codRestrictOfInjective (P ∘ₗ BundleTest.toSection ℂ _ V E)
    (BundleTest.toSection ℂ _ W F) BundleTest.toSection_injective fun s ↦ by
      obtain ⟨K', hK', hPK, -⟩ := isSectionProperlySupported_iff.1 hP _
        ((BundleTest.mem_range_toSection (𝕜 := ℂ)).1 ⟨s, rfl⟩)
      exact BundleTest.mem_range_toSection.2
        (hK'.of_isClosed_subset (P _).isClosed_tsupport (hPK _ subset_rfl))

/-- The underlying section of the image of a bundle test `s` under a properly supported operator `P`
is `P` applied to the underlying section of `s`. -/
@[simp]
theorem IsSectionProperlySupported.toSection_testLinearMap (hP : IsSectionProperlySupported P)
    (s : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) :
    BundleTest.toSection ℂ _ W F (hP.testLinearMap s) = P (BundleTest.toSection ℂ _ V E s) :=
  LinearMap.codRestrictOfInjective_comp_apply ..

/-- `TauCeti.IsSectionProperlySupported.toSection_testLinearMap` for the compactly supported
sections underlying bundle tests, the form in which chart localizations take their inputs. -/
theorem IsSectionProperlySupported.val_symm_testLinearMap (hP : IsSectionProperlySupported P)
    (s : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) :
    ((BundleTest.ofCompactlySupported _ W F).symm (hP.testLinearMap s)).val =
      P ((BundleTest.ofCompactlySupported _ V E).symm s).val := by
  simpa only [BundleTest.toSection_eq_val] using hP.toSection_testLinearMap s

@[simp]
theorem IsSectionProperlySupported.testLinearMap_apply (hP : IsSectionProperlySupported P)
    (s : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) (x : M) :
    hP.testLinearMap s x = P (BundleTest.toSection ℂ _ V E s) x := by
  rw [← BundleTest.toSection_apply (𝕜 := ℂ), hP.toSection_testLinearMap]

/-- The action of a properly supported operator `P` on bundle tests is the action of `P` on the
underlying sections. -/
theorem IsSectionProperlySupported.toSection_comp_testLinearMap
    (hP : IsSectionProperlySupported P) :
    BundleTest.toSection ℂ _ W F ∘ₗ hP.testLinearMap = P ∘ₗ BundleTest.toSection ℂ _ V E :=
  LinearMap.ext hP.toSection_testLinearMap

/-- A properly supported operator between bundles is determined by its values on compactly supported
sections. -/
theorem IsSectionProperlySupported.eq_of_comp_toSection_eq [T2Space M]
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : IsSectionProperlySupported P) (hQ : IsSectionProperlySupported Q)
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

/-- The identity acts on bundle tests as the identity. -/
@[simp]
theorem testLinearMap_id :
    (isSectionProperlySupported_id (n := n) (M := M) (V := V) (E := E)).testLinearMap =
      LinearMap.id :=
  LinearMap.ext fun s ↦ BundleTest.toSection_injective (𝕜 := ℂ) (by simp)

/-- The action on bundle tests of a sum is the sum of the actions. -/
theorem IsSectionProperlySupported.testLinearMap_add {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : IsSectionProperlySupported P) (hQ : IsSectionProperlySupported Q) :
    (hP.add hQ).testLinearMap = hP.testLinearMap + hQ.testLinearMap :=
  LinearMap.ext fun s ↦ BundleTest.toSection_injective (𝕜 := ℂ) (by simp)

/-- The action on bundle tests of a scalar multiple is the scalar multiple of the action. -/
theorem IsSectionProperlySupported.testLinearMap_smul (hP : IsSectionProperlySupported P) (c : ℂ) :
    (hP.smul c).testLinearMap = c • hP.testLinearMap :=
  LinearMap.ext fun s ↦ BundleTest.toSection_injective (𝕜 := ℂ) (by simp)

/-- The action on bundle tests of a composite is the composite of the actions. -/
theorem IsSectionProperlySupported.testLinearMap_comp {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℂ U] {G : M → Type*} [TopologicalSpace (TotalSpace U G)]
    [∀ x, AddCommGroup (G x)] [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)]
    [∀ x, TopologicalSpace (G x)] [FiberBundle U G] [VectorBundle ℝ U G] [VectorBundle ℂ U G]
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
    (hR : IsSectionProperlySupported R) (hP : IsSectionProperlySupported P) :
    (hR.comp hP).testLinearMap = hR.testLinearMap ∘ₗ hP.testLinearMap :=
  LinearMap.ext fun s ↦ BundleTest.toSection_injective (𝕜 := ℂ) (by simp)

end TauCeti
