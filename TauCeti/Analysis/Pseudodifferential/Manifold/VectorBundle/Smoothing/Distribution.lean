/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.DensityTranspose
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Smoothing
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.ContMDiffSection
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Topology
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.WaveFrontSet.BundleDistribution
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Barrelled
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.ClosedGraph

/-!
# Properly supported smoothing operators on distributional sections

Let `M` be a σ-compact manifold modelled on `ℝⁿ`, `n ≠ 0`, and let `E`, `F` be smooth complex vector
bundles over `M` with finite-dimensional model fibres. A properly supported smoothing operator
`P : Γ(E) → Γ(F)`, an operator of order `-∞`, acts on all distributional sections `T` of `E`, and
`P T` is the distributional section of a smooth section of `F`. This file packages this action as a
map with values in the smooth sections (`TauCeti.sectionSmoothingExtension`) and proves that it is
continuous for the `C^∞` topology (`TauCeti.continuous_sectionSmoothingExtension`).

## Main results

* `TauCeti.sectionSmoothingExtension`: the map `T ↦ P T`, characterized by
  `TauCeti.ofSection_sectionSmoothingExtension` and `TauCeti.sectionSmoothingExtension_eq_iff`.
* `TauCeti.sectionSmoothingExtension_ofSection`: it extends `P`.
* `TauCeti.integralDensity_sectionSmoothingExtension`: `∫ φ (P T) = T (Pᵗ φ)` for the dual-density
  tests `φ`.
* `TauCeti.sectionSmoothingExtension_add`, `TauCeti.sectionSmoothingExtension_sub`,
  `TauCeti.sectionSmoothingExtension_neg` and `TauCeti.sectionSmoothingExtension_smul`: it is
  linear in `P`.
* `TauCeti.sectionSmoothingExtension_comp_left` and `TauCeti.sectionSmoothingExtension_comp_right`:
  composition with properly supported classical pseudodifferential operators.
* `TauCeti.continuous_sectionSmoothingExtension`: `T ↦ P T` is continuous from the distributional
  sections to the smooth sections with the `C^∞` topology. The proof uses the closed graph theorem
  (`ContMDiffSection.continuous_of_forall_continuous_ofSection_apply`) on the barrelled space of
  distributional sections (`TauCeti.BundleTest.instBarrelledSpaceDual`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §5.2 (operators with smooth kernels are those which extend continuously from
  compactly supported distributions to smooth functions).
-/

public section

open Bundle Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CoordinateSpace n) M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [∀ x, IsTopologicalAddGroup (F x)]
  [∀ x, ContinuousSMul ℝ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

variable (P) in
/-- **The extension of a properly supported smoothing operator** `P : Γ(E) → Γ(F)` to all
distributional sections `T` of `E`, with values in the smooth sections of `F`. The smooth section
`P T` is the one whose distributional section is the image of `T` under the action
`ContinuousLinearMap.extendBundleDistributionCLM` of `P` on distributional sections
(`TauCeti.ofSection_sectionSmoothingExtension`). The map is real linear, since distributional
sections are real functionals. -/
noncomputable def sectionSmoothingExtension
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators) :
    BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E →ₗ[ℝ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ :=
  have : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  have hP0 : P ∈ sectionClassicalPseudodifferentialOperators 0 :=
    sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators 0 hP
  LinearMap.codRestrictOfInjective
    (BundleTest.sectionPseudodifferentialCLM P hP0).extendBundleDistributionCLM.toLinearMap
    (BundleDistribution.ofContMDiffSection _ W F) BundleDistribution.ofContMDiffSection_injective
    fun T ↦ BundleDistribution.mem_range_ofContMDiffSection_iff.2 <|
      BundleTest.singularSupport_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq_empty
        hP0 hP T

/-- The distributional section of the smooth section `P T` is the image of `T` under the action of
`P` on distributional sections, where `P` is regarded as an operator of any order `m`. -/
theorem ofSection_sectionSmoothingExtension {m : ℝ}
    (hPm : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators)
    (T : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) W (⇑(sectionSmoothingExtension P hP T)) =
      (BundleTest.sectionPseudodifferentialCLM P hPm).extendBundleDistributionCLM T := by
  have : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  -- The action of `P` on bundle tests does not depend on the order.
  have h : BundleTest.sectionPseudodifferentialCLM P hPm =
      BundleTest.sectionPseudodifferentialCLM P
        (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
          0 hP) :=
    ContinuousLinearMap.ext fun s ↦ by
      simp only [BundleTest.sectionPseudodifferentialCLM_eq_testLinearMap]
  rw [← BundleDistribution.ofContMDiffSection_apply, h]
  exact LinearMap.codRestrictOfInjective_comp_apply ..

/-- The smooth section `P T` is the only one whose distributional section is the image of `T` under
the action of `P`. -/
theorem sectionSmoothingExtension_eq_iff {m : ℝ}
    (hPm : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators)
    {T : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E}
    {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} :
    sectionSmoothingExtension P hP T = u ↔
      (BundleTest.sectionPseudodifferentialCLM P hPm).extendBundleDistributionCLM T =
        BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) W (⇑u) := by
  have : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  rw [← BundleDistribution.ofContMDiffSection_injective.eq_iff,
    BundleDistribution.ofContMDiffSection_apply, BundleDistribution.ofContMDiffSection_apply,
    ofSection_sectionSmoothingExtension hPm]

/-- **Agreement on smooth inputs.** The extension of a properly supported smoothing operator `P` to
distributional sections sends the distributional section of a smooth section `u` to `P u`. -/
@[simp]
theorem sectionSmoothingExtension_ofSection
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionSmoothingExtension P hP (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) V (⇑u)) =
      P u :=
  (sectionSmoothingExtension_eq_iff
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
      0 hP) hP).2
    (BundleTest.extendBundleDistributionCLM_sectionPseudodifferentialCLM_ofSection _ u)

/-- **The pairings of `P T` with the dual-density tests**: `∫ φ (P T) = T (Pᵗ φ)`, where `Pᵗ` is the
density transpose of `P`, regarded as an operator of any order `m`. -/
theorem integralDensity_sectionSmoothingExtension {m : ℝ}
    (hPm : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators)
    (T : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E)
    (φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F) :
    integralDensity (fun x ↦ φ x (sectionSmoothingExtension P hP T x)) =
      T ((BundleTest.sectionPseudodifferentialCLM P hPm).densityTranspose φ) := by
  have : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  rw [← ContinuousLinearMap.extendBundleDistributionCLM_apply,
    ← ofSection_sectionSmoothingExtension hPm hP]
  exact (BundleDistribution.ofSection_apply ((sectionSmoothingExtension P hP
    T).contMDiff.continuous.locallyIntegrableSection 𝓘(ℝ, CoordinateSpace n)) φ).symm

/-- **The extension of a sum** of properly supported smoothing operators is the sum of their
extensions. -/
theorem sectionSmoothingExtension_add
    {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators)
    (hP' : P' ∈ sectionSmoothingPseudodifferentialOperators) :
    sectionSmoothingExtension (P + P') (add_mem hP hP') =
      sectionSmoothingExtension P hP + sectionSmoothingExtension P' hP' := by
  have : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  have hP0 :=
    sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators 0 hP
  have hP0' :=
    sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators 0 hP'
  refine LinearMap.ext fun T ↦ (sectionSmoothingExtension_eq_iff (add_mem hP0 hP0') _).2 ?_
  rw [BundleTest.extendBundleDistributionCLM_sectionPseudodifferentialCLM_add hP0 hP0',
    add_apply, LinearMap.add_apply,
    ← BundleDistribution.ofContMDiffSection_apply, map_add,
    BundleDistribution.ofContMDiffSection_apply, BundleDistribution.ofContMDiffSection_apply,
    ofSection_sectionSmoothingExtension hP0, ofSection_sectionSmoothingExtension hP0']

section Comp

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
  {G : M → Type*} [TopologicalSpace (TotalSpace X G)] [∀ x, AddCommGroup (G x)]
  [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, IsScalarTower ℝ ℂ (G x)]
  [∀ x, TopologicalSpace (G x)] [∀ x, IsTopologicalAddGroup (G x)]
  [∀ x, ContinuousSMul ℝ (G x)] [FiberBundle X G] [VectorBundle ℝ X G] [VectorBundle ℂ X G]
  [ContMDiffVectorBundle ∞ X G 𝓘(ℝ, CoordinateSpace n)] {m : ℝ}

/-- **Composition with a properly supported operator on the left**: `(Q ∘ P) T = Q (P T)` as smooth
sections, for `P : Γ(E) → Γ(F)` properly supported smoothing and `Q : Γ(F) → Γ(G)` a properly
supported classical pseudodifferential operator. -/
theorem sectionSmoothingExtension_comp_left
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); X, G⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators)
    (T : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    sectionSmoothingExtension (Q ∘ₗ P)
        (comp_mem_sectionSmoothingPseudodifferentialOperators_of_right hQ hP) T =
      Q (sectionSmoothingExtension P hP T) := by
  have hP0 :=
    sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators 0 hP
  rw [sectionSmoothingExtension_eq_iff
      (comp_mem_sectionClassicalPseudodifferentialOperators hQ hP0),
    BundleTest.extendBundleDistributionCLM_sectionPseudodifferentialCLM_comp hQ hP0,
    ContinuousLinearMap.comp_apply, ← ofSection_sectionSmoothingExtension hP0 hP,
    BundleTest.extendBundleDistributionCLM_sectionPseudodifferentialCLM_ofSection]

/-- **Composition with a properly supported operator on the right**: `(P ∘ R) T = P (R T)` as smooth
sections, for `P : Γ(E) → Γ(F)` properly supported smoothing and `R : Γ(G) → Γ(E)` a properly
supported classical pseudodifferential operator, acting on the distributional section `T` of `G` by
`ContinuousLinearMap.extendBundleDistributionCLM`. -/
theorem sectionSmoothingExtension_comp_right
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); X, G⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators)
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m)
    (T : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M X G) :
    sectionSmoothingExtension (P ∘ₗ R)
        (comp_mem_sectionSmoothingPseudodifferentialOperators_of_left hP hR) T =
      sectionSmoothingExtension P hP
        ((BundleTest.sectionPseudodifferentialCLM R hR).extendBundleDistributionCLM T) := by
  have hP0 :=
    sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators 0 hP
  rw [sectionSmoothingExtension_eq_iff
      (comp_mem_sectionClassicalPseudodifferentialOperators hP0 hR),
    BundleTest.extendBundleDistributionCLM_sectionPseudodifferentialCLM_comp hP0 hR,
    ContinuousLinearMap.comp_apply, ofSection_sectionSmoothingExtension hP0 hP]

end Comp

/-- **The extension of a complex multiple** of a properly supported smoothing operator:
`(c P) T = c (P T)`. -/
theorem sectionSmoothingExtension_smul (c : ℂ)
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators) :
    sectionSmoothingExtension (c • P) (Submodule.smul_mem _ c hP) =
      c • sectionSmoothingExtension P hP := by
  -- Multiplication by `c` is a properly supported operator of order `0`.
  refine LinearMap.ext fun T ↦ ?_
  simpa only [LinearMap.smul_comp, LinearMap.id_comp, LinearMap.smul_apply, LinearMap.id_apply]
    using sectionSmoothingExtension_comp_left
      (Submodule.smul_mem _ c id_mem_sectionClassicalPseudodifferentialOperators) hP T

/-- **The extension of the negative** of a properly supported smoothing operator is the negative of
its extension. -/
theorem sectionSmoothingExtension_neg (hP : P ∈ sectionSmoothingPseudodifferentialOperators) :
    sectionSmoothingExtension (-P) (neg_mem hP) = -sectionSmoothingExtension P hP := by
  simpa only [neg_one_smul] using sectionSmoothingExtension_smul (-1) hP

/-- **The extension of a difference** of properly supported smoothing operators is the difference
of their extensions. -/
theorem sectionSmoothingExtension_sub
    {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators)
    (hP' : P' ∈ sectionSmoothingPseudodifferentialOperators) :
    sectionSmoothingExtension (P - P') (sub_mem hP hP') =
      sectionSmoothingExtension P hP - sectionSmoothingExtension P' hP' := by
  simp_rw [sub_eq_add_neg, ← sectionSmoothingExtension_neg hP',
    ← sectionSmoothingExtension_add hP (neg_mem hP')]

/-- **Properly supported smoothing operators are continuous from distributional sections to smooth
sections.** If `P : Γ(E) → Γ(F)` is a properly supported smoothing operator, then `T ↦ P T` is
continuous from the distributional sections of `E` to the smooth sections of `F` with the `C^∞`
topology of any covering family of frames. -/
theorem continuous_sectionSmoothingExtension {ι : Type*} (e : ι → Trivialization W (π W F))
    [∀ i, MemTrivializationAtlas (e i)] (U : ι → Opens M)
    (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet) (hcover : ∀ x, ∃ i, x ∈ U i)
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators) :
    letI := ContMDiffSection.frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e U hU
    Continuous (sectionSmoothingExtension P hP) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  have : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  refine ContMDiffSection.continuous_of_forall_continuous_ofSection_apply e U hU hcover _
    fun φ ↦ ?_
  simp_rw [ofSection_sectionSmoothingExtension
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
      0 hP) hP]
  exact (ContinuousEvalConst.continuous_eval_const φ).comp (ContinuousLinearMap.continuous _)

end TauCeti
