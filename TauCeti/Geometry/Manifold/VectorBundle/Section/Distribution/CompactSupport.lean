/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Cutoff
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.Support

/-!
# Compactly supported functionals on bundle tests

Let `V → M` be a smooth real vector bundle over a manifold. The continuous linear maps `T` from its
bundle tests `TauCeti.BundleTest I F V` to a topological vector space `Z` (functionals when
`Z = ℝ`) whose support `TauCeti.BundleTest.dsupport` is compact form a submodule
`TauCeti.BundleTest.compactlySupportedDual`. Applied to the dual-density tests of
a bundle, this is the space `TauCeti.BundleDistribution.compactlySupported` of its compactly
supported distributional sections, which contains the distributional sections of the compactly
supported locally integrable sections
(`TauCeti.BundleDistribution.ofSection_mem_compactlySupported`).

A compactly supported functional `T` can be evaluated on every smooth section `s` of `V`, compactly
supported or not, as `T (g s)` for a compactly supported smooth function `g` equal to `1` near the
support of `T`. Such a `g` exists over a Hausdorff manifold with finite-dimensional model
(`IsCompact.exists_contMDiffMap_one_nhds_hasCompactSupport`), and the value does not depend on it
(`TauCeti.BundleTest.map_cutoff_eq_map_cutoff`). Multiplication by such a `g` is also a continuous
linear map from all functionals to the compactly supported ones
(`TauCeti.BundleTest.cutoffDualCLM`), which fixes `T`
(`TauCeti.BundleTest.cutoffDualCLM_coe_eq_self`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §2.3 (distributions with compact support) and §6.3.
-/

public section

noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold Topology CompactConvergenceCLM

namespace TauCeti

section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

namespace BundleTest

variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
  [ContinuousConstSMul ℝ Z]

variable (I F V Z) in
/-- The **compactly supported** continuous linear maps from the bundle tests to `Z` (functionals
when `Z = ℝ`), those whose support `TauCeti.BundleTest.dsupport` is compact, as a submodule of all
of them. -/
def compactlySupportedDual : Submodule ℝ (BundleTest I F V →L_c[ℝ] Z) where
  carrier := {T | IsCompact (dsupport T)}
  -- The coercions to functions of `0`, `S + T` and `c • T` are the pointwise operations.
  zero_mem' := by
    rw [mem_ofPred_eq]
    exact (congrArg IsCompact
      (dsupport_zero (I := I) (F := F) (V := V) (W := Z))).mpr isCompact_empty
  add_mem' {S T} hS hT :=
    (hS.union hT).of_isClosed_subset (isClosed_dsupport _) (dsupport_add_subset S T)
  smul_mem' c T hT := hT.of_isClosed_subset (isClosed_dsupport _) (dsupport_smul_subset c T)

@[simp]
theorem mem_compactlySupportedDual {T : BundleTest I F V →L_c[ℝ] Z} :
    T ∈ compactlySupportedDual I F V Z ↔ IsCompact (dsupport T) :=
  Iff.rfl

/-- **Cutting off a functional.** Multiplication by a compactly supported smooth function `g`, as a
continuous linear map from all functionals on the bundle tests to the compactly supported ones.
Without the restriction on the values this is `TauCeti.BundleTest.smulLeftDualCLM g`. -/
def cutoffDualCLM (g : C^∞⟮I, M; ℝ⟯) (hg : HasCompactSupport g) :
    (BundleTest I F V →L_c[ℝ] Z) →L[ℝ] compactlySupportedDual I F V Z :=
  (smulLeftDualCLM g).codRestrict _ fun T ↦
    mem_compactlySupportedDual.2 (isCompact_dsupport_smulLeftDualCLM g T hg)

@[simp]
theorem coe_cutoffDualCLM {g : C^∞⟮I, M; ℝ⟯} (hg : HasCompactSupport g)
    (T : BundleTest I F V →L_c[ℝ] Z) :
    (cutoffDualCLM g hg T : BundleTest I F V →L_c[ℝ] Z) = smulLeftDualCLM g T :=
  (rfl)

/-- The product of a functional with `g` is supported in the closed support of `g`. -/
theorem dsupport_cutoffDualCLM_subset {g : C^∞⟮I, M; ℝ⟯} (hg : HasCompactSupport g)
    (T : BundleTest I F V →L_c[ℝ] Z) :
    dsupport (cutoffDualCLM g hg T : BundleTest I F V →L_c[ℝ] Z) ⊆ _root_.tsupport g := by
  rw [coe_cutoffDualCLM]
  exact (dsupport_smulLeftDualCLM_subset g T).trans inter_subset_right

variable [FiniteDimensional ℝ E] [T2Space M]

omit [IsTopologicalAddGroup Z] [ContinuousConstSMul ℝ Z] in
/-- **The value `T (g s)` does not depend on the cutoff.** If the compactly supported smooth
functions `g` and `g'` are both equal to `1` near the support of `T`, then `T (g s) = T (g' s)` for
every smooth section `s`, compactly supported or not. -/
theorem map_cutoff_eq_map_cutoff (T : BundleTest I F V →L_c[ℝ] Z)
    {g g' : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯} (hg : HasCompactSupport g) (hg' : HasCompactSupport g')
    (h : ∀ᶠ x in 𝓝ˢ (dsupport T), g x = 1) (h' : ∀ᶠ x in 𝓝ˢ (dsupport T), g' x = 1)
    (s : Cₛ^∞⟮I; F, V⟯) : T (cutoff F V g hg s) = T (cutoff F V g' hg' s) :=
  map_eq_map_of_eventuallyEq T <| by
    filter_upwards [h, h'] with x hx hx'
    simp [hx, hx']

/-- Cutting off a compactly supported functional by a function equal to `1` near its support does
nothing. -/
theorem cutoffDualCLM_coe_eq_self {g : C^∞⟮I, M; ℝ⟯} (hg : HasCompactSupport g)
    {T : compactlySupportedDual I F V Z} (hg1 : ∀ᶠ x in 𝓝ˢ (dsupport T.val), g x = 1) :
    cutoffDualCLM g hg T.val = T := by
  refine Subtype.ext (DFunLike.ext _ _ fun s ↦ ?_)
  rw [coe_cutoffDualCLM, smulLeftDualCLM_apply]
  refine map_eq_map_of_eventuallyEq T.val ?_
  filter_upwards [hg1] with x hx
  simp [hx]

end BundleTest

end

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

variable (I M F V) in
/-- The **compactly supported distributional sections** of `V`: the compactly supported functionals
on its dual-density tests (`TauCeti.BundleTest.compactlySupportedDual`). -/
abbrev BundleDistribution.compactlySupported : Submodule ℝ (BundleDistribution I M F V) :=
  BundleTest.compactlySupportedDual I (F →L[ℝ] ℝ) (fun x ↦ V x →L[ℝ] DensityBundle I M x) ℝ

/-- The distributional section of a section with compact support has compact support. -/
theorem BundleDistribution.ofSection_mem_compactlySupported [MeasurableSpace E] [BorelSpace E]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] {u : (x : M) → V x}
    (hu : IsCompact (closure {x | u x ≠ 0})) : ofSection I F u ∈ compactlySupported I M F V :=
  hu.of_isClosed_subset (BundleTest.isClosed_dsupport _) (dsupport_ofSection_subset_tsupport u)

/-- Cutting off the distributional section of a smooth section `u` by `g` gives the distributional
section of the bundle test `g u`. -/
theorem BundleDistribution.cutoffDualCLM_ofSection [MeasurableSpace E] [BorelSpace E]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] {g : C^∞⟮I, M; ℝ⟯}
    (hg : HasCompactSupport g) (u : Cₛ^∞⟮I; F, V⟯) :
    BundleTest.cutoffDualCLM g hg (ofSection I F (⇑u)) =
      ⟨ofSection I F (⇑(BundleTest.cutoff F V g hg u)),
        ofSection_mem_compactlySupported (BundleTest.cutoff F V g hg u).isCompact_tsupport⟩ := by
  refine Subtype.ext ?_
  rw [BundleTest.coe_cutoffDualCLM, smulLeftDualCLM_ofSection]
  exact congrArg (ofSection I F) (funext fun x ↦ by simp)

end TauCeti
