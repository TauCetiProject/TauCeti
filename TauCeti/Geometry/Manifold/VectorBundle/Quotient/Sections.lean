/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Quotient
import Mathlib.Geometry.Manifold.PartitionOfUnity
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.Basic
public import Mathlib.Algebra.Exact.Basic

/-!
# Sections of smooth quotient bundles

The section maps induced by the inclusion of a `C^n` subbundle and the quotient map are
exact, over `ℝ` or `ℂ` and for every `n : ℕ∞ω`, so in particular for holomorphic sections. Over
`ℝ` and for `n : ℕ∞`, that is for finite or smooth classes but not real-analytic ones, the
quotient map is surjective on `C^n` sections over a finite-dimensional sigma-compact Hausdorff
smooth base, which admits smooth partitions of unity.
-/

public noncomputable section
open Set Filter Module Bundle Topology
open scoped Manifold ContDiff

namespace TauCeti.HasLocalContMDiffSubbundleFrames

section Exact

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] {n : ℕ∞ω} [ContMDiffVectorBundle n F E IB]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {V : Π x, Submodule 𝕜 (E x)}
  (hV : HasLocalContMDiffSubbundleFrames IB n F ι V)
  (hκ : Fintype.card ι + Fintype.card κ = finrank 𝕜 F)

/-- A section has zero class in the quotient bundle precisely when it comes from a section
of the subbundle. -/
theorem exact_contMDiffSection_subtype_mkQ :
    haveI : CompleteSpace 𝕜 := by let := IsRCLikeNormedField.rclike 𝕜; infer_instance
    letI := subbundleTopology F (F' := ι → 𝕜) V
    letI := hV.fiberBundle
    letI := hV.vectorBundle
    letI := (hV.quotientPrebundle hκ).totalSpaceTopology
    letI := (hV.quotientPrebundle hκ).toFiberBundle
    letI := (hV.quotientPrebundle hκ).toVectorBundle
    Function.Exact
      (ContMDiffSection.mapLinearMap (fun x ↦ (V x).subtype) hV.contMDiff_totalSpace_inclusion)
      (ContMDiffSection.mapLinearMap (fun x ↦ (V x).mkQ) (hV.contMDiff_totalSpace_mkQ hκ)) := by
  have : CompleteSpace 𝕜 := by let := IsRCLikeNormedField.rclike 𝕜; infer_instance
  let := subbundleTopology F (F' := ι → 𝕜) V
  let := hV.fiberBundle
  let := hV.vectorBundle
  let := (hV.quotientPrebundle hκ).totalSpaceTopology
  let := (hV.quotientPrebundle hκ).toFiberBundle
  let := (hV.quotientPrebundle hκ).toVectorBundle
  let i := ContMDiffSection.mapLinearMap (fun x ↦ (V x).subtype) hV.contMDiff_totalSpace_inclusion
  let q := ContMDiffSection.mapLinearMap (fun x ↦ (V x).mkQ) (hV.contMDiff_totalSpace_mkQ hκ)
  have hi (τ) (x : B) : i τ x = (τ x : E x) :=
    ContMDiffSection.mapLinearMap_apply (fun x ↦ (V x).subtype)
      hV.contMDiff_totalSpace_inclusion τ x
  have hq (σ) (x : B) : q σ x = (V x).mkQ (σ x) :=
    ContMDiffSection.mapLinearMap_apply (fun x ↦ (V x).mkQ) (hV.contMDiff_totalSpace_mkQ hκ) σ x
  -- Use the local names of the two section maps in the exactness assertion.
  change Function.Exact i q
  intro σ
  constructor
  · intro hσ
    have hm (x : B) : σ x ∈ V x := by
      apply (Submodule.Quotient.mk_eq_zero (V x)).1
      exact (hq σ x).symm.trans (DFunLike.congr_fun hσ x)
    have hd : ContMDiff IB (IB.prod 𝓘(𝕜, ι → 𝕜)) n
        (fun x ↦ TotalSpace.mk' (ι → 𝕜) (E := fun x ↦ V x) x ⟨σ x, hm x⟩) :=
      fun x ↦ hV.contMDiffAt_totalSpace_mk le_rfl σ.contMDiff.contMDiffAt hm
    refine ⟨⟨fun x ↦ ⟨σ x, hm x⟩, hd⟩, ?_⟩
    ext x
    exact hi _ x
  · rintro ⟨τ, rfl⟩
    ext x
    exact (hq (i τ) x).trans ((congrArg (V x).mkQ (hi τ x)).trans
      ((Submodule.Quotient.mk_eq_zero (V x)).2 (τ x).property))

end Exact

section Lift

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [T2Space B] [SigmaCompactSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n : ℕ∞} [ContMDiffVectorBundle n F E IB]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {V : Π x, Submodule ℝ (E x)}

/-- A section of the quotient bundle admits a global lift of the same differentiability class. -/
theorem exists_contMDiff_mk_eq
    (hV : HasLocalContMDiffSubbundleFrames IB n F ι V)
    (hκ : Fintype.card ι + Fintype.card κ = finrank ℝ F)
    {s : Π x, E x ⧸ V x}
    (hs : letI := (hV.quotientPrebundle hκ).totalSpaceTopology
      letI := (hV.quotientPrebundle hκ).toFiberBundle
      ContMDiff IB (IB.prod 𝓘(ℝ, κ → ℝ)) n
        (fun x ↦ TotalSpace.mk' (κ → ℝ) (E := fun x ↦ E x ⧸ V x) x (s x))) :
    ∃ σ : Cₛ^n⟮IB; F, E⟯, ∀ x, Submodule.Quotient.mk (σ x) = s x := by
  let := (hV.quotientPrebundle hκ).totalSpaceTopology
  let := (hV.quotientPrebundle hκ).toFiberBundle
  -- The fibrewise inverse images are convex, so local lifts glue by a smooth partition of unity.
  let t (x : B) : Set (E x) := (V x).mkQ ⁻¹' {s x}
  have ht (x : B) : Convex ℝ (t x) := (convex_singleton (s x)).linear_preimage (V x).mkQ
  refine exists_contMDiffSection_forall_mem_convex_of_local IB E t ht fun x ↦ ?_
  obtain ⟨U, hU, hx, _, σ, hσ, hq⟩ :=
    hV.exists_contMDiffOn_mk_eq hκ isOpen_univ hs.contMDiffOn (mem_univ x)
  exact ⟨U, hU.mem_nhds hx, σ, hσ, hq⟩

variable (hV : HasLocalContMDiffSubbundleFrames IB n F ι V)
  (hκ : Fintype.card ι + Fintype.card κ = finrank ℝ F)

/-- The quotient map induces a surjection on sections of the same differentiability class. -/
theorem contMDiffSection_mkQ_surjective :
    letI := (hV.quotientPrebundle hκ).totalSpaceTopology
    letI := (hV.quotientPrebundle hκ).toFiberBundle
    letI := (hV.quotientPrebundle hκ).toVectorBundle
    Function.Surjective
      (ContMDiffSection.mapLinearMap (fun x ↦ (V x).mkQ) (hV.contMDiff_totalSpace_mkQ hκ)) := by
  let := (hV.quotientPrebundle hκ).totalSpaceTopology
  let := (hV.quotientPrebundle hκ).toFiberBundle
  let := (hV.quotientPrebundle hκ).toVectorBundle
  intro s
  obtain ⟨σ, hσ⟩ := hV.exists_contMDiff_mk_eq hκ s.contMDiff
  refine ⟨σ, ?_⟩
  ext x
  exact (ContMDiffSection.mapLinearMap_apply (fun x ↦ (V x).mkQ)
    (hV.contMDiff_totalSpace_mkQ hκ) σ x).trans (hσ x)

end Lift

end TauCeti.HasLocalContMDiffSubbundleFrames
