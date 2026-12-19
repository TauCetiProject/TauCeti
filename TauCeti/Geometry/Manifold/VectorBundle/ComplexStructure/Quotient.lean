/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Quotient
public import TauCeti.Topology.VectorBundle.Complex.Structure
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Almost complex structures on quotient bundles

A smooth fibrewise complex structure preserving a smooth real subbundle
descends to the quotient. The quotient projection intertwines the
two complex structures, independently of the choice of a local lift.
-/

public noncomputable section

open Bundle ContinuousLinearMap Module TauCeti.Bundle
open scoped ContDiff Manifold

namespace TauCeti.HasLocalContMDiffSubbundleFrames

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [VectorBundle ℝ F E] {n : ℕ∞ω} [ContMDiffVectorBundle n F E IB]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {V : Π x, Submodule ℝ (E x)}

private def quotientEndomorphism (J : ContinuousComplexStructure F E)
    (hJV : ∀ x, V x ≤ (V x).comap (J x).toLinearMap) (x : B) :
    E x ⧸ V x →L[ℝ] E x ⧸ V x :=
  (V x).liftQL ((V x).mkQL ∘L J x) fun _ hv ↦
    (Submodule.Quotient.mk_eq_zero _).2 (hJV x hv)

omit [FiniteDimensional ℝ F] in
private theorem quotientEndomorphism_mk (J : ContinuousComplexStructure F E)
    (hJV : ∀ x, V x ≤ (V x).comap (J x).toLinearMap) (x : B) (v : E x) :
    quotientEndomorphism J hJV x (Submodule.Quotient.mk v) = Submodule.Quotient.mk (J x v) := rfl

variable (hV : HasLocalContMDiffSubbundleFrames IB n F ι V)
  (hκ : Fintype.card ι + Fintype.card κ = finrank ℝ F)
  (J : ContinuousComplexStructure F E)
  (hJ : ContMDiff (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) n
    (fun p : TotalSpace F E ↦ TotalSpace.mk' F p.proj (J p.proj p.snd)))
  (hJV : ∀ x, V x ≤ (V x).comap (J x).toLinearMap)

include hJ in
private theorem contMDiff_quotientEndomorphism :
    letI := (hV.quotientPrebundle hκ).totalSpaceTopology
    letI := (hV.quotientPrebundle hκ).toFiberBundle
    ContMDiff (IB.prod 𝓘(ℝ, κ → ℝ)) (IB.prod 𝓘(ℝ, κ → ℝ)) n
      (fun p : TotalSpace (κ → ℝ) (fun x ↦ E x ⧸ V x) ↦
        TotalSpace.mk' (κ → ℝ) (E := fun x ↦ E x ⧸ V x) p.proj
          (quotientEndomorphism J hJV p.proj p.snd)) := by
  let := (hV.quotientPrebundle hκ).totalSpaceTopology
  let := (hV.quotientPrebundle hκ).toFiberBundle
  have h := hV.contMDiff_totalSpace_mapQ hκ hV hκ (f := id) (fun x ↦ (J x).toLinearMap) hJV hJ
  refine h.congr fun p ↦ ?_
  obtain ⟨v, hv⟩ := (V p.proj).mkQ_surjective p.snd
  have hs : Submodule.Quotient.mk v = p.snd := hv
  simp only [id_eq, ← hs, quotientEndomorphism_mk, Submodule.mapQ_apply,
    ContinuousLinearMap.coe_coe]

/-- The complex structure induced on the quotient by a smooth invariant subbundle. -/
def quotientComplexStructure :
    letI := (hV.quotientPrebundle hκ).totalSpaceTopology
    letI := (hV.quotientPrebundle hκ).toFiberBundle
    letI := (hV.quotientPrebundle hκ).toVectorBundle
    ContinuousComplexStructure (κ → ℝ) (fun x ↦ E x ⧸ V x) := by
  letI := (hV.quotientPrebundle hκ).totalSpaceTopology
  letI := (hV.quotientPrebundle hκ).toFiberBundle
  letI := (hV.quotientPrebundle hκ).toVectorBundle
  refine ContinuousComplexStructure.ofContinuous (quotientEndomorphism J hJV)
    (contMDiff_quotientEndomorphism hV hκ J hJ hJV).continuous ?_
  intro x q
  obtain ⟨v, rfl⟩ := (V x).mkQ_surjective q
  simp only [Submodule.mkQ_apply, quotientEndomorphism_mk, J.apply_apply, Submodule.Quotient.mk_neg]

/-- The quotient projection is complex linear for the induced structure, as an equality
on quotient classes. -/
@[simp]
theorem quotientComplexStructure_mk (x : B) (v : E x) :
    letI := (hV.quotientPrebundle hκ).totalSpaceTopology
    letI := (hV.quotientPrebundle hκ).toFiberBundle
    letI := (hV.quotientPrebundle hκ).toVectorBundle
    hV.quotientComplexStructure hκ J hJ hJV x (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (J x v) := by
  simp only [quotientComplexStructure, ContinuousComplexStructure.ofContinuous_apply,
    quotientEndomorphism_mk]

/-- The quotient complex structure is smooth on the total space of the quotient bundle. -/
theorem contMDiff_totalSpace_quotientComplexStructure :
    letI := (hV.quotientPrebundle hκ).totalSpaceTopology
    letI := (hV.quotientPrebundle hκ).toFiberBundle
    letI := (hV.quotientPrebundle hκ).toVectorBundle
    ContMDiff (IB.prod 𝓘(ℝ, κ → ℝ)) (IB.prod 𝓘(ℝ, κ → ℝ)) n
      (fun p : TotalSpace (κ → ℝ) (fun x ↦ E x ⧸ V x) ↦
        TotalSpace.mk' (κ → ℝ) (E := fun x ↦ E x ⧸ V x) p.proj
          (hV.quotientComplexStructure hκ J hJ hJV p.proj p.snd)) := by
  simpa only [quotientComplexStructure, ContinuousComplexStructure.ofContinuous_apply] using
    contMDiff_quotientEndomorphism hV hκ J hJ hJV

end TauCeti.HasLocalContMDiffSubbundleFrames
