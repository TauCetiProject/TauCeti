/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Subbundle
public import TauCeti.Topology.VectorBundle.Complex.Structure
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
# Complex structures on invariant subbundles

An invariant real subbundle inherits multiplication by `i` from the ambient complex structure.
Smoothness follows by taking the restriction of its map of total spaces along the smooth
inclusion of the subbundle.
-/

public noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.HasLocalContMDiffSubbundleFrames

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [VectorBundle ℝ F E] {n : ℕ∞ω} [ContMDiffVectorBundle n F E IB]
  {ι : Type*} [Fintype ι] {V : Π x, Submodule ℝ (E x)}
  (hV : HasLocalContMDiffSubbundleFrames IB n F ι V)
  (J : TauCeti.Bundle.ContinuousComplexStructure F E)
  (hJ : ContMDiff (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) n
    (fun p : TotalSpace F E ↦ TotalSpace.mk' F p.proj (J p.proj p.snd)))
  (hInv : ∀ x v, v ∈ V x → J x v ∈ V x)

private def restrictedEndomorphism (x : B) : V x →L[ℝ] V x := (J x).restrict (hInv x)

private theorem restrictedEndomorphism_coe_apply (x : B) (v : V x) :
    (restrictedEndomorphism J hInv x v : E x) = J x v :=
  ContinuousLinearMap.coe_restrict_apply (hInv x) v

include hJ in
private theorem contMDiff_restrictedEndomorphism :
    letI := subbundleTopology F (F' := ι → ℝ) V
    letI := hV.fiberBundle
    ContMDiff (IB.prod 𝓘(ℝ, ι → ℝ)) (IB.prod 𝓘(ℝ, ι → ℝ)) n
      (fun p : TotalSpace (ι → ℝ) (fun x ↦ V x) ↦
        TotalSpace.mk' (ι → ℝ) (E := fun x ↦ V x) p.proj
          (restrictedEndomorphism J hInv p.proj p.snd)) := by
  let := subbundleTopology F (F' := ι → ℝ) V
  let := hV.fiberBundle
  let := hV.vectorBundle
  have h := hJ.comp hV.contMDiff_totalSpace_inclusion
  refine (hV.contMDiff_totalSpace_mk le_rfl h
    (fun p ↦ hInv p.proj p.snd p.snd.property)).congr fun p ↦ ?_
  apply congrArg (TotalSpace.mk' (ι → ℝ) (E := fun x ↦ V x) p.proj)
  apply Subtype.ext
  exact restrictedEndomorphism_coe_apply J hInv p.proj p.snd

/-- An invariant smooth real subbundle inherits the ambient complex structure. -/
def subbundleComplexStructure :
    letI := subbundleTopology F (F' := ι → ℝ) V
    letI := hV.fiberBundle
    letI := hV.vectorBundle
    TauCeti.Bundle.ContinuousComplexStructure (ι → ℝ) (fun x ↦ V x) := by
  letI := subbundleTopology F (F' := ι → ℝ) V
  letI := hV.fiberBundle
  letI := hV.vectorBundle
  refine TauCeti.Bundle.ContinuousComplexStructure.ofContinuous (restrictedEndomorphism J hInv)
    (contMDiff_restrictedEndomorphism hV J hJ hInv).continuous ?_
  intro x v
  apply Subtype.ext
  rw [restrictedEndomorphism_coe_apply, restrictedEndomorphism_coe_apply]
  exact J.apply_apply x (v : E x)

/-- The subbundle complex structure acts by the ambient structure on underlying vectors. -/
@[simp]
theorem subbundleComplexStructure_coe_apply (x : B) (v : V x) :
    letI := subbundleTopology F (F' := ι → ℝ) V
    letI := hV.fiberBundle
    letI := hV.vectorBundle
    (hV.subbundleComplexStructure J hJ hInv x v : E x) = J x v := by
  simp only [subbundleComplexStructure,
    TauCeti.Bundle.ContinuousComplexStructure.ofContinuous_apply]
  exact restrictedEndomorphism_coe_apply J hInv x v

/-- The inherited complex structure has a smooth total-space endomorphism. -/
theorem contMDiff_totalSpace_subbundleComplexStructure :
    letI := subbundleTopology F (F' := ι → ℝ) V
    letI := hV.fiberBundle
    letI := hV.vectorBundle
    ContMDiff (IB.prod 𝓘(ℝ, ι → ℝ)) (IB.prod 𝓘(ℝ, ι → ℝ)) n
      (fun p : TotalSpace (ι → ℝ) (fun x ↦ V x) ↦
        TotalSpace.mk' (ι → ℝ) (E := fun x ↦ V x) p.proj
          (hV.subbundleComplexStructure J hJ hInv p.proj p.snd)) := by
  simpa only [subbundleComplexStructure,
    TauCeti.Bundle.ContinuousComplexStructure.ofContinuous_apply]
    using contMDiff_restrictedEndomorphism hV J hJ hInv

end TauCeti.HasLocalContMDiffSubbundleFrames
