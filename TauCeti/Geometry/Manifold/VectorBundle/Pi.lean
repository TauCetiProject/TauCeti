/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import TauCeti.Topology.VectorBundle.Pi
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-!
# Smooth direct sums of finitely many vector bundles

For finitely many vector bundles `E i` over a manifold `B`, with model fibres `F i`, the direct sum
`fun b ↦ ∀ i, E i b` (`VectorBundle.pi`) is a `C^n` vector bundle when every `E i` is
(`ContMDiffVectorBundle.pi`), since its coordinate changes act componentwise by those of the
summands (`Bundle.Trivialization.coordChangeL_pi`). A map into its total space is `C^n` exactly when
each component is, with the same base projection (`Bundle.contMDiffWithinAt_totalSpace_pi_iff`). For
two summands these are Mathlib's `Bundle.Prod.contMDiffVectorBundle` and Tau Ceti's
`Bundle.contMDiffWithinAt_totalSpace_prod_iff` (`TauCeti.Geometry.Manifold.VectorBundle.Prod`).
-/

public section

open Bundle
open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] {ι : Type*} [Fintype ι]
  {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]
  {E : ι → B → Type*} [∀ i, TopologicalSpace (TotalSpace (F i) (E i))]
  [∀ i b, TopologicalSpace (E i b)] {n : ℕ∞ω}

section Maps

variable [∀ i b, Zero (E i b)] [∀ i, FiberBundle (F i) (E i)]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners 𝕜 EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- A map into the total space of a finite direct sum of bundles is `C^n` within a set at a point
exactly when its base projection and each of its components are. The base projection is listed
separately because the family of summands may be empty. -/
theorem Bundle.contMDiffWithinAt_totalSpace_pi_iff
    {f : M → TotalSpace (∀ i, F i) (fun b ↦ ∀ i, E i b)} {s : Set M} {x : M} :
    ContMDiffWithinAt J (I.prod 𝓘(𝕜, ∀ i, F i)) n f s x ↔
      ContMDiffWithinAt J I n (fun y ↦ (f y).proj) s x ∧
      ∀ i, ContMDiffWithinAt J (I.prod 𝓘(𝕜, F i)) n
        (fun y ↦ (⟨(f y).proj, (f y).snd i⟩ : TotalSpace (F i) (E i))) s x := by
  simp only [Bundle.contMDiffWithinAt_totalSpace_iff, FiberBundle.pi_trivializationAt',
    contMDiffWithinAt_pi_module_iff, Bundle.Trivialization.pi_apply]
  exact ⟨fun ⟨hb, h⟩ ↦ ⟨hb, fun i ↦ ⟨hb, h i⟩⟩, fun ⟨hb, h⟩ ↦ ⟨hb, fun i ↦ (h i).2⟩⟩

/-- A section of a finite direct sum of bundles is `C^n` at a point exactly when each of its
components is. -/
theorem Bundle.contMDiffAt_section_pi_iff {σ : Π b, ∀ i, E i b} {x : B} :
    ContMDiffAt I (I.prod 𝓘(𝕜, ∀ i, F i)) n
        (fun y ↦ TotalSpace.mk' (∀ i, F i) (E := fun b ↦ ∀ i, E i b) y (σ y)) x ↔
      ∀ i, ContMDiffAt I (I.prod 𝓘(𝕜, F i)) n (fun y ↦ TotalSpace.mk' (F i) y (σ y i)) x := by
  simp only [← contMDiffWithinAt_univ]
  exact Bundle.contMDiffWithinAt_totalSpace_pi_iff.trans
    (and_iff_right contMDiffWithinAt_id)

end Maps

/-- **The direct sum of finitely many `C^n` vector bundles is a `C^n` vector bundle.** -/
instance ContMDiffVectorBundle.pi [∀ i b, AddCommMonoid (E i b)] [∀ i b, Module 𝕜 (E i b)]
    [∀ i, FiberBundle (F i) (E i)] [∀ i, VectorBundle 𝕜 (F i) (E i)]
    [∀ i, ContMDiffVectorBundle n (F i) (E i) I] :
    ContMDiffVectorBundle n (∀ i, F i) (fun b ↦ ∀ i, E i b) I where
  contMDiffOn_coordChangeL := by
    rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
    classical
    refine (contMDiffOn_finsetSum fun i _ ↦ contMDiffOn_const.clm_comp
      (((contMDiffOn_coordChangeL (n := n) (IB := I) (e i) (e' i)).mono
        fun b (hb : b ∈ (Trivialization.pi e).baseSet ∩ (Trivialization.pi e').baseSet) ↦
        ⟨(Trivialization.mem_pi_baseSet e).1 hb.1 i,
          (Trivialization.mem_pi_baseSet e').1 hb.2 i⟩).clm_comp contMDiffOn_const)).congr
      fun b hb ↦ Trivialization.coordChangeL_pi 𝕜 e e' hb
