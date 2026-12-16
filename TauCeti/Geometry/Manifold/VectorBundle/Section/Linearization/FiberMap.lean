/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Linearization of a section under a fibre map

At a zero of the original section, linearization commutes with a continuous family of fibrewise
linear maps over possibly different bases. The variation of the fibre map contributes no term.
-/

public noncomputable section

open Bundle Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {X Y Z M N P F G : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace M] [ChartedSpace X M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace N] [ChartedSpace Y N]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [TopologicalSpace P] [ChartedSpace Z P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {W : N → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W]

/-- At a zero, the linearization of a section transformed by a continuous family of
fibrewise linear maps is the original linearization followed by the fibre map at that
point. The two bundles can be over different bases. Continuity refers to the actual map
on the pullback total space and is needed only over `z`. -/
theorem sectionLinearization_fiberMap_of_eq_zero (b : C(P, M)) (c : C(P, N))
    (A : ∀ x, E (b x) →L[ℝ] W (c x))
    {z : P} (hA : ∀ v : E (b z), ContMDiffAt (𝓘(ℝ, Z).prod 𝓘(ℝ, F)) (𝓘(ℝ, Y).prod 𝓘(ℝ, G)) 0
      (fun p : TotalSpace F (b *ᵖ E) ↦ TotalSpace.mk' G (c p.proj) (A p.proj p.snd)) ⟨z, v⟩)
    {s : ∀ x, E (b x)} {t : ∀ x, W (c x)} (h : ∀ x, A x (s x) = t x)
    (hs : MDifferentiableAt 𝓘(ℝ, Z) (𝓘(ℝ, X).prod 𝓘(ℝ, F))
      (fun x ↦ TotalSpace.mk' F (b x) (s x)) z)
    (hz : s z = 0) :
    sectionLinearization (F := G) 𝓘(ℝ, Z) c t z =
      (A z).comp (sectionLinearization (F := F) 𝓘(ℝ, Z) b s z) := by
  let e := trivializationAt F E (b z)
  let e' := trivializationAt G W (c z)
  let u : P → F := fun x ↦ (e ⟨b x, s x⟩).2
  let v : P → G := fun x ↦ (e' ⟨c x, t x⟩).2
  let L : P → F →L[ℝ] G := fun x ↦
    ContinuousLinearMap.inCoordinates F E G W (b z) (b x) (c z) (c x) (A x)
  have he : b z ∈ e.baseSet := mem_baseSet_trivializationAt F E (b z)
  have he' : c z ∈ e'.baseSet := mem_baseSet_trivializationAt G W (c z)
  let : ∀ y, IsTopologicalAddGroup (W y) := VectorBundle.isTopologicalAddGroup ℝ G W
  let : ∀ y, ContinuousSMul ℝ (W y) := VectorBundle.continuousSMul ℝ G W
  have hL : ContinuousAt L z := by
    have hc : ContMDiff 𝓘(ℝ, Z) 𝓘(ℝ, Y) 0 c := contMDiff_zero_iff.mpr c.continuous
    exact (Bundle.Pullback.contMDiffAt_inCoordinates_of_contMDiffAt b c (hc z) A
      hA).continuousAt
  have hu : MDifferentiableAt 𝓘(ℝ, Z) 𝓘(ℝ, F) u z :=
    ((mdifferentiableAt_totalSpace_iff 𝓘(ℝ, X) (fun x ↦ TotalSpace.mk' F (b x) (s x))).1 hs).2
  have hzero : u z = 0 := by
    simp only [u, hz]
    exact congrArg Prod.snd (e.zeroSection ℝ he)
  have hcoords : (fun x ↦ L x (u x)) =ᶠ[𝓝 z] v := by
    filter_upwards [b.continuous.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he),
      c.continuous.continuousAt.preimage_mem_nhds (e'.open_baseSet.mem_nhds he')] with x hx hx'
    -- Read the fibre map through the two preferred trivializations.
    simp only [L, u, v, ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
    rw [e.symmL_apply hx, e.symm_apply_apply_mk hx, h x,
      e'.continuousLinearMapAt_apply_of_mem ℝ hx']
  rw [sectionLinearization_def, sectionLinearization_def,
    show (mvfderiv 𝓘(ℝ, Z) v z) = (L z).comp (mvfderiv 𝓘(ℝ, Z) u z) from
      mvfderiv_eq_comp_of_eventuallyEq_clm_apply hcoords hL hu hzero]
  ext d
  simp only [ContinuousLinearMap.comp_apply, L, ContinuousLinearMap.inCoordinates]
  exact e'.symmL_continuousLinearMapAt he' _

end TauCeti
