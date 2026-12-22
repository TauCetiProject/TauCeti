/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# Bundle maps that intertwine complex structures

Let `V` and `W` be real vector bundles over `B` with continuous complex structures `J` and `K`, and
let `L b : V b → W b` be real linear maps with `L b (J b v) = K b (L b v)`. Then the `L b` are
complex linear maps between the fibres of the complex bundles `J.Fiber` and `K.Fiber`
(`TauCeti.Bundle.ContinuousComplexStructure.fiberMapOfIntertwines`). If `J`, `K` and `L` are smooth,
then this is a smooth bundle map between the complex bundles, seen as real bundles
(`TauCeti.Bundle.ContinuousComplexStructure.contMDiff_hom_fiberMapOfIntertwines`). For isomorphisms
`L b`, possibly over a map of base spaces, see
`TauCeti.Bundle.ContinuousComplexStructure.fiberEquivOfIntertwines`.
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff

namespace TauCeti.Bundle.ContinuousComplexStructure

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)]
  [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousSMul ℝ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : B → Type*} [∀ b, AddCommGroup (W b)] [∀ b, Module ℝ (W b)] [∀ b, TopologicalSpace (W b)]
  [∀ b, IsTopologicalAddGroup (W b)] [∀ b, ContinuousSMul ℝ (W b)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  (J : ContinuousComplexStructure F V) (K : ContinuousComplexStructure F' W)
  (L : ∀ b, V b →L[ℝ] W b) (hL : ∀ b v, L b (J b v) = K b (L b v))

/-- A family of real linear maps `L b : V b → W b` intertwining the complex structures `J b` and
`K b`, as complex linear maps `J.Fiber b → K.Fiber b`. -/
def fiberMapOfIntertwines (b : B) : J.Fiber b →L[ℂ] K.Fiber b where
  toFun v := (K.fiberEquiv b).symm (L b (J.fiberEquiv b v))
  map_add' v w := by simp
  map_smul' z v := by
    apply (K.fiberEquiv b).injective
    simp only [ContinuousLinearEquiv.apply_symm_apply, RingHom.id_apply, fiberEquiv_smul, map_add,
      map_smul, hL]
  cont := (K.fiberEquiv b).symm.continuous.comp ((L b).continuous.comp (J.fiberEquiv b).continuous)

theorem fiberMapOfIntertwines_apply (b : B) (v : J.Fiber b) :
    J.fiberMapOfIntertwines K L hL b v = (K.fiberEquiv b).symm (L b (J.fiberEquiv b v)) :=
  (rfl)

@[simp]
theorem fiberEquiv_fiberMapOfIntertwines (b : B) (v : J.Fiber b) :
    K.fiberEquiv b (J.fiberMapOfIntertwines K L hL b v) = L b (J.fiberEquiv b v) := by
  rw [fiberMapOfIntertwines_apply, ContinuousLinearEquiv.apply_symm_apply]

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB B] {n : ℕ∞ω}
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ F']
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ F = 2 * finrank ℂ G)]
  (G' : Type*) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ F' = 2 * finrank ℂ G')]

/-- A `C^n` bundle map that intertwines two `C^n` complex structures is a `C^n` bundle map between
the complex bundles, seen as real bundles, for any complex model fibres. -/
theorem contMDiff_hom_fiberMapOfIntertwines
    (hJ : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) b (J b)))
    (hK : ContMDiff IB (IB.prod 𝓘(ℝ, F' →L[ℝ] F')) n
      (fun b ↦ TotalSpace.mk' (F' →L[ℝ] F') (E := fun b ↦ W b →L[ℝ] W b) b (K b)))
    (hLn : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F')) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F') (E := fun b ↦ V b →L[ℝ] W b) b (L b))) :
    letI := VectorBundle.restrictScalars ℝ ℂ G J.Fiber
    letI := VectorBundle.restrictScalars ℝ ℂ G' K.Fiber
    ContMDiff IB (IB.prod 𝓘(ℝ, G →L[ℝ] G')) n
      (fun b ↦ TotalSpace.mk' (G →L[ℝ] G') (E := fun b ↦ J.Fiber b →L[ℝ] K.Fiber b) b
        ((J.fiberMapOfIntertwines K L hL b).restrictScalars ℝ)) := by
  let := VectorBundle.restrictScalars ℝ ℂ G J.Fiber
  let := VectorBundle.restrictScalars ℝ ℂ G' K.Fiber
  exact fun b ↦ (K.contMDiff_hom_fiberEquiv_symm G' hK b).clm_bundle_comp
    ((hLn b).clm_bundle_comp (J.contMDiffAt_hom_fiberEquiv G (hJ b)))

end TauCeti.Bundle.ContinuousComplexStructure
