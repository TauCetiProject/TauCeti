/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension

/-!
# Cut-off frame coefficients of smooth families of sections

Let `σ p` be sections of a complex vector bundle `F → M` depending on a parameter `p` of a manifold
`P`, jointly `C^n` in the sense that `(p, x) ↦ (x, σ p x)` is a `C^n` map from `P × M` to the total
space of `F`. Their cut-off frame coefficients `χ(x) ℓ(tₓ (σ p x))`
(`Bundle.Trivialization.cutoffFrameCoeff`) are then jointly `C^n` complex-valued functions on
`P × M` (`Bundle.Trivialization.contMDiff_cutoffFrameCoeff_of_contMDiff`). This is the parametric
form of the smoothness of a single cut-off frame coefficient, and it is how a smooth family of
sections is read as smooth families of scalar functions, for instance to show that operators built
from such a family depend continuously on the parameter.
-/

public section

open Bundle Set
open scoped ContDiff Manifold

namespace Bundle.Trivialization

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {n : ℕ∞ω}
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type*} [TopologicalSpace HP]
  {J : ModelWithCorners ℝ EP HP} {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle n W F I]
  (t : Trivialization W (π W F)) [MemTrivializationAtlas t]

/-- **Cut-off frame coefficients of a smooth family of sections.** If the sections `σ p` of `F`
depend `C^n` on a parameter `p` of a manifold `P` jointly with the point of `M`, that is,
`(p, x) ↦ (x, σ p x)` is `C^n` into the total space of `F`, then their cut-off frame coefficients
`χ(x) ℓ(tₓ (σ p x))` are jointly `C^n` on `P × M`. -/
theorem contMDiff_cutoffFrameCoeff_of_contMDiff (χ : C^n⟮I, M; ℝ⟯)
    (hχ : tsupport χ ⊆ t.baseSet) (ℓ : W →L[ℂ] ℂ) {σ : P → Cₛ^n⟮I; W, F⟯}
    (hσ : ContMDiff (J.prod I) (I.prod 𝓘(ℝ, W)) n
      fun q : P × M ↦ TotalSpace.mk' W q.2 (σ q.1 q.2)) :
    ContMDiff (J.prod I) 𝓘(ℝ, ℂ) n fun q : P × M ↦ t.cutoffFrameCoeff χ hχ ℓ (σ q.1) q.2 := by
  have hs : IsOpen (Prod.snd ⁻¹' t.baseSet : Set (P × M)) :=
    t.open_baseSet.preimage continuous_snd
  -- Over the base set of `t`, the coordinate of `σ p x` in `t` is jointly `C^n`.
  have hcoord : ContMDiffOn (J.prod I) 𝓘(ℝ, W) n
      (fun q : P × M ↦ (t ⟨q.2, σ q.1 q.2⟩).2) (Prod.snd ⁻¹' t.baseSet) :=
    ((t.contMDiffOn_iff fun q hq ↦ t.mem_source.2 hq).1 hσ.contMDiffOn).2
  have h := ContMDiffOn.contMDiff_smul_of_tsupport_subset
    ((ℓ.restrictScalars ℝ).contMDiff.comp_contMDiffOn hcoord) hs
    (χ.contMDiff.comp contMDiff_snd).contMDiffOn
    ((tsupport_comp_subset_preimage χ continuous_snd).trans (preimage_mono hχ))
  refine h.congr fun q ↦ ?_
  by_cases hq : q.2 ∈ t.baseSet
  · simp [continuousLinearMapAt_apply_of_mem ℂ t hq]
  · have h0 : χ q.2 = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hq (hχ h)
    simp [h0]

end Bundle.Trivialization
