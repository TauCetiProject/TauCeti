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

Let `h p` be sections of a complex vector bundle `F` over a real manifold `M`, depending on a
parameter `p` of a second manifold `X`. The family is *jointly smooth* when the map
`(p, x) ↦ h p x` from `X × M` to the total space of `F` is smooth. This file shows that the cut-off
frame coefficients `χ(x) ℓ(tₓ (h p x))` of such a family
(`Bundle.Trivialization.cutoffFrameCoeff`) are then jointly smooth functions of `(p, x)`
(`Bundle.Trivialization.contMDiff_cutoffFrameCoeff_apply`). Over the base set of `t` they are the
frame coordinates of the family, which are smooth there, and the cutoff `χ` extends them by zero.

This is what turns a jointly smooth family of sections into jointly smooth families of functions,
to which the parameter versions of scalar statements apply, for instance continuity in the
parameter of multiplication operators on Sobolev spaces.
-/

public section

open Bundle Set
open scoped ContDiff Manifold

namespace Bundle.Trivialization

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {n : ℕ∞ω}
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
  {J : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle n W F I]
  (t : Trivialization W (π W F)) [MemTrivializationAtlas t]

/-- **Cut-off frame coefficients of a jointly smooth family of sections.** Let `h p` be `C^n`
sections of a complex vector bundle `F`, depending on a parameter `p` of a manifold `X`, such that
`(p, x) ↦ h p x` is `C^n` from `X × M` to the total space of `F`. Then for a trivialization `t` of
`F` in its atlas, a real `C^n` function `χ` supported in its base set and a complex-linear
functional `ℓ` on the model fibre, the cut-off frame coefficients `χ(x) ℓ(tₓ (h p x))` are `C^n`
functions of `(p, x)`. -/
theorem contMDiff_cutoffFrameCoeff_apply {h : X → Cₛ^n⟮I; W, F⟯}
    (hh : ContMDiff (J.prod I) (I.prod 𝓘(ℝ, W)) n
      fun q : X × M ↦ TotalSpace.mk' W q.2 (h q.1 q.2))
    (χ : C^n⟮I, M; ℝ⟯) (hχ : tsupport χ ⊆ t.baseSet) (ℓ : W →L[ℂ] ℂ) :
    ContMDiff (J.prod I) 𝓘(ℝ, ℂ) n fun q : X × M ↦ t.cutoffFrameCoeff χ hχ ℓ (h q.1) q.2 := by
  -- Over `X × t.baseSet`, the frame coordinates `(t (h p x)).2` of the family are `C^n`.
  have hcoord : ContMDiffOn (J.prod I) 𝓘(ℝ, W) n
      (fun q : X × M ↦ (t ⟨q.2, h q.1 q.2⟩).2) (univ ×ˢ t.baseSet) :=
    ((t.contMDiffOn_iff fun q hq ↦ t.mem_source.2 (mem_prod.1 hq).2).1 hh.contMDiffOn).2
  have hℓ : ContMDiffOn (J.prod I) 𝓘(ℝ, ℂ) n
      (fun q : X × M ↦ ℓ (t.continuousLinearMapAt ℂ q.2 (h q.1 q.2))) (univ ×ˢ t.baseSet) :=
    ((ℓ.restrictScalars ℝ).contMDiff.comp_contMDiffOn hcoord).congr fun q hq ↦ by
      simp [continuousLinearMapAt_apply_of_mem ℂ t (mem_prod.1 hq).2]
  -- The cutoff `χ` is supported in `t.baseSet`, so it extends them by zero.
  refine (ContMDiffOn.contMDiff_smul_of_tsupport_subset hℓ (isOpen_univ.prod t.open_baseSet)
    (χ.contMDiff.comp contMDiff_snd).contMDiffOn ?_).congr fun q ↦
    t.cutoffFrameCoeff_apply χ hχ ℓ (h q.1) q.2
  exact (closure_minimal (t := univ ×ˢ tsupport χ) (fun q hq ↦ ⟨mem_univ _, subset_tsupport χ hq⟩)
    (isClosed_univ.prod (isClosed_tsupport χ))).trans (prod_mono subset_rfl hχ)

end Bundle.Trivialization
