/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import TauCeti.Topology.VectorBundle.Pullback

/-!
# Cut-off frame coefficients of pulled-back sections

Let `g : N → M` be a `C^n` map and `t` a trivialization of a complex vector bundle `F → M`. The
pullback `g^* t` of `t` is a trivialization of the pullback bundle `g^* F`, with base set
`g⁻¹(base set of t)`, and a cutoff `ρ` supported in the base set of `t` pulls back to a cutoff
`ρ ∘ g` supported in that of `g^* t`
(`Bundle.Trivialization.tsupport_comp_subset_pullback_baseSet`). The cut-off frame coefficients
(`Bundle.Trivialization.cutoffFrameCoeff`) are natural for these pullbacks: the coefficient of the
pullback `h ∘ g` of a section `h` of `F`, in `g^* t` and for `ρ ∘ g`, is the coefficient of `h`
composed with `g` (`Bundle.Trivialization.cutoffFrameCoeff_pullback`). This is how readings of
sections in charts and frames are transported along diffeomorphisms.
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace Bundle.Trivialization

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {n : ℕ∞ω}
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {J : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {W : Type*} [TopologicalSpace W] {F : M → Type*} [TopologicalSpace (TotalSpace W F)]
  {g : C^n⟮J, N; I, M⟯} {t : Trivialization W (π W F)} {ρ : C^n⟮I, M; ℝ⟯}

/-- The cutoff `ρ ∘ g` is supported in the base set of the pullback of `t` along `g` when `ρ` is
supported in the base set of `t`. -/
theorem tsupport_comp_subset_pullback_baseSet [∀ x, Nonempty (F x)] (hρ : tsupport ρ ⊆ t.baseSet) :
    tsupport (ρ.comp g) ⊆ (t.pullback (ContinuousMap.ofClass g)).baseSet :=
  (tsupport_comp_subset_preimage ρ (map_continuous g)).trans (preimage_mono hρ)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle n W F I]
  {t : Trivialization W (π W F)} [MemTrivializationAtlas t]

/-- **Frame coefficients of a pulled-back section.** The cut-off frame coefficient of the pullback
`h ∘ g` of a `C^n` section `h` of `F`, in the pullback of a trivialization `t` along `g` and for the
cutoff `ρ ∘ g`, is the coefficient `ρ ℓ(t h)` of `h` composed with `g`. -/
theorem cutoffFrameCoeff_pullback (hρ : tsupport ρ ⊆ t.baseSet) (ℓ : W →L[ℂ] ℂ)
    (h : Cₛ^n⟮I; W, F⟯) (x : N) :
    (t.pullback (ContinuousMap.ofClass g)).cutoffFrameCoeff (ρ.comp g)
        (tsupport_comp_subset_pullback_baseSet hρ) ℓ (h.pullback g) x =
      t.cutoffFrameCoeff ρ hρ ℓ h (g x) := by
  rw [cutoffFrameCoeff_apply, cutoffFrameCoeff_apply, continuousLinearMapAt_pullback]
  simp only [ContMDiffMap.comp_apply, ContinuousMap.coe_ofClass, ContMDiffSection.pullback_apply]
  -- The value `(h.pullback g) x` lies in the fibre `(g *ᵖ F) x`, which is `F (g x)` only after
  -- unfolding `Bundle.Pullback`, so the two coefficients are matched up to that unfolding.
  congr 2

end Bundle.Trivialization
