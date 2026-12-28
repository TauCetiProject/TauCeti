/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Regularity of the inverse of a homeomorphism within a set

Let `e` be a homeomorphism between open subsets of normed spaces that carries a set `s` to a set
`t`, such as two orthants, and let `e` be `C^n` on `s` in its source, in the sense of derivatives
within `s`. If these derivatives are invertible, then the inverse of `e` is `C^n` on `t` in its
target (`OpenPartialHomeomorph.IsImage.contDiffOn_symm`), also in the analytic case `n = ω`
(`OpenPartialHomeomorph.IsImage.analyticWithinAt_symm`). The derivatives of the inverse are the
inverses of those of `e` (`OpenPartialHomeomorph.IsImage.hasFDerivWithinAt_symm`). Nothing is
assumed about `e` outside `s`. For `s` and `t` the whole space the regularity of the inverse is
`OpenPartialHomeomorph.contDiffOn_symm_of_isInvertible_fderiv`.
-/

public section

open Filter Set Topology
open scoped ContDiff

/-- If a partial homeomorphism `e` carries `s` to `t`, is analytic within `s` at a point `x` of its
source and has an invertible derivative within `s` there, then its inverse is analytic within `t` at
`e x`. The point `x` need not lie in `s`: it can be an excluded endpoint of an interval. -/
theorem OpenPartialHomeomorph.IsImage.analyticWithinAt_symm {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {e : OpenPartialHomeomorph E F} {s : Set E}
    {t : Set F} {x : E} (h : e.IsImage s t) (hs : UniqueDiffWithinAt 𝕜 s x)
    (hxe : x ∈ e.source) (he : AnalyticWithinAt 𝕜 e s x)
    (hinv : (fderivWithin 𝕜 e s x).IsInvertible) : AnalyticWithinAt 𝕜 e.symm t (e x) := by
  obtain ⟨A, hA⟩ := hinv
  have : CompleteSpace F := (completeSpace_congr (e := A.toEquiv) A.isUniformEmbedding).1 ‹_›
  -- An analytic extension `g` of `e` has the same derivative at `x`, so it has a local inverse.
  obtain ⟨g, hgx, hg, hga⟩ := he.exists_analyticAt
  replace hg := hg.mono (subset_insert x s)
  have hgA : fderiv 𝕜 g x = A := by
    rw [hA, ← hga.differentiableAt.fderivWithin hs, fderivWithin_congr hg hgx]
  have hstrict : HasStrictFDerivAt g (A : E →L[𝕜] F) x := hgA ▸ hga.hasStrictFDerivAt
  have hG : AnalyticAt 𝕜 (hstrict.localInverse g A x) (e x) :=
    hgx ▸ hstrict.analyticAt_localInverse hga
  -- On `t` near `e x` the inverse of `g` is the inverse of `e`.
  refine hG.analyticWithinAt.congr_of_eventuallyEq ?_ ?_
  · have hcont : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := e.tendsto_symm hxe
    filter_upwards [nhdsWithin_le_nhds (hcont.eventually hstrict.eventually_left_inverse),
      self_mem_nhdsWithin,
      nhdsWithin_le_nhds (e.open_target.mem_nhds (e.map_source hxe))] with y hy hyt hye
    rwa [← hg (h.symm_mapsTo ⟨hye, hyt⟩).2, e.right_inv hye, eq_comm] at hy
  · rw [e.left_inv hxe, hgx, hstrict.localInverse_apply_image]

/-- If a partial homeomorphism `e` carries `s` to `t` and has the invertible derivative `A` within
`s` at the preimage of a point `y` of its target, then its inverse has the derivative `A.symm`
within `t` at `y`. The point `y` need not lie in `t`. For `s` and `t` the whole space this is
`OpenPartialHomeomorph.hasFDerivAt_symm`. -/
theorem OpenPartialHomeomorph.IsImage.hasFDerivWithinAt_symm {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {e : OpenPartialHomeomorph E F} {s : Set E} {t : Set F} {A : E ≃L[𝕜] F}
    {y : F} (h : e.IsImage s t) (hy : y ∈ e.target)
    (he : HasFDerivWithinAt e (A : E →L[𝕜] F) s (e.symm y)) :
    HasFDerivWithinAt e.symm (A.symm : F →L[𝕜] E) t y := by
  -- Neither derivative changes when `y` is added to `t` and `e.symm y` to `s`.
  have hmem : ∀ᶠ z in 𝓝[insert y t] y, z ∈ e.target :=
    nhdsWithin_le_nhds (e.open_target.mem_nhds hy)
  refine (he.insert.of_local_left_inverse (tendsto_nhdsWithin_iff.2
    ⟨(e.continuousAt_symm hy).continuousWithinAt, ?_⟩) (mem_insert y t)
      (hmem.mono fun z hz => e.right_inv hz)).mono (subset_insert y t)
  filter_upwards [hmem, self_mem_nhdsWithin] with z hz hzt
  exact hzt.imp (congrArg e.symm) fun hzt => (h.symm_mapsTo ⟨hz, hzt⟩).2

/-- The induction for finite orders in `OpenPartialHomeomorph.IsImage.contDiffOn_symm`, for sets
contained in the source and in the target. -/
private theorem OpenPartialHomeomorph.IsImage.contDiffOn_symm_nat {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {m : ℕ} {e : OpenPartialHomeomorph E F} {S : Set E}
    {T : Set F} (h : e.IsImage S T) (hTe : T ⊆ e.target) (hS : UniqueDiffOn 𝕜 S)
    (hT : UniqueDiffOn 𝕜 T) (he : ContDiffOn 𝕜 m e S)
    (hinv : ∀ x ∈ S, (fderivWithin 𝕜 e S x).IsInvertible) : ContDiffOn 𝕜 m e.symm T := by
  have hmaps : MapsTo e.symm T S := fun y hy => (h.symm_mapsTo ⟨hTe hy, hy⟩).2
  induction m with
  | zero => exact contDiffOn_zero.2 (e.continuousOn_symm.mono hTe)
  | succ m ih =>
    have hsymm : ∀ y ∈ T,
        HasFDerivWithinAt e.symm (fderivWithin 𝕜 e S (e.symm y)).inverse T y := fun y hy => by
      obtain ⟨A, hA⟩ := hinv _ (hmaps hy)
      have hd := ((he _ (hmaps hy)).differentiableWithinAt (by simp)).hasFDerivWithinAt
      rw [← hA] at hd ⊢
      rw [ContinuousLinearMap.inverse_equiv]
      exact h.hasFDerivWithinAt_symm (hTe hy) hd
    push_cast at he ⊢
    refine (contDiffOn_succ_iff_fderivWithin hT).2
      ⟨fun y hy => (hsymm y hy).differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr (f₁ := fderivWithin 𝕜 e.symm T) ?_ fun y hy =>
      (hsymm y hy).fderivWithin (hT y hy)
    exact ((he.fderivWithin hS le_rfl).comp (ih (he.of_le (by simp))) hmaps).clm_inverse
      fun y hy => hinv _ (hmaps hy)

/-- **Regularity of the inverse within a set.** If a partial homeomorphism `e` carries `s` to `t`,
is `C^n` on `s` in its source and has invertible derivatives within `s` there, then its inverse is
`C^n` on `t` in its target. -/
theorem OpenPartialHomeomorph.IsImage.contDiffOn_symm {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {n : ℕ∞ω} {e : OpenPartialHomeomorph E F} {s : Set E} {t : Set F}
    (h : e.IsImage s t) (hs : UniqueDiffOn 𝕜 s) (he : ContDiffOn 𝕜 n e (e.source ∩ s))
    (hinv : ∀ x ∈ e.source ∩ s, (fderivWithin 𝕜 e s x).IsInvertible) :
    ContDiffOn 𝕜 n e.symm (e.target ∩ t) := by
  set S := e.source ∩ s
  set T := e.target ∩ t
  have hS : UniqueDiffOn 𝕜 S := by
    rw [show S = s ∩ e.source from inter_comm _ _]
    exact hs.inter e.open_source
  have hmaps : MapsTo e.symm T S := h.symm_mapsTo
  have hST : e.IsImage S T := e.isImage_source_target.inter h
  have hinvS : ∀ x ∈ S, (fderivWithin 𝕜 e S x).IsInvertible := fun x hx => by
    rw [show S = s ∩ e.source from inter_comm _ _,
      fderivWithin_inter (e.open_source.mem_nhds hx.1)]
    exact hinv x hx
  rcases eq_or_ne n 0 with rfl | hn
  · exact contDiffOn_zero.2 (e.continuousOn_symm.mono inter_subset_left)
  -- The set `T` is the image of `S`, and the derivatives on `S` are surjective.
  have hT : UniqueDiffOn 𝕜 T := by
    rw [show T = e '' S from h.image_eq.symm]
    exact hS.image (fun x hx => (he.differentiableOn hn x hx).hasFDerivWithinAt)
      fun x hx => (hinvS x hx).surjective.denseRange
  clear hn
  induction n using WithTop.recTopCoe with
  | top =>
    refine (contDiffOn_omega_iff_analyticOn hT).2 fun y hy => ?_
    obtain ⟨hx, hxs⟩ := hmaps hy
    have hex : AnalyticWithinAt 𝕜 e s (e.symm y) :=
      ((contDiffOn_omega_iff_analyticOn hS).1 he _ ⟨hx, hxs⟩).mono_of_mem_nhdsWithin
        (inter_mem (nhdsWithin_le_nhds (e.open_source.mem_nhds hx)) self_mem_nhdsWithin)
    have han := h.analyticWithinAt_symm (hs _ hxs) hx hex (hinv _ ⟨hx, hxs⟩)
    rw [e.right_inv hy.1] at han
    exact han.mono inter_subset_right
  | coe n =>
    exact contDiffOn_iff_forall_nat_le.2 fun m hm =>
      hST.contDiffOn_symm_nat inter_subset_left hS hT (he.of_le (by exact_mod_cast hm)) hinvS
