/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Regularity of the inverse of a homeomorphism within a set

Let `e` be a homeomorphism between open subsets of normed spaces that carries a set `s` to a set
`t`, such as two orthants, and let `e` be `C^n` on `s` in its source, in the sense of derivatives
within `s`. If these derivatives are invertible, then the inverse of `e` is `C^n` on `t` in its
target (`OpenPartialHomeomorph.IsImage.contDiffOn_symm`). Nothing is assumed about `e` outside `s`.
For `s` and `t` the whole space this is
`OpenPartialHomeomorph.contDiffOn_symm_of_isInvertible_fderiv`.
-/

public section

open Filter Set Topology
open scoped ContDiff

/-- **Regularity of the inverse within a set.** If a partial homeomorphism `e` carries `s` to `t`,
is `C^n` on `s` in its source and has invertible derivatives within `s` there, then its inverse is
`C^n` on `t` in its target. -/
theorem OpenPartialHomeomorph.IsImage.contDiffOn_symm {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {n : ℕ∞} {e : OpenPartialHomeomorph E F} {s : Set E} {t : Set F}
    (h : e.IsImage s t) (hs : UniqueDiffOn 𝕜 s) (ht : UniqueDiffOn 𝕜 t)
    (he : ContDiffOn 𝕜 n e (e.source ∩ s))
    (hinv : ∀ x ∈ e.source ∩ s, (fderivWithin 𝕜 e s x).IsInvertible) :
    ContDiffOn 𝕜 n e.symm (e.target ∩ t) := by
  set S := e.source ∩ s
  set T := e.target ∩ t
  have hS : UniqueDiffOn 𝕜 S := by
    rw [show S = s ∩ e.source from inter_comm _ _]
    exact hs.inter e.open_source
  have hT : UniqueDiffOn 𝕜 T := by
    rw [show T = t ∩ e.target from inter_comm _ _]
    exact ht.inter e.open_target
  have hmaps : MapsTo e.symm T S := h.symm_mapsTo
  have hcont : ContinuousOn e.symm T := e.continuousOn_symm.mono inter_subset_left
  have hinvS : ∀ x ∈ S, (fderivWithin 𝕜 e S x).IsInvertible := fun x hx => by
    rw [show S = s ∩ e.source from inter_comm _ _,
      fderivWithin_inter (e.open_source.mem_nhds hx.1)]
    exact hinv x hx
  refine contDiffOn_iff_forall_nat_le.2 fun m hm => ?_
  induction m with
  | zero => exact contDiffOn_zero.2 hcont
  | succ m ih =>
    have he' : ContDiffOn 𝕜 (m + 1 : ℕ) e S := he.of_le (by exact_mod_cast hm)
    have hsymm : ∀ y ∈ T, HasFDerivWithinAt e.symm (fderivWithin 𝕜 e S (e.symm y)).inverse T y := by
      intro y hy
      obtain ⟨A, hA⟩ := hinvS _ (hmaps hy)
      have hd := ((he' _ (hmaps hy)).differentiableWithinAt (by simp)).hasFDerivWithinAt
      rw [← hA] at hd ⊢
      rw [ContinuousLinearMap.inverse_equiv]
      exact hd.of_local_left_inverse
        (tendsto_nhdsWithin_iff.2 ⟨hcont y hy, eventually_mem_nhdsWithin.mono hmaps⟩) hy
        (eventually_mem_nhdsWithin.mono fun z hz => e.right_inv hz.1)
    push_cast at he' ⊢
    refine (contDiffOn_succ_iff_fderivWithin hT).2
      ⟨fun y hy => (hsymm y hy).differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr (f₁ := fderivWithin 𝕜 e.symm T) ?_ fun y hy =>
      (hsymm y hy).fderivWithin (hT y hy)
    exact ((he'.fderivWithin hS le_rfl).comp (ih ((by simp : (m : ℕ∞) ≤ (m + 1 : ℕ)).trans hm))
      hmaps).clm_inverse fun y hy => hinvS _ (hmaps hy)
