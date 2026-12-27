/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Prod
import TauCeti.Analysis.Holder.CompLinear
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Analysis.Holder.Leibniz
import TauCeti.Topology.MetricSpace.Holder

/-!
# Hölder regularity of the Euclidean tangent map

For a map `F : X → Y` and a set `s ⊆ X`, the tangent map of `F` within `s` is
`(z, v) ↦ (F z, DF(z) v)` on `s ×ˢ X`, with `DF` the derivative within `s`; it is `C^m` when `F`
is `C^n` with `m + 1 ≤ n` (`ContDiffOn.contDiffOn_prodMk_fderivWithin_apply`, from Mathlib's
`contDiffOn_fderivWithin_apply`). If `F` is `C^{m+1}` on a bounded convex set `s` with unique
derivatives and its `(m+1)`th derivative within `s` is `α`-Hölder, `α ≤ 1`, then on `s ×ˢ t`, for
a bounded set `t` of directions with unique derivatives, the `m`th derivative of the tangent map is
`α`-Hölder
(`ContDiffOn.exists_holderOnWith_iteratedFDerivWithin_prodMk_fderivWithin`).

The first component is `C^{m+1}` with a Hölder top derivative, so its `m`th derivative is Hölder
as well on the bounded convex set `s`. The second is the bilinear pairing of `DF`, whose `m`th
derivative is the curried `(m+1)`th derivative of `F`, with the direction `v`, which ranges over
the bounded set `t`, enlarged to a ball; the Leibniz rule within a set,
`ContinuousLinearMap.exists_holderOnWith_iteratedFDerivWithin_comp₂_of_convex`, bounds it. This is
the estimate in charts behind the Hölder regularity of tangent maps of maps between manifolds.
-/

public section

open Set
open scoped NNReal

namespace ContDiffOn

/-- If `F` is `C^n` on a set `s` with unique derivatives and `m + 1 ≤ n`, then the tangent map
`(z, v) ↦ (F z, DF(z) v)`, with `DF` the derivative within `s`, is `C^m` on `s ×ˢ univ`. -/
theorem contDiffOn_prodMk_fderivWithin_apply {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {F : X → Y} {s : Set X} {m n : WithTop ℕ∞} (hF : ContDiffOn 𝕜 n F s) (hs : UniqueDiffOn 𝕜 s)
    (hmn : m + 1 ≤ n) :
    ContDiffOn 𝕜 m (fun p : X × X ↦ (F p.1, fderivWithin 𝕜 F s p.1 p.2)) (s ×ˢ univ) :=
  ((hF.of_le (le_self_add.trans hmn)).comp contDiffOn_fst (prod_subset_preimage_fst _ _)).prodMk
    (contDiffOn_fderivWithin_apply hF hs hmn)

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- The estimate of
`ContDiffOn.exists_holderOnWith_iteratedFDerivWithin_prodMk_fderivWithin` for a convex set `t` of
directions, which the Leibniz rule within a set needs. -/
private theorem exists_holderOnWith_iteratedFDerivWithin_prodMk_fderivWithin_of_convex
    {F : X → Y} {s t : Set X} {m : ℕ} {C α : ℝ≥0} (hF : ContDiffOn ℝ (m + 1 : ℕ) F s)
    (hs : UniqueDiffOn ℝ s) (hsc : Convex ℝ s) (hsb : Bornology.IsBounded s)
    (ht : UniqueDiffOn ℝ t) (htc : Convex ℝ t) (htb : Bornology.IsBounded t) (hα : α ≤ 1)
    (hH : HolderOnWith C α (iteratedFDerivWithin ℝ (m + 1) F s) s) :
    ∃ C' : ℝ≥0, HolderOnWith C' α (iteratedFDerivWithin ℝ m
      (fun p : X × X ↦ (F p.1, fderivWithin ℝ F s p.1 p.2)) (s ×ˢ t)) (s ×ˢ t) := by
  have hU : UniqueDiffOn ℝ (s ×ˢ t) := hs.prod ht
  have hUb : Bornology.IsBounded (s ×ˢ t) := hsb.prod htb
  -- The first component `(z, v) ↦ F z`: the `m`th derivative of `F` is Hölder on `s`.
  obtain ⟨M, hM⟩ := hF.exists_norm_iteratedFDerivWithin_le_of_holderOnWith hs hsc hsb hH
  have hFm : ContDiffOn ℝ m F s := hF.of_le (by exact_mod_cast m.le_succ)
  have hd : ContDiffOn ℝ m (fun p : X × X ↦ (F p.1, fderivWithin ℝ F s p.1 p.2)) (s ×ˢ t) :=
    (hF.contDiffOn_prodMk_fderivWithin_apply hs (by norm_cast)).mono
      (prod_mono subset_rfl (subset_univ t))
  have hH₁ := TauCeti.holderOnWith_iteratedFDerivWithin_comp_fst (t := t) hs ht hFm
    (hF.holderOnWith_iteratedFDerivWithin_of_le (j := m) hs hsc m.le_succ hα hM hH)
  -- The second component `(z, v) ↦ DF(z) v`, a bilinear expression in `DF(z)` and `v`.
  have hΦ₁ : ContDiffOn ℝ m (fun p : X × X ↦ fderivWithin ℝ F s p.1) (s ×ˢ t) :=
    (hF.fderivWithin hs (by norm_cast)).comp contDiffOn_fst fun _ hp ↦ hp.1
  have hHΦ₁ := TauCeti.holderOnWith_iteratedFDerivWithin_comp_fst (t := t) hs ht
    (hF.fderivWithin hs (by norm_cast))
    ((TauCeti.holderOnWith_iteratedFDerivWithin_succ_iff hs subset_rfl).1 hH)
  obtain ⟨Csnd, hsnd⟩ :=
    (ContinuousLinearMap.snd ℝ X X).exists_holderOnWith_iteratedFDerivWithin hU hUb m hα
  obtain ⟨C₂, hH₂⟩ :=
    (ContinuousLinearMap.id ℝ (X →L[ℝ] Y)).exists_holderOnWith_iteratedFDerivWithin_comp₂_of_convex
    hΦ₁ contDiffOn_snd hU (hsc.prod htc) hUb hα hHΦ₁ hsnd
  simp only [ContinuousLinearMap.id_apply] at hH₂
  -- The derivative of the pair is the pair of the derivatives, and `prodL` is an isometry.
  have hprod (a : X × X) (ha : a ∈ s ×ˢ t) :
      iteratedFDerivWithin ℝ m (fun p : X × X ↦ (F p.1, fderivWithin ℝ F s p.1 p.2)) (s ×ˢ t) a =
        ContinuousMultilinearMap.prodL ℝ (fun _ : Fin m ↦ X × X) Y Y
          (iteratedFDerivWithin ℝ m (fun p : X × X ↦ F p.1) (s ×ˢ t) a,
            iteratedFDerivWithin ℝ m (fun p : X × X ↦ fderivWithin ℝ F s p.1 p.2) (s ×ˢ t) a) :=
    iteratedFDerivWithin_prodMk (hd.fst a ha) (hd.snd a ha) hU ha le_rfl
  refine ⟨max (C + 3 * M) C₂, fun a ha b hb ↦ ?_⟩
  rw [hprod a ha, hprod b hb, LinearIsometryEquiv.edist_map]
  exact hH₁.prodMk hH₂ a ha b hb

/-- If `F` is `C^{m+1}` on a bounded convex set `s` with unique derivatives and its `(m+1)`th
derivative within `s` is `α`-Hölder, with `α ≤ 1`, then on `s ×ˢ t`, for a bounded set `t` with
unique derivatives, the `m`th derivative within `s ×ˢ t` of the tangent map
`(z, v) ↦ (F z, DF(z) v)` is `α`-Hölder, `DF` being the derivative within `s`. -/
theorem exists_holderOnWith_iteratedFDerivWithin_prodMk_fderivWithin {F : X → Y} {s t : Set X}
    {m : ℕ} {C α : ℝ≥0} (hF : ContDiffOn ℝ (m + 1 : ℕ) F s) (hs : UniqueDiffOn ℝ s)
    (hsc : Convex ℝ s) (hsb : Bornology.IsBounded s) (ht : UniqueDiffOn ℝ t)
    (htb : Bornology.IsBounded t) (hα : α ≤ 1)
    (hH : HolderOnWith C α (iteratedFDerivWithin ℝ (m + 1) F s) s) :
    ∃ C' : ℝ≥0, HolderOnWith C' α (iteratedFDerivWithin ℝ m
      (fun p : X × X ↦ (F p.1, fderivWithin ℝ F s p.1 p.2)) (s ×ˢ t)) (s ×ˢ t) := by
  -- Enlarge `t` to a ball, which is convex, and restrict back.
  obtain ⟨R, hR⟩ := htb.subset_ball (0 : X)
  have hB : UniqueDiffOn ℝ (s ×ˢ Metric.ball (0 : X) R) := hs.prod Metric.isOpen_ball.uniqueDiffOn
  have hsub : s ×ˢ t ⊆ s ×ˢ Metric.ball (0 : X) R := prod_mono subset_rfl hR
  have hd := (hF.contDiffOn_prodMk_fderivWithin_apply hs (m := m) (by norm_cast)).mono
    (prod_mono subset_rfl (subset_univ (Metric.ball (0 : X) R)))
  obtain ⟨C', hC'⟩ := exists_holderOnWith_iteratedFDerivWithin_prodMk_fderivWithin_of_convex hF hs
    hsc hsb Metric.isOpen_ball.uniqueDiffOn (convex_ball 0 R) Metric.isBounded_ball hα hH
  exact ⟨C', (hC'.mono hsub).congr fun p hp ↦
    (iteratedFDerivWithin_subset hsub (hs.prod ht) hB hd hp).symm⟩

end ContDiffOn
