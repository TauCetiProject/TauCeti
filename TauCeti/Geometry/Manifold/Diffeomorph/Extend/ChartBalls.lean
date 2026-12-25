/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.Extend.ClosedSets

import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# Extending a complement diffeomorphism across chart balls

`PartialDiffeomorph.exists_diffeomorph_of_radial_agreement` extends a diffeomorphism of the
complements of a locally finite family of disjoint closed chart balls. It suffices that the map
agrees with the chart parametrizations on a short outward radial collar of each sphere. The
extension agrees with the original map on the complement and with the corresponding
parametrizations on an enlarged closed ball contained in both chart sources.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Proposition 15.3.
* [LeanEval Poincaré formalization](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Function Metric Set
open scoped Manifold ContDiff

namespace PartialDiffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H : Type*} [TopologicalSpace H] {K : Type*} [TopologicalSpace K]
  {I : ModelWithCorners ℝ F H} {J : ModelWithCorners ℝ G K} {n : ℕ∞ω}
  {M N : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace K N]

omit [T2Space M] in
private theorem exists_chartFilling_of_radial_agreement
    (e : PartialDiffeomorph I J M N n)
    (B : PartialDiffeomorph 𝓘(ℝ, E) I E M n) (C : PartialDiffeomorph 𝓘(ℝ, E) J E N n)
    {r : ℝ} (hB : closedBall 0 r ⊆ B.source) (hC : closedBall 0 r ⊆ C.source)
    (hdis : Disjoint e.source (B '' closedBall 0 r))
    (hagree : 0 ≤ r → ∃ ε > 0, ∀ u : E, ‖u‖ = 1 → ∀ s ∈ Ioo 0 ε,
      e (B ((r + s) • u)) = C ((r + s) • u)) :
    ∃ (p : PartialDiffeomorph I J M N n) (U : Set E), IsOpen U ∧ closedBall 0 r ⊆ U ∧
      U ⊆ B.source ∩ C.source ∧ (∀ z ∈ U, B z ∈ p.source ∧ p (B z) = C z) ∧
      EqOn e p (e.source ∩ p.source) := by
  by_cases hr : 0 ≤ r
  swap
  · refine ⟨(B.symm.trans C).restrOpen ∅ isOpen_empty, ∅, isOpen_empty, ?_, ?_, ?_, ?_⟩
    · rw [closedBall_eq_empty.2 (lt_of_not_ge hr)]
    all_goals simp [restrOpen_source]
  obtain ⟨ε, hε, hmatch⟩ := hagree hr
  obtain ⟨R, hR, hroom⟩ := (B.open_source.inter C.open_source).exists_gt_closedBall_subset
    (subset_inter hB hC)
  let U : Set E := ball 0 (min R (ε + r))
  have hU : U ⊆ B.source ∩ C.source :=
    ball_subset_closedBall.trans <| (closedBall_subset_closedBall
      (min_le_left R (ε + r))).trans hroom
  have hOpen : IsOpen (B '' U) :=
    B.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball <| by
      rw [toOpenPartialHomeomorph_source]
      exact hU.trans inter_subset_left
  let p := (B.symm.trans C).restrOpen (B '' U) hOpen
  have hp (z : E) (hz : z ∈ U) : B z ∈ p.source ∧ p (B z) = C z := by
    have hleft : B.symm (B z) = z := B.left_inv ((hU hz).1)
    constructor
    · simp only [p, restrOpen_source]
      exact ⟨B.toPartialEquiv.mem_symm_trans_source (e' := C.toPartialEquiv)
        (hU hz).1 (hU hz).2, mem_image_of_mem _ hz⟩
    · simp only [p, coe_restrOpen, coe_trans, comp_apply, hleft]
  refine ⟨p, U, isOpen_ball, closedBall_subset_ball (lt_min hR (lt_add_of_pos_left _ hε)),
    hU, hp, ?_⟩
  intro x hx
  have hxU : x ∈ B '' U := by
    have h := hx.2
    simp only [p, restrOpen_source] at h
    exact h.2
  obtain ⟨z, hz, rfl⟩ := hxU
  have hzOuter : z ∈ ball 0 (ε + r) := ball_subset_ball (min_le_right R (ε + r)) hz
  have hzInner : z ∉ closedBall 0 r := fun hzK ↦ disjoint_left.1 hdis hx.1 (mem_image_of_mem _ hzK)
  have hm := TauCeti.eqOn_ball_sdiff_closedBall_of_radial_agreement
    (f := e ∘ B) hr hmatch ⟨hzOuter, hzInner⟩
  exact hm.trans (hp z hz).2.symm

/-- A diffeomorphism of the complements of two families of disjoint closed chart balls
extends across the balls if it agrees with the matching chart parametrizations just outside
each sphere and the source family is locally finite. The extension preserves the complement
map and the original parameters on an enlargement of every closed ball contained in both
chart sources. -/
theorem exists_diffeomorph_of_radial_agreement {ι : Type*}
    (e : PartialDiffeomorph I J M N n)
    (B : ι → PartialDiffeomorph 𝓘(ℝ, E) I E M n)
    (C : ι → PartialDiffeomorph 𝓘(ℝ, E) J E N n)
    {r : ι → ℝ}
    (hB : ∀ i, closedBall 0 (r i) ⊆ (B i).source)
    (hC : ∀ i, closedBall 0 (r i) ⊆ (C i).source)
    (hBfinite : LocallyFinite fun i ↦ B i '' closedBall 0 (r i))
    (hdisB : Pairwise (Disjoint on fun i ↦ B i '' closedBall 0 (r i)))
    (hdisC : Pairwise (Disjoint on fun i ↦ C i '' closedBall 0 (r i)))
    (hsource : e.source = (⋃ i, B i '' closedBall 0 (r i))ᶜ)
    (htarget : e.target = (⋃ i, C i '' closedBall 0 (r i))ᶜ)
    (hagree : ∀ i, 0 ≤ r i → ∃ ε > 0, ∀ u : E, ‖u‖ = 1 → ∀ s ∈ Ioo 0 ε,
      e (B i ((r i + s) • u)) = C i ((r i + s) • u)) :
    ∃ d : M ≃ₘ^n⟮I, J⟯ N,
      EqOn d e e.source ∧ ∀ i, ∃ t > 0,
        closedBall 0 (t + r i) ⊆ (B i).source ∩ (C i).source ∧
        EqOn (d ∘ B i) (C i) (closedBall 0 (t + r i)) := by
  have hdis (i : ι) : Disjoint e.source (B i '' closedBall 0 (r i)) := by
    rw [hsource]
    exact disjoint_compl_left.mono_right (subset_iUnion (fun j ↦ B j '' closedBall 0 (r j)) i)
  choose p U hU hclosedBallU hUsub hp hpmatch using fun i ↦
    e.exists_chartFilling_of_radial_agreement (B i) (C i) (hB i) (hC i) (hdis i) (hagree i)
  have hpsub (i : ι) : B i '' closedBall 0 (r i) ⊆ (p i).source := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hp i z (hclosedBallU i hz)).1
  have hpimage (i : ι) : p i '' (B i '' closedBall 0 (r i)) = C i '' closedBall 0 (r i) := by
    rw [image_image]
    exact image_congr fun z hz ↦ (hp i z (hclosedBallU i hz)).2
  have hpclosed (i : ι) : IsClosed (B i '' closedBall 0 (r i)) :=
    ((isCompact_closedBall 0 (r i)).image_of_continuousOn
      ((B i).contMDiffOn.continuousOn.mono (hB i))).isClosed
  obtain ⟨d, hd, hfill⟩ :=
    e.exists_diffeomorph_of_eqOn_compl_iUnion p hBfinite hpclosed hdisB
      hdisC hsource htarget hpsub hpimage hpmatch
  refine ⟨d, hd, fun i ↦ ?_⟩
  obtain ⟨V, hV, hKV, -, hDV⟩ := hfill i
  have hW : IsOpen (U i ∩ (B i) ⁻¹' V) :=
    ContinuousOn.isOpen_inter_preimage
      ((B i).contMDiffOn.continuousOn.mono ((hUsub i).trans inter_subset_left)) (hU i) hV
  obtain ⟨R, hR, hsub⟩ := hW.exists_gt_closedBall_subset
    (fun z hz ↦ ⟨hclosedBallU i hz, hKV (mem_image_of_mem _ hz)⟩)
  refine ⟨R - r i, sub_pos.mpr hR, ?_⟩
  rw [sub_add_cancel]
  exact ⟨fun _ hz ↦ hUsub i (hsub hz).1,
    fun z hz ↦ (hDV (hsub hz).2).trans (hp i z (hsub hz).1).2⟩

end PartialDiffeomorph
