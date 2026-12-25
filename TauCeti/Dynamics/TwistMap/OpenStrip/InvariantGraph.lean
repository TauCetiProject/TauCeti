/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Analysis.Real.DiniDeriv
public import TauCeti.Dynamics.TwistMap.OpenStrip.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Real.MonotoneOfDini
import TauCeti.Topology.Order.IntermediateValue

/-!
# Invariant graphs of monotone twist maps are Lipschitz

Let `F` be a twist lift with period `ℓ` on the open strip `ℝ × J` (`TauCeti.IsOpenStripTwistLift`).
An *invariant graph* of `F` is the graph `{y = ψ(x)}` of a continuous `ℓ`-periodic function
`ψ : ℝ → J` which `F` maps into itself (`TauCeti.IsOpenStripInvariantGraph`): it is the lift of an
invariant curve of the annulus map that is a graph. If `F` is a monotone twist map
(`TauCeti.IsMonotoneTwistMap`), then `ψ` is Lipschitz, with constant at most the maximum over the
graph of the absolute values of the slopes `∂_yF₂ / ∂_yF₁` and `∂_y(F⁻¹)₂ / ∂_y(F⁻¹)₁` of the images
of the verticals under `F` and `F⁻¹` (`TauCeti.IsOpenStripInvariantGraph.lipschitzWith_of_abs_le`).
This is the Lipschitz refinement of Birkhoff's graph theorem.

The proof compares the graph with the images of verticals. `F` preserves the part of the strip above
the graph and the part below it (`TauCeti.IsOpenStripInvariantGraph.lt_snd_apply_iff`), because it
preserves the ends of the strip. The image under `F` of the vertical through a point `q` of the
graph goes to the right above `q`, so on the right of `F q` the graph lies below this image, and
its slope there is at most `∂_yF₂ / ∂_yF₁`. The image under `F⁻¹` of a vertical goes to the right
below the graph, which gives the lower bound.

## Main definitions

* `TauCeti.IsOpenStripInvariantGraph ℓ J F ψ`: the graph of `ψ : ℝ → J` is invariant under `F`.
* `TauCeti.verticalImageSlope F p`: the slope at `F p` of the image under `F` of the vertical
  through `p`.

## Main results

* `TauCeti.IsOpenStripInvariantGraph.lipschitzWith_of_forall_le`: one-sided bounds on the slopes of
  the images of the verticals along the graph give a Lipschitz constant.
* `TauCeti.IsOpenStripInvariantGraph.exists_lipschitzWith`: every invariant graph of a monotone
  twist map is Lipschitz.

## References

* M. R. Herman, *Sur les courbes invariantes par les difféomorphismes de l'anneau, Vol. 1*,
  Astérisque 103–104, 1983, Chapitre I, 2.2 and 5.2.
-/

public section

noncomputable section

open Function Set Filter Topology
open scoped NNReal

namespace TauCeti

/-- The slope `∂_yF₂ / ∂_yF₁` at `F p` of the image under a map `F` of the plane of the vertical
through `p`. -/
def verticalImageSlope (F : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  (fderiv ℝ F p (0, 1)).2 / (fderiv ℝ F p (0, 1)).1

theorem verticalImageSlope_def (F : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    verticalImageSlope F p = (fderiv ℝ F p (0, 1)).2 / (fderiv ℝ F p (0, 1)).1 := (rfl)

/-- The graph of `ψ` is an **invariant graph** of the map `F` of the strip `ℝ × J`: `ψ` is
continuous and `ℓ`-periodic with values in `J`, and `F` maps every point `(x, ψ x)` to a point of
the graph. -/
structure IsOpenStripInvariantGraph (ℓ : ℝ) (J : Set ℝ) (F : ℝ × ℝ → ℝ × ℝ) (ψ : ℝ → ℝ) : Prop where
  /-- `ψ` is continuous. -/
  continuous : Continuous ψ
  /-- `ψ` is `ℓ`-periodic. -/
  periodic : Periodic ψ ℓ
  /-- `ψ` takes values in `J`. -/
  mem (x : ℝ) : ψ x ∈ J
  /-- `F` maps the graph of `ψ` into itself. -/
  snd_apply (x : ℝ) : (F (x, ψ x)).2 = ψ (F (x, ψ x)).1

variable {ℓ : ℝ} {J : Set ℝ} {F : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} {ψ : ℝ → ℝ}

namespace IsOpenStripTwistLift

variable (hF : IsOpenStripTwistLift ℓ J F)
include hF

/-- The inverse of a twist lift on the open strip commutes with the deck translation. -/
theorem symm_apply_add_period (x : ℝ) {y : ℝ} (hy : y ∈ J) :
    F.symm (x + ℓ, y) = F.symm (x, y) + (ℓ, 0) := by
  have hq := hF.mapsTo_symm (mk_mem_prod (mem_univ x) hy)
  have hs (z : ℝ) : (z, y) ∈ F.target := hF.target_eq ▸ mk_mem_prod (mem_univ z) hy
  have hq' : F.symm (x, y) + (ℓ, 0) ∈ F.source := by
    rw [hF.source_eq]
    exact ⟨mem_univ _, by simpa using hq.2⟩
  refine F.injOn (F.map_target (hs _)) hq' ?_
  have h := hF.apply_add_period (F.symm (x, y)).1 _ hq.2
  rw [Prod.mk.eta, F.right_inv (hs x)] at h
  rw [F.right_inv (hs _), show F.symm (x, y) + (ℓ, 0) = ((F.symm (x, y)).1 + ℓ, (F.symm (x, y)).2)
    from Prod.ext rfl (add_zero _), h]
  simp

/-- `F` is continuous on the strip. -/
theorem continuousOn : ContinuousOn F (univ ×ˢ J) := hF.source_eq ▸ F.continuousOn

/-- A twist lift on the open strip is injective on the strip. -/
theorem injOn : InjOn F (univ ×ˢ J) := hF.source_eq ▸ F.injOn

end IsOpenStripTwistLift

namespace IsOpenStripInvariantGraph

variable (h : IsOpenStripInvariantGraph ℓ J F ψ)
include h

/-- The points of an invariant graph lie in the strip. -/
theorem mk_mem_strip (x : ℝ) : (x, ψ x) ∈ (univ ×ˢ J : Set (ℝ × ℝ)) := ⟨mem_univ x, h.mem x⟩

/-- `F` maps a point of an invariant graph to the point of the graph with the same abscissa. -/
theorem apply_eq (x : ℝ) : F (x, ψ x) = ((F (x, ψ x)).1, ψ (F (x, ψ x)).1) :=
  Prod.ext rfl (h.snd_apply x)

variable (hF : IsOpenStripTwistLift ℓ J F)
include hF

private theorem continuous_fst_apply : Continuous fun x ↦ (F (x, ψ x)).1 :=
  continuous_fst.comp (hF.continuousOn.comp_continuous (by have := h.continuous; fun_prop)
    h.mk_mem_strip)

private theorem fst_apply_add_period (x : ℝ) :
    (F (x + ℓ, ψ (x + ℓ))).1 = (F (x, ψ x)).1 + ℓ := by
  rw [h.periodic, hF.apply_add_period x _ (h.mem x), Prod.fst_add]

/-- The map that a twist lift induces on the abscissas of an invariant graph is onto. -/
theorem surjective_fst_apply : Surjective fun x ↦ (F (x, ψ x)).1 :=
  (h.continuous_fst_apply hF).surjective_of_forall_add_eq_add hF.period_pos.ne'
    (h.fst_apply_add_period hF)

/-- The map that a twist lift induces on the abscissas of an invariant graph is strictly
increasing. -/
theorem strictMono_fst_apply : StrictMono fun x ↦ (F (x, ψ x)).1 := by
  refine ((h.continuous_fst_apply hF).strictMono_of_inj fun x x' hx ↦ ?_).resolve_right
    fun hanti ↦ ?_
  · refine congrArg Prod.fst (hF.injOn (h.mk_mem_strip x) (h.mk_mem_strip x') ?_)
    rw [h.apply_eq x, h.apply_eq x', show (F (x, ψ x)).1 = (F (x', ψ x')).1 from hx]
  · have := hanti (lt_add_of_pos_right 0 hF.period_pos)
    simp only [h.fst_apply_add_period hF] at this
    linarith [hF.period_pos]

/-- A point of the strip mapped into an invariant graph is on the graph. -/
private theorem eq_of_snd_apply_eq {x y : ℝ} (hy : y ∈ J)
    (hxy : (F (x, y)).2 = ψ (F (x, y)).1) : y = ψ x := by
  obtain ⟨s, hs⟩ := h.surjective_fst_apply hF (F (x, y)).1
  simp only at hs
  have hp : (x, y) = (s, ψ s) := hF.injOn ⟨mem_univ x, hy⟩ (h.mk_mem_strip s) <| by
    rw [h.apply_eq, hs, ← hxy]
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  rfl

private theorem continuousOn_snd_sub (x : ℝ) :
    ContinuousOn (fun y ↦ (F (x, y)).2 - ψ (F (x, y)).1) J := by
  have hc : ContinuousOn (fun y ↦ F (x, y)) J :=
    hF.continuousOn.comp (by fun_prop) fun y hy ↦ ⟨mem_univ x, hy⟩
  exact (continuous_snd.comp_continuousOn hc).sub
    (h.continuous.comp_continuousOn (continuous_fst.comp_continuousOn hc))

/-- A twist lift maps the part of the strip above an invariant graph into itself. -/
private theorem lt_snd_apply {x y : ℝ} (hy : y ∈ J) (hxy : ψ x < y) :
    ψ (F (x, y)).1 < (F (x, y)).2 := by
  -- Some point above `(x, y)` is mapped above the maximum of `ψ`.
  obtain ⟨_, ⟨x₁, rfl⟩, hmax⟩ := (h.periodic.compact_of_continuous hF.period_pos.ne'
    h.continuous).exists_isGreatest (range_nonempty ψ)
  obtain ⟨d, hd, hdy⟩ := hF.upper_end _ (h.mem x₁)
  obtain ⟨y', hy', hyy'⟩ : ∃ y' ∈ J, max d y < y' :=
    nonempty_of_mem (inter_mem
      (mem_nhdsWithin_of_mem_nhds (hF.isOpen.mem_nhds (max_rec' (· ∈ J) hd hy)))
      (self_mem_nhdsWithin (s := Ioi (max d y))))
  have h1 : 0 < (F (x, y')).2 - ψ (F (x, y')).1 :=
    sub_pos.2 ((hmax (mem_range_self _)).trans_lt
      (hdy x y' hy' ((le_max_left _ _).trans_lt hyy')))
  by_contra! hle
  have hyy : y ≤ y' := (le_max_right _ _).trans hyy'.le
  have hsub : Icc y y' ⊆ J := hF.ordConnected.out hy hy'
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hyy ((h.continuousOn_snd_sub hF x).mono hsub)
    ⟨sub_nonpos.2 hle, h1.le⟩
  exact (hxy.trans_le hz.1).ne' (h.eq_of_snd_apply_eq hF (hsub hz) (sub_eq_zero.1 hz0))

/-- A twist lift maps the part of the strip below an invariant graph into itself. -/
private theorem snd_apply_lt {x y : ℝ} (hy : y ∈ J) (hxy : y < ψ x) :
    (F (x, y)).2 < ψ (F (x, y)).1 := by
  -- Some point below `(x, y)` is mapped below the minimum of `ψ`.
  obtain ⟨_, ⟨x₁, rfl⟩, hmin⟩ := (h.periodic.compact_of_continuous hF.period_pos.ne'
    h.continuous).exists_isLeast (range_nonempty ψ)
  obtain ⟨d, hd, hdy⟩ := hF.lower_end _ (h.mem x₁)
  obtain ⟨y', hy', hyy'⟩ : ∃ y' ∈ J, y' < min d y :=
    nonempty_of_mem (inter_mem
      (mem_nhdsWithin_of_mem_nhds (hF.isOpen.mem_nhds (min_rec' (· ∈ J) hd hy)))
      (self_mem_nhdsWithin (s := Iio (min d y))))
  have h1 : (F (x, y')).2 - ψ (F (x, y')).1 < 0 :=
    sub_neg.2 ((hdy x y' hy' (hyy'.trans_le (min_le_left _ _))).trans_le (hmin (mem_range_self _)))
  by_contra! hle
  have hyy : y' ≤ y := hyy'.le.trans (min_le_right _ _)
  have hsub : Icc y' y ⊆ J := hF.ordConnected.out hy' hy
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hyy ((h.continuousOn_snd_sub hF x).mono hsub)
    ⟨h1.le, sub_nonneg.2 hle⟩
  exact (hz.2.trans_lt hxy).ne (h.eq_of_snd_apply_eq hF (hsub hz) (sub_eq_zero.1 hz0))

/-- **The part above an invariant graph is invariant.** A point of the strip is above an invariant
graph exactly when its image is. -/
theorem lt_snd_apply_iff {x y : ℝ} (hy : y ∈ J) :
    ψ (F (x, y)).1 < (F (x, y)).2 ↔ ψ x < y := by
  refine ⟨fun hlt ↦ lt_of_not_ge fun hle ↦ ?_, h.lt_snd_apply hF hy⟩
  rcases hle.eq_or_lt with rfl | hlt'
  · exact hlt.ne' (h.snd_apply x)
  · exact hlt.asymm (h.snd_apply_lt hF hy hlt')

/-- **The part below an invariant graph is invariant.** A point of the strip is below an invariant
graph exactly when its image is. -/
theorem snd_apply_lt_iff {x y : ℝ} (hy : y ∈ J) :
    (F (x, y)).2 < ψ (F (x, y)).1 ↔ y < ψ x := by
  refine ⟨fun hlt ↦ lt_of_not_ge fun hle ↦ ?_, h.snd_apply_lt hF hy⟩
  rcases hle.eq_or_lt with rfl | hlt'
  · exact hlt.ne (h.snd_apply x)
  · exact hlt.asymm (h.lt_snd_apply hF hy hlt')

/-- The inverse of a twist lift maps an invariant graph into itself. -/
theorem symm_apply_eq (x : ℝ) : F.symm (F (x, ψ x)) = (x, ψ x) :=
  F.left_inv (hF.source_eq ▸ h.mk_mem_strip x)

/-- An invariant graph of a twist lift is an invariant graph of its inverse. -/
protected theorem symm : IsOpenStripInvariantGraph ℓ J F.symm ψ where
  continuous := h.continuous
  periodic := h.periodic
  mem := h.mem
  snd_apply x := by
    obtain ⟨s, rfl⟩ := h.surjective_fst_apply hF x
    rw [← h.apply_eq s, h.symm_apply_eq hF s]

/-- Let `(x, w)` be a point of the strip below an invariant graph. Then its preimage lies below the
graph, and on the right of the preimage of `(x, ψ x)`. -/
theorem symm_apply_of_lt {x w : ℝ} (hw : w ∈ J) (hxw : w < ψ x) :
    (F.symm (x, w)).2 < ψ (F.symm (x, w)).1 ∧ (F.symm (x, ψ x)).1 < (F.symm (x, w)).1 := by
  have hq := hF.mapsTo_symm (mk_mem_prod (mem_univ x) hw)
  have hFq : F ((F.symm (x, w)).1, (F.symm (x, w)).2) = (x, w) :=
    F.right_inv (hF.target_eq ▸ mk_mem_prod (mem_univ x) hw)
  have hlt : (F.symm (x, w)).2 < ψ (F.symm (x, w)).1 := by
    rw [← h.snd_apply_lt_iff hF hq.2, hFq]
    exact hxw
  refine ⟨hlt, (h.strictMono_fst_apply hF).lt_iff_lt.1 ?_⟩
  have hx : F ((F.symm (x, ψ x)).1, ψ (F.symm (x, ψ x)).1) = (x, ψ x) := by
    rw [← (h.symm hF).snd_apply x]
    exact F.right_inv (hF.target_eq ▸ h.mk_mem_strip x)
  have := hF.strictMonoOn_fst (F.symm (x, w)).1 hq.2 (h.mem _) hlt
  simp only [hFq] at this
  simpa only [hx] using this

end IsOpenStripInvariantGraph

/-- The restriction of a differentiable map of the plane to a vertical. -/
private theorem hasDerivAt_vertical {G : ℝ × ℝ → ℝ × ℝ} {x y : ℝ}
    (hG : DifferentiableAt ℝ G (x, y)) :
    HasDerivAt (fun y ↦ (G (x, y)).1) (fderiv ℝ G (x, y) (0, 1)).1 y ∧
      HasDerivAt (fun y ↦ (G (x, y)).2) (fderiv ℝ G (x, y) (0, 1)).2 y := by
  have h : HasDerivAt (fun y ↦ G (x, y)) (fderiv ℝ G (x, y) (0, 1)) y :=
    hG.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  exact ⟨h.fst, h.snd⟩

namespace IsMonotoneTwistMap

variable (hF : IsMonotoneTwistMap ℓ J F)
include hF

/-- A monotone twist map is differentiable at the points of the strip. -/
theorem differentiableAt {p : ℝ × ℝ} (hp : p ∈ (univ ×ˢ J : Set (ℝ × ℝ))) :
    DifferentiableAt ℝ F p :=
  (hF.contDiffOn.differentiableOn one_ne_zero).differentiableAt (hF.isOpen_strip.mem_nhds hp)

/-- The inverse of a monotone twist map is differentiable at the points of the strip. -/
theorem differentiableAt_symm {p : ℝ × ℝ} (hp : p ∈ (univ ×ˢ J : Set (ℝ × ℝ))) :
    DifferentiableAt ℝ F.symm p :=
  (hF.contDiffOn_symm.differentiableOn one_ne_zero).differentiableAt (hF.isOpen_strip.mem_nhds hp)

/-- The images of the verticals under the inverse of a monotone twist map are nowhere vertical. -/
theorem fderiv_symm_fst_ne_zero {p : ℝ × ℝ} (hp : p ∈ (univ ×ˢ J : Set (ℝ × ℝ))) :
    (fderiv ℝ F.symm p (0, 1)).1 ≠ 0 := by
  intro h0
  have hq := hF.mapsTo_symm hp
  have hinv : F ∘ F.symm =ᶠ[𝓝 p] id := F.eventually_right_inverse (hF.target_eq ▸ hp)
  have hid : (fderiv ℝ F (F.symm p)).comp (fderiv ℝ F.symm p) = ContinuousLinearMap.id ℝ _ := by
    rw [← fderiv_comp p (hF.differentiableAt hq) (hF.differentiableAt_symm hp), hinv.fderiv_eq,
      fderiv_id]
  have h1 := congrArg (fun L ↦ L (0, 1)) hid
  set v := fderiv ℝ F.symm p (0, 1)
  have hv : v = v.2 • ((0, 1) : ℝ × ℝ) := Prod.ext (by simp [h0]) (by simp)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
  change fderiv ℝ F (F.symm p) v = _ at h1
  rw [hv, map_smul] at h1
  have h2 : v.2 * (fderiv ℝ F (F.symm p) (0, 1)).1 = 0 := congrArg Prod.fst h1
  have h3 : v.2 * (fderiv ℝ F (F.symm p) (0, 1)).2 = 1 := congrArg Prod.snd h1
  rcases mul_eq_zero.1 h2 with h2 | h2
  · simp [h2] at h3
  · exact (hF.fderiv_fst_pos _ hq).ne' h2

/-- Along an invariant graph, the slope of the image of the vertical under a monotone twist map is
continuous and periodic, hence bounded. -/
private theorem exists_forall_abs_verticalImageSlope_le {G : ℝ × ℝ → ℝ × ℝ}
    (hG : ContDiffOn ℝ 1 G (univ ×ˢ J)) (hGd : ∀ x, ∀ y ∈ J, G (x + ℓ, y) = G (x, y) + (ℓ, 0))
    (hG0 : ∀ p ∈ (univ ×ˢ J : Set (ℝ × ℝ)), (fderiv ℝ G p (0, 1)).1 ≠ 0)
    (hψ : Continuous ψ) (hper : Periodic ψ ℓ) (hJ : ∀ x, ψ x ∈ J) :
    ∃ K : ℝ, ∀ x, |verticalImageSlope G (x, ψ x)| ≤ K := by
  have hmem (x : ℝ) : (x, ψ x) ∈ (univ ×ˢ J : Set (ℝ × ℝ)) := ⟨mem_univ x, hJ x⟩
  have hc : Continuous fun x ↦ fderiv ℝ G (x, ψ x) ((0, 1) : ℝ × ℝ) :=
    ((hG.continuousOn_fderiv_of_isOpen hF.isOpen_strip le_rfl).comp_continuous
      (by fun_prop) hmem).clm_apply continuous_const
  have hcont : Continuous fun x ↦ |verticalImageSlope G (x, ψ x)| :=
    ((continuous_snd.comp hc).div (continuous_fst.comp hc) fun x ↦ hG0 _ (hmem x)).abs
  have hperiodic : Periodic (fun x ↦ |verticalImageSlope G (x, ψ x)|) ℓ := fun x ↦ by
    have hfd : fderiv ℝ G ((x, ψ x) + (ℓ, 0)) = fderiv ℝ G (x, ψ x) := by
      refine fderiv_add_eq_of_eventually_apply_add_eq_add (d := (ℓ, 0)) ?_
      filter_upwards [hF.isOpen_strip.mem_nhds (hmem x)] with q hq
      rw [show q + (ℓ, 0) = (q.1 + ℓ, q.2) from Prod.ext rfl (add_zero _)]
      exact hGd q.1 q.2 hq.2
    have he : ((x + ℓ, ψ (x + ℓ)) : ℝ × ℝ) = (x, ψ x) + (ℓ, 0) :=
      Prod.ext rfl (by simp [hper x])
    simp only [verticalImageSlope_def, he, hfd]
  obtain ⟨K, hK⟩ := (hperiodic.compact_of_continuous hF.period_pos.ne' hcont).bddAbove
  exact ⟨K, fun x ↦ hK (mem_range_self x)⟩

end IsMonotoneTwistMap

namespace IsOpenStripInvariantGraph

variable (h : IsOpenStripInvariantGraph ℓ J F ψ) (hF : IsMonotoneTwistMap ℓ J F)
include h hF

/-- **The upper bound for the slope of an invariant graph.** At the image of a point `q` of an
invariant graph of a monotone twist map, the lower right Dini derivative is at most the slope of the
image of the vertical through `q`. -/
theorem lowerRightDini_le (x : ℝ) :
    Real.lowerRightDini ψ (F (x, ψ x)).1 ≤ (verticalImageSlope F (x, ψ x) : EReal) := by
  have hstrip := hF.toIsOpenStripTwistLift
  obtain ⟨hT, hW⟩ := hasDerivAt_vertical (hF.differentiableAt (h.mk_mem_strip x))
  have hJ : ∀ᶠ y in 𝓝[>] (ψ x), y ∈ J :=
    mem_nhdsWithin_of_mem_nhds (hF.isOpen.mem_nhds (h.mem x))
  exact Real.lowerRightDini_le_div_of_curve (nhdsWithin_mono _ fun y hy ↦ ne_of_gt hy) hT hW
    (hF.fderiv_fst_pos _ (h.mk_mem_strip x)).ne' (h.snd_apply x).symm
    ((hJ.and self_mem_nhdsWithin).mono fun y hy ↦ hF.strictMonoOn_fst x (h.mem x) hy.1 hy.2)
    ((hJ.and self_mem_nhdsWithin).mono fun y hy ↦ ((h.lt_snd_apply_iff hstrip hy.1).2 hy.2).le)

/-- **The lower bound for the slope of an invariant graph.** At the preimage of a point `q` of an
invariant graph of a monotone twist map, the upper right Dini derivative is at least the slope of
the image under the inverse of the vertical through `q`. -/
theorem le_upperRightDini (x : ℝ) :
    (verticalImageSlope F.symm (x, ψ x) : EReal) ≤ Real.upperRightDini ψ (F.symm (x, ψ x)).1 := by
  have hstrip := hF.toIsOpenStripTwistLift
  obtain ⟨hT, hW⟩ := hasDerivAt_vertical (hF.differentiableAt_symm (h.mk_mem_strip x))
  have hJ : ∀ᶠ y in 𝓝[<] (ψ x), y ∈ J :=
    mem_nhdsWithin_of_mem_nhds (hF.isOpen.mem_nhds (h.mem x))
  exact Real.div_le_upperRightDini_of_curve (nhdsWithin_mono _ fun y hy ↦ ne_of_lt hy) hT hW
    (hF.fderiv_symm_fst_ne_zero (h.mk_mem_strip x)) ((h.symm hstrip).snd_apply x).symm
    ((hJ.and self_mem_nhdsWithin).mono fun y hy ↦ (h.symm_apply_of_lt hstrip hy.1 hy.2).2)
    ((hJ.and self_mem_nhdsWithin).mono fun y hy ↦ (h.symm_apply_of_lt hstrip hy.1 hy.2).1.le)

/-- **Invariant graphs are Lipschitz, with explicit constant.** An invariant graph of a monotone
twist map `F` is `K`-Lipschitz as soon as, at its points, the slopes of the images of the verticals
under `F` are at most `K` and those under `F⁻¹` are at least `-K`. -/
theorem lipschitzWith_of_forall_le {K : ℝ≥0} (hK : ∀ x, verticalImageSlope F (x, ψ x) ≤ K)
    (hK' : ∀ x, -(K : ℝ) ≤ verticalImageSlope F.symm (x, ψ x)) : LipschitzWith K ψ := by
  have hstrip := hF.toIsOpenStripTwistLift
  refine Real.lipschitzWith_of_rightDini h.continuous (fun x ↦ ?_) fun x ↦ ?_
  · have := (EReal.coe_le_coe_iff.2 (hK' (F (x, ψ x)).1)).trans (h.le_upperRightDini hF _)
    rwa [← h.apply_eq, h.symm_apply_eq hstrip] at this
  · obtain ⟨s, rfl⟩ := h.surjective_fst_apply hstrip x
    exact (h.lowerRightDini_le hF s).trans (EReal.coe_le_coe_iff.2 (hK s))

/-- An invariant graph of a monotone twist map `F` is `K`-Lipschitz for every bound `K` of the
absolute values of the slopes `∂_yF₂ / ∂_yF₁` and `∂_y(F⁻¹)₂ / ∂_y(F⁻¹)₁` at the points of the
graph (Herman, Chapitre I, 2.2). -/
theorem lipschitzWith_of_abs_le {K : ℝ≥0} (hK : ∀ x, |verticalImageSlope F (x, ψ x)| ≤ K)
    (hK' : ∀ x, |verticalImageSlope F.symm (x, ψ x)| ≤ K) : LipschitzWith K ψ :=
  h.lipschitzWith_of_forall_le hF (fun x ↦ (abs_le.1 (hK x)).2) fun x ↦ (abs_le.1 (hK' x)).1

/-- **Invariant graphs of monotone twist maps are Lipschitz.** -/
theorem exists_lipschitzWith : ∃ K, LipschitzWith K ψ := by
  obtain ⟨K₁, h₁⟩ := hF.exists_forall_abs_verticalImageSlope_le hF.contDiffOn hF.apply_add_period
    (fun p hp ↦ (hF.fderiv_fst_pos p hp).ne') h.continuous h.periodic h.mem
  obtain ⟨K₂, h₂⟩ := hF.exists_forall_abs_verticalImageSlope_le hF.contDiffOn_symm
    (fun x _ hy ↦ hF.symm_apply_add_period x hy) (fun _ hp ↦ hF.fderiv_symm_fst_ne_zero hp)
    h.continuous h.periodic h.mem
  exact ⟨(max K₁ K₂).toNNReal, h.lipschitzWith_of_abs_le hF
    (fun x ↦ (h₁ x).trans ((le_max_left _ _).trans (Real.le_coe_toNNReal _)))
    fun x ↦ (h₂ x).trans ((le_max_right _ _).trans (Real.le_coe_toNNReal _))⟩

end IsOpenStripInvariantGraph

end TauCeti
