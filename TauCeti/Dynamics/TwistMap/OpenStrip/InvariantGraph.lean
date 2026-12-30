/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Instances.AddCircle.Defs
public import TauCeti.Analysis.Real.DiniDeriv
public import TauCeti.Dynamics.TwistMap.OpenStrip.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Real.MonotoneOfDini
import TauCeti.Topology.Instances.AddCircle.Annulus
import TauCeti.Topology.Instances.Real.Periodic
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
preserves the ends of the strip. The image under `F` of the upward vertical through a point `q` of
the graph starts at `F q` and goes to the right, above the graph. So on the right of `F q` the graph
lies below this image, and its slope there is at most `∂_yF₂ / ∂_yF₁`. The image under `F⁻¹` of the
downward vertical through `q` starts at `F⁻¹ q` and goes to the right, below the graph, which gives
the lower bound.

## Main definitions

* `TauCeti.IsOpenStripInvariantGraph ℓ J F ψ`: the graph of `ψ : ℝ → J` is invariant under `F`.
* `TauCeti.verticalImageSlope F p`: the slope at `F p` of the image under `F` of the vertical
  through `p`.

## Main results

* `TauCeti.verticalImageSlope_eq_deriv_div_deriv`: this slope is the ratio of the partial
  derivatives of the coordinates of `F` along the vertical.
* `TauCeti.isOpenStripInvariantGraph_iff_mapsTo`: for a map `f` of `AddCircle ℓ × ℝ` with lift `F`,
  the graph of a function on `AddCircle ℓ` is mapped into itself by `f` exactly when its lift is an
  invariant graph of `F`.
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

/-- Where `F` is differentiable, `verticalImageSlope F (x, y)` is the ratio `∂_yF₂ / ∂_yF₁` of the
partial derivatives of the coordinates of `F` along the vertical. -/
theorem verticalImageSlope_eq_deriv_div_deriv {F : ℝ × ℝ → ℝ × ℝ} {x y : ℝ}
    (hF : DifferentiableAt ℝ F (x, y)) :
    verticalImageSlope F (x, y) =
      deriv (fun t ↦ (F (x, t)).2) y / deriv (fun t ↦ (F (x, t)).1) y := by
  rw [verticalImageSlope_def, (hasDerivAt_fst_slice_right hF).deriv,
    (hasDerivAt_snd_slice_right hF).deriv]

/-- If `F (q + c) = F q + d` for all `q` near `p`, the slopes of the images of the verticals through
`p + c` and through `p` are equal. For `c = d = (ℓ, 0)` this is the invariance of the slope under
the translation by `ℓ`, for a map commuting with this translation near `p`. -/
theorem verticalImageSlope_add_eq_of_eventually_apply_add_eq_add {F : ℝ × ℝ → ℝ × ℝ}
    {p c d : ℝ × ℝ} (h : ∀ᶠ q in 𝓝 p, F (q + c) = F q + d) :
    verticalImageSlope F (p + c) = verticalImageSlope F p := by
  simp only [verticalImageSlope_def, fderiv_add_eq_of_eventually_apply_add_eq_add h]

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

/-- Let `F` be a lift of the map `f` of `AddCircle ℓ × ℝ` at the points over the graph of a
continuous function `ψ : AddCircle ℓ → J`. The lift of `ψ` to `ℝ` is an invariant graph of `F`
exactly when `f` maps the graph of `ψ` into itself. -/
theorem isOpenStripInvariantGraph_iff_mapsTo {ℓ : ℝ} {J : Set ℝ} {F : ℝ × ℝ → ℝ × ℝ}
    {f : AddCircle ℓ × ℝ → AddCircle ℓ × ℝ} {ψ : AddCircle ℓ → J} (hψ : Continuous ψ)
    (hf : ∀ x : ℝ, f ((x : AddCircle ℓ), ψ x) =
      (((F (x, ψ x)).1 : AddCircle ℓ), (F (x, ψ x)).2)) :
    IsOpenStripInvariantGraph ℓ J F (fun x ↦ ψ (x : AddCircle ℓ)) ↔
      MapsTo f {z | z.2 = (ψ z.1 : ℝ)} {z | z.2 = (ψ z.1 : ℝ)} := by
  rw [mapsTo_graph_iff_of_lift (ψ := fun θ ↦ (ψ θ : ℝ)) hf]
  exact ⟨fun h ↦ h.snd_apply, fun h ↦ ⟨continuous_subtypeVal.comp
    (hψ.comp (AddCircle.continuous_mk' ℓ)), fun x ↦ by rw [AddCircle.coe_add_period],
    fun x ↦ (ψ x).property, h⟩⟩

variable {ℓ : ℝ} {J : Set ℝ} {F : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} {ψ : ℝ → ℝ}

namespace IsOpenStripInvariantGraph

variable (h : IsOpenStripInvariantGraph ℓ J F ψ)
include h

/-- The points of an invariant graph lie in the strip. -/
theorem mk_mem_strip (x : ℝ) : (x, ψ x) ∈ (univ ×ˢ J : Set (ℝ × ℝ)) := ⟨mem_univ x, h.mem x⟩

/-- `F` maps a point of an invariant graph to a point of the graph: `F (x, ψ x)` is the point of the
graph over its own abscissa `(F (x, ψ x)).1`. -/
theorem apply_eq (x : ℝ) : F (x, ψ x) = ((F (x, ψ x)).1, ψ (F (x, ψ x)).1) :=
  Prod.ext rfl (h.snd_apply x)

variable (hF : IsOpenStripTwistLift ℓ J F)
include hF

/-- The map that a twist lift induces on the abscissas of an invariant graph is continuous. -/
theorem continuous_fst_apply : Continuous fun x ↦ (F (x, ψ x)).1 :=
  continuous_fst.comp (hF.continuousOn.comp_continuous (by have := h.continuous; fun_prop)
    h.mk_mem_strip)

/-- The map that a twist lift induces on the abscissas of an invariant graph commutes with the
translation by `ℓ`. -/
theorem fst_apply_add_period (x : ℝ) :
    (F (x + ℓ, ψ (x + ℓ))).1 = (F (x, ψ x)).1 + ℓ := by
  rw [h.periodic, hF.apply_add_period x _ (h.mem x), Prod.fst_add]

/-- The map that a twist lift induces on the abscissas of an invariant graph is onto. -/
theorem surjective_fst_apply : Surjective fun x ↦ (F (x, ψ x)).1 :=
  (h.continuous_fst_apply hF).surjective_of_forall_add_eq_add hF.period_pos.ne'
    (h.fst_apply_add_period hF)

/-- The map that a twist lift induces on the abscissas of an invariant graph is strictly
increasing. -/
theorem strictMono_fst_apply : StrictMono fun x ↦ (F (x, ψ x)).1 := by
  refine (h.continuous_fst_apply hF).strictMono_of_inj_of_lt (fun x x' hx ↦ ?_)
    (lt_add_of_pos_right 0 hF.period_pos) ?_
  · refine congrArg Prod.fst (hF.injOn (h.mk_mem_strip x) (h.mk_mem_strip x') ?_)
    rw [h.apply_eq x, h.apply_eq x', show (F (x, ψ x)).1 = (F (x', ψ x')).1 from hx]
  · rw [h.fst_apply_add_period hF]
    exact lt_add_of_pos_right _ hF.period_pos

/-- A point of the strip mapped into an invariant graph is on the graph. -/
private theorem eq_of_snd_apply_eq {x y : ℝ} (hy : y ∈ J)
    (hxy : (F (x, y)).2 = ψ (F (x, y)).1) : y = ψ x := by
  obtain ⟨s, hs⟩ := h.surjective_fst_apply hF (F (x, y)).1
  simp only at hs
  have hp : (x, y) = (s, ψ s) := hF.injOn ⟨mem_univ x, hy⟩ (h.mk_mem_strip s) <| by
    rw [h.apply_eq, hs, ← hxy]
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  rfl

/-- If `F` maps the lower end of a vertical segment of the strip on or below an invariant graph and
the upper end on or above it, then the segment meets the graph. -/
private theorem mem_Icc_of_snd_apply_le_of_le_snd_apply {x a b : ℝ} (ha : a ∈ J) (hb : b ∈ J)
    (hab : a ≤ b) (hFa : (F (x, a)).2 ≤ ψ (F (x, a)).1) (hFb : ψ (F (x, b)).1 ≤ (F (x, b)).2) :
    ψ x ∈ Icc a b := by
  have hsub : Icc a b ⊆ J := hF.ordConnected.out ha hb
  have hc : ContinuousOn (fun y ↦ F (x, y)) (Icc a b) :=
    hF.continuousOn.comp (by fun_prop) fun y hy ↦ ⟨mem_univ x, hsub hy⟩
  obtain ⟨z, hz, hFz⟩ := isPreconnected_Icc.intermediate_value₂ (left_mem_Icc.2 hab)
    (right_mem_Icc.2 hab) (continuous_snd.comp_continuousOn hc)
    (h.continuous.comp_continuousOn (continuous_fst.comp_continuousOn hc)) hFa hFb
  exact h.eq_of_snd_apply_eq hF (hsub hz) hFz ▸ hz

/-- A twist lift maps the part of the strip above an invariant graph into itself. -/
private theorem lt_snd_apply {x y : ℝ} (hy : y ∈ J) (hxy : ψ x < y) :
    ψ (F (x, y)).1 < (F (x, y)).2 := by
  -- Some point above `(x, y)` is mapped above the maximum of `ψ`.
  obtain ⟨_, ⟨x₁, rfl⟩, hmax⟩ := (h.periodic.compact_of_continuous hF.period_pos.ne'
    h.continuous).exists_isGreatest (range_nonempty ψ)
  obtain ⟨d, hd, hdy⟩ := hF.upper_end _ (h.mem x₁)
  obtain ⟨y', hyy', hy'⟩ := (hF.isOpen.eventually_mem (max_rec' (· ∈ J) hd hy)).exists_gt
  have h1 : ψ (F (x, y')).1 < (F (x, y')).2 :=
    (hmax (mem_range_self _)).trans_lt (hdy x y' hy' ((le_max_left _ _).trans_lt hyy'))
  by_contra! hle
  exact hxy.not_ge (h.mem_Icc_of_snd_apply_le_of_le_snd_apply hF hy hy'
    ((le_max_right _ _).trans hyy'.le) hle h1.le).1

/-- A twist lift maps the part of the strip below an invariant graph into itself. -/
private theorem snd_apply_lt {x y : ℝ} (hy : y ∈ J) (hxy : y < ψ x) :
    (F (x, y)).2 < ψ (F (x, y)).1 := by
  -- Some point below `(x, y)` is mapped below the minimum of `ψ`.
  obtain ⟨_, ⟨x₁, rfl⟩, hmin⟩ := (h.periodic.compact_of_continuous hF.period_pos.ne'
    h.continuous).exists_isLeast (range_nonempty ψ)
  obtain ⟨d, hd, hdy⟩ := hF.lower_end _ (h.mem x₁)
  obtain ⟨y', hyy', hy'⟩ := (hF.isOpen.eventually_mem (min_rec' (· ∈ J) hd hy)).exists_lt
  have h1 : (F (x, y')).2 < ψ (F (x, y')).1 :=
    (hdy x y' hy' (hyy'.trans_le (min_le_left _ _))).trans_le (hmin (mem_range_self _))
  by_contra! hle
  exact hxy.not_ge (h.mem_Icc_of_snd_apply_le_of_le_snd_apply hF hy' hy
    (hyy'.le.trans (min_le_right _ _)) h1.le hle).2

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

/-- On an invariant graph, the inverse of a twist lift undoes `F`: `F⁻¹ (F (x, ψ x)) = (x, ψ x)`. -/
theorem symm_apply_apply (x : ℝ) : F.symm (F (x, ψ x)) = (x, ψ x) :=
  F.left_inv (hF.source_eq ▸ h.mk_mem_strip x)

/-- An invariant graph of a twist lift is an invariant graph of its inverse. -/
protected theorem symm : IsOpenStripInvariantGraph ℓ J F.symm ψ where
  continuous := h.continuous
  periodic := h.periodic
  mem := h.mem
  snd_apply x := by
    obtain ⟨s, rfl⟩ := h.surjective_fst_apply hF x
    rw [← h.apply_eq s, h.symm_apply_apply hF s]

/-- A point of the strip is above an invariant graph of a twist lift exactly when its image under
the inverse is. -/
theorem lt_snd_symm_apply_iff {x w : ℝ} (hw : w ∈ J) :
    ψ (F.symm (x, w)).1 < (F.symm (x, w)).2 ↔ ψ x < w := by
  have hp : (x, w) ∈ (univ ×ˢ J : Set (ℝ × ℝ)) := ⟨mem_univ x, hw⟩
  rw [← h.lt_snd_apply_iff hF (hF.mapsTo_symm hp).2, Prod.mk.eta,
    F.right_inv (hF.target_eq ▸ hp)]

/-- A point of the strip is below an invariant graph of a twist lift exactly when its image under
the inverse is. -/
theorem snd_symm_apply_lt_iff {x w : ℝ} (hw : w ∈ J) :
    (F.symm (x, w)).2 < ψ (F.symm (x, w)).1 ↔ w < ψ x := by
  have hp : (x, w) ∈ (univ ×ˢ J : Set (ℝ × ℝ)) := ⟨mem_univ x, hw⟩
  rw [← h.snd_apply_lt_iff hF (hF.mapsTo_symm hp).2, Prod.mk.eta,
    F.right_inv (hF.target_eq ▸ hp)]

/-- The inverse of a twist lift maps a point `(x, w)` of the strip below an invariant graph to the
right of the preimage of the point `(x, ψ x)` of the graph. -/
private theorem fst_symm_apply_lt_fst_symm_apply {x w : ℝ} (hw : w ∈ J) (hxw : w < ψ x) :
    (F.symm (x, ψ x)).1 < (F.symm (x, w)).1 := by
  have hp : (x, w) ∈ (univ ×ˢ J : Set (ℝ × ℝ)) := ⟨mem_univ x, hw⟩
  have hFq : F ((F.symm (x, w)).1, (F.symm (x, w)).2) = (x, w) :=
    F.right_inv (hF.target_eq ▸ hp)
  have hx : F ((F.symm (x, ψ x)).1, ψ (F.symm (x, ψ x)).1) = (x, ψ x) := by
    rw [← (h.symm hF).snd_apply x]
    exact F.right_inv (hF.target_eq ▸ h.mk_mem_strip x)
  refine (h.strictMono_fst_apply hF).lt_iff_lt.1 ?_
  have := hF.strictMonoOn_fst (F.symm (x, w)).1 (hF.mapsTo_symm hp).2 (h.mem _)
    ((h.snd_symm_apply_lt_iff hF hw).2 hxw)
  simp only [hFq] at this
  simpa only [hx] using this

end IsOpenStripInvariantGraph

/-- Let `G` be a `C¹` map of the open strip `ℝ × J` which commutes with the translation by `ℓ ≠ 0`
and maps no vertical to a curve with a vertical tangent. Along the graph of a continuous
`ℓ`-periodic function with values in `J`, the slope of the image of the vertical under `G` is
continuous and periodic, hence bounded. -/
private theorem exists_forall_abs_verticalImageSlope_le {G : ℝ × ℝ → ℝ × ℝ} (hJ : IsOpen J)
    (hℓ : ℓ ≠ 0)
    (hG : ContDiffOn ℝ 1 G (univ ×ˢ J)) (hGd : ∀ x, ∀ y ∈ J, G (x + ℓ, y) = G (x, y) + (ℓ, 0))
    (hG0 : ∀ p ∈ (univ ×ˢ J : Set (ℝ × ℝ)), (fderiv ℝ G p (0, 1)).1 ≠ 0)
    (hψ : Continuous ψ) (hper : Periodic ψ ℓ) (hψJ : ∀ x, ψ x ∈ J) :
    ∃ K : ℝ, ∀ x, |verticalImageSlope G (x, ψ x)| ≤ K := by
  have hstrip : IsOpen (univ ×ˢ J : Set (ℝ × ℝ)) := isOpen_univ.prod hJ
  have hmem (x : ℝ) : (x, ψ x) ∈ (univ ×ˢ J : Set (ℝ × ℝ)) := ⟨mem_univ x, hψJ x⟩
  have hc : Continuous fun x ↦ fderiv ℝ G (x, ψ x) ((0, 1) : ℝ × ℝ) :=
    ((hG.continuousOn_fderiv_of_isOpen hstrip le_rfl).comp_continuous
      (by fun_prop) hmem).clm_apply continuous_const
  have hcont : Continuous fun x ↦ verticalImageSlope G (x, ψ x) :=
    (continuous_snd.comp hc).div (continuous_fst.comp hc) fun x ↦ hG0 _ (hmem x)
  have hperiodic : Periodic (fun x ↦ verticalImageSlope G (x, ψ x)) ℓ := fun x ↦ by
    have he : ((x + ℓ, ψ (x + ℓ)) : ℝ × ℝ) = (x, ψ x) + (ℓ, 0) :=
      Prod.ext rfl (by simp [hper x])
    simp only [he]
    refine verticalImageSlope_add_eq_of_eventually_apply_add_eq_add (d := (ℓ, 0)) ?_
    filter_upwards [hstrip.mem_nhds (hmem x)] with q hq
    rw [show q + (ℓ, 0) = (q.1 + ℓ, q.2) from Prod.ext rfl (add_zero _)]
    exact hGd q.1 q.2 hq.2
  simpa only [Real.norm_eq_abs] using hperiodic.exists_forall_norm_le hℓ hcont

namespace IsOpenStripInvariantGraph

variable (h : IsOpenStripInvariantGraph ℓ J F ψ) (hF : IsMonotoneTwistMap ℓ J F)
include h hF

/-- **The upper bound for the slope of an invariant graph.** At the image of a point `q` of an
invariant graph of a monotone twist map, the lower right Dini derivative is at most the slope of the
image of the vertical through `q`. -/
theorem lowerRightDini_le_verticalImageSlope (x : ℝ) :
    Real.lowerRightDini ψ (F (x, ψ x)).1 ≤ (verticalImageSlope F (x, ψ x) : EReal) := by
  have hstrip := hF.toIsOpenStripTwistLift
  have hd := hF.differentiableAt (h.mk_mem_strip x)
  have hJ : ∀ᶠ y in 𝓝[>] (ψ x), y ∈ J :=
    mem_nhdsWithin_of_mem_nhds (hF.isOpen.mem_nhds (h.mem x))
  exact Real.lowerRightDini_le_div_of_curve nhdsWithin_le_nhds
    (hasDerivAt_fst_slice_right hd) (hasDerivAt_snd_slice_right hd)
    (hF.fderiv_fst_pos _ (h.mk_mem_strip x)).ne' (h.snd_apply x).symm
    ((hJ.and self_mem_nhdsWithin).mono fun y hy ↦ hF.strictMonoOn_fst x (h.mem x) hy.1 hy.2)
    ((hJ.and self_mem_nhdsWithin).mono fun y hy ↦ ((h.lt_snd_apply_iff hstrip hy.1).2 hy.2).le)

/-- **The lower bound for the slope of an invariant graph.** At the preimage of a point `q` of an
invariant graph of a monotone twist map, the upper right Dini derivative is at least the slope of
the image under the inverse of the vertical through `q`. -/
theorem verticalImageSlope_symm_le_upperRightDini (x : ℝ) :
    (verticalImageSlope F.symm (x, ψ x) : EReal) ≤ Real.upperRightDini ψ (F.symm (x, ψ x)).1 := by
  have hstrip := hF.toIsOpenStripTwistLift
  have hd := hF.differentiableAt_symm (h.mk_mem_strip x)
  have hJ : ∀ᶠ y in 𝓝[<] (ψ x), y ∈ J :=
    mem_nhdsWithin_of_mem_nhds (hF.isOpen.mem_nhds (h.mem x))
  exact Real.div_le_upperRightDini_of_curve nhdsWithin_le_nhds
    (hasDerivAt_fst_slice_right hd) (hasDerivAt_snd_slice_right hd)
    (hF.fderiv_symm_fst_ne_zero (h.mk_mem_strip x)) ((h.symm hstrip).snd_apply x).symm
    ((hJ.and self_mem_nhdsWithin).mono fun y hy ↦
      h.fst_symm_apply_lt_fst_symm_apply hstrip hy.1 hy.2)
    ((hJ.and self_mem_nhdsWithin).mono fun y hy ↦
      ((h.snd_symm_apply_lt_iff hstrip hy.1).2 hy.2).le)

/-- **Invariant graphs are Lipschitz, with explicit constant.** An invariant graph of a monotone
twist map `F` is `K`-Lipschitz as soon as, at its points, the slopes of the images of the verticals
under `F` are at most `K` and those under `F⁻¹` are at least `-K`. -/
theorem lipschitzWith_of_forall_le {K : ℝ≥0} (hK : ∀ x, verticalImageSlope F (x, ψ x) ≤ K)
    (hK' : ∀ x, -(K : ℝ) ≤ verticalImageSlope F.symm (x, ψ x)) : LipschitzWith K ψ := by
  have hstrip := hF.toIsOpenStripTwistLift
  refine Real.lipschitzWith_of_rightDini h.continuous (fun x ↦ ?_) fun x ↦ ?_
  · have := (EReal.coe_le_coe_iff.2 (hK' (F (x, ψ x)).1)).trans
      (h.verticalImageSlope_symm_le_upperRightDini hF _)
    rwa [← h.apply_eq, h.symm_apply_apply hstrip] at this
  · obtain ⟨s, rfl⟩ := h.surjective_fst_apply hstrip x
    exact (h.lowerRightDini_le_verticalImageSlope hF s).trans (EReal.coe_le_coe_iff.2 (hK s))

/-- An invariant graph of a monotone twist map `F` is `K`-Lipschitz for every bound `K` of the
absolute values of the slopes `∂_yF₂ / ∂_yF₁` and `∂_y(F⁻¹)₂ / ∂_y(F⁻¹)₁` at the points of the
graph (Herman, Chapitre I, 2.2). -/
theorem lipschitzWith_of_abs_le {K : ℝ≥0} (hK : ∀ x, |verticalImageSlope F (x, ψ x)| ≤ K)
    (hK' : ∀ x, |verticalImageSlope F.symm (x, ψ x)| ≤ K) : LipschitzWith K ψ :=
  h.lipschitzWith_of_forall_le hF (fun x ↦ (abs_le.1 (hK x)).2) fun x ↦ (abs_le.1 (hK' x)).1

/-- **Invariant graphs of monotone twist maps are Lipschitz.** -/
theorem exists_lipschitzWith : ∃ K, LipschitzWith K ψ := by
  obtain ⟨K₁, h₁⟩ := exists_forall_abs_verticalImageSlope_le hF.isOpen hF.period_pos.ne'
    hF.contDiffOn hF.apply_add_period (fun p hp ↦ (hF.fderiv_fst_pos p hp).ne')
    h.continuous h.periodic h.mem
  obtain ⟨K₂, h₂⟩ := exists_forall_abs_verticalImageSlope_le hF.isOpen hF.period_pos.ne'
    hF.contDiffOn_symm (fun x _ hy ↦ hF.symm_apply_add_period x hy)
    (fun _ hp ↦ hF.fderiv_symm_fst_ne_zero hp)
    h.continuous h.periodic h.mem
  exact ⟨(max K₁ K₂).toNNReal, h.lipschitzWith_of_abs_le hF
    (fun x ↦ (h₁ x).trans ((le_max_left _ _).trans (Real.le_coe_toNNReal _)))
    fun x ↦ (h₂ x).trans ((le_max_right _ _).trans (Real.le_coe_toNNReal _))⟩

end IsOpenStripInvariantGraph

end TauCeti
