/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Normed
public import TauCeti.Topology.MetricSpace.Holder

/-!
# Patching local bounds for the bounded Hölder norm

Let `f` be a bounded `α`-Hölder function on a metric space and `r > 0`. Suppose that around every
point `x` the function `f` agrees, on the ball `ball x r`, with a bounded Hölder function `g` of
norm at most `M`. Then `‖f‖ ≤ 2 (1 + r^(-α)) M`: the supremum of `f` is controlled pointwise by
the local pieces, and the Hölder seminorm of `f` is controlled by the local pieces between points
at distance less than `r`, and by twice the supremum between points farther apart
(`HolderOnWith.of_dist_lt_of_dist_le`).

This is how a global Schauder norm is recovered from norms of localizations: with `g = χₓ f` for
cutoffs `χₓ` equal to one on `ball x r`, a bound on the norms of the localizations that is uniform
in the centre `x` bounds the norm of `f`.

Hölder bounds also patch relative to a subset: if `s` lies in a compact set `k` and every point of
`k` has a neighbourhood `T` with `f` Hölder on `T ∩ s`, then `f` is Hölder on `s`
(`IsCompact.exists_holderOnWith_of_forall_mem_nhds_inter`). The points of `k` need not lie in `s`,
so for an open set `s` with compact closure this turns Hölder bounds up to the frontier, which hold
only on the part of a neighbourhood inside `s`, into a Hölder bound on `s`.

## Main declarations

* `TauCeti.HolderSpace.norm_le_of_forall_eqOn_ball`: the patching estimate.
* `IsCompact.exists_holderOnWith_of_forall_mem_nhds_inter`: patching Hölder bounds relative to a
  subset of a compact set.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 6.1 (passing from local to global Schauder estimates).
-/

public section

noncomputable section

open Set Metric
open scoped NNReal Topology

/-- **Local Hölder bounds relative to a subset of a compact set are global.** Let `s` be a subset of
a compact set `k`, and suppose that every point of `k` has a neighbourhood `T` such that `f` is
`α`-Hölder on `T ∩ s`. Then `f` is `α`-Hölder on `s`. The points of `k` need not lie in `s`: for an
open set `s` with compact closure `k`, Hölder bounds near the frontier of `s`, holding only on the
part of a neighbourhood inside `s`, give a Hölder bound on all of `s`. -/
theorem IsCompact.exists_holderOnWith_of_forall_mem_nhds_inter {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {k s : Set X} (hk : IsCompact k) (hsk : s ⊆ k)
    {α : ℝ≥0} {f : X → Y} (hf : ∀ x ∈ k, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α f (T ∩ s)) :
    ∃ K : ℝ≥0, HolderOnWith K α f s := by
  choose! T hT K hK using hf
  have hr (x : X) (hx : x ∈ k) : ∃ r > 0, ball x r ⊆ T x := Metric.mem_nhds_iff.1 (hT x hx)
  choose! r hr hrT using hr
  have hball (z : X) (hz : z ∈ k) : HolderOnWith (K z) α f (ball z (r z) ∩ s) :=
    (hK z hz).mono (inter_subset_inter_left _ (hrT z hz))
  obtain ⟨t, htk, hcover⟩ := hk.elim_nhds_subcover (fun x => ball x (r x)) fun x hx =>
    ball_mem_nhds x (hr x hx)
  -- A Lebesgue number `δ` of the finite cover by the balls `B(z, r z)`, `z ∈ t`.
  obtain ⟨δ, hδ, hδk⟩ := lebesgue_number_lemma_of_metric hk
    (c := fun z : t => ball (z : X) (r z)) (fun _ => isOpen_ball) fun y hy => by
      obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.1 (hcover hy)
      exact mem_iUnion.2 ⟨⟨z, hzt⟩, hyz⟩
  -- The values on `s` are bounded, since each ball of the cover has a bounded image.
  have hb : Bornology.IsBounded (f '' s) := by
    refine (Bornology.isBounded_biUnion_finset t (f := fun z => f '' (ball z (r z) ∩ s))
      |>.2 fun z hz => (hball z (htk z hz)).isBounded_image
        (isBounded_ball.subset inter_subset_left)).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.1 (hcover (hsk hy))
    exact mem_iUnion₂.2 ⟨z, hzt, y, ⟨hyz, hy⟩, rfl⟩
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 hb
  set δ' : ℝ≥0 := ⟨δ, hδ.le⟩
  refine ⟨∑ z ∈ t, K z + D.toNNReal * δ' ^ (-(α : ℝ)), HolderOnWith.of_dist_lt_of_dist_le
    (by exact_mod_cast hδ) (fun x hx y hy hxy => ?_) fun x hx y hy =>
      (hD (mem_image_of_mem f hx) (mem_image_of_mem f hy)).trans (Real.le_coe_toNNReal D)⟩
  -- Points of `s` at distance less than `δ` lie in one ball of the cover.
  obtain ⟨⟨z, hzt⟩, hz⟩ := hδk x (hsk hx)
  have hyz := hz (mem_ball.2 (by rw [dist_comm]; exact hxy))
  refine ((hball z (htk z hzt)).dist_le ⟨hz (mem_ball_self hδ), hx⟩ ⟨hyz, hy⟩).trans ?_
  gcongr
  exact_mod_cast Finset.single_le_sum (fun _ _ => zero_le) hzt

namespace TauCeti.HolderSpace

variable {α : ℝ≥0} {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Patching local Hölder bounds.** Let `r > 0`. If around every point `x` the bounded Hölder
function `f` agrees on `ball x r` with a bounded Hölder function of norm at most `M`, then
`‖f‖ ≤ 2 (1 + r^(-α)) M`. -/
theorem norm_le_of_forall_eqOn_ball [Nonempty X] {f : HolderSpace α X Y} {r M : ℝ} (hr : 0 < r)
    (h : ∀ x, ∃ g : HolderSpace α X Y, ‖g‖ ≤ M ∧ EqOn f g (ball x r)) :
    ‖f‖ ≤ 2 * (1 + r ^ (-(α : ℝ))) * M := by
  have hM : 0 ≤ M := by
    obtain ⟨g, hg, -⟩ := h (Classical.arbitrary X)
    exact (norm_nonneg g).trans hg
  have hf (x : X) : ‖f x‖ ≤ M := by
    obtain ⟨g, hg, hfg⟩ := h x
    rw [hfg (mem_ball_self hr)]
    exact (norm_apply_le g x).trans hg
  -- Between points at distance less than `r`, `f` is one of the local pieces.
  have hloc : ∀ x ∈ univ, ∀ y ∈ univ, dist x y < (⟨r, hr.le⟩ : ℝ≥0) →
      dist (f x) (f y) ≤ (⟨M, hM⟩ : ℝ≥0) * dist x y ^ (α : ℝ) := by
    intro x _ y _ hxy
    obtain ⟨g, hg, hfg⟩ := h x
    rw [hfg (mem_ball_self hr), hfg (mem_ball'.2 hxy)]
    exact (g.holderWith_nnnorm.dist_le x y).trans (by gcongr; exact hg)
  have hosc : ∀ x ∈ univ, ∀ y ∈ univ, dist (f x) (f y) ≤ (⟨2 * M, by positivity⟩ : ℝ≥0) := by
    intro x _ y _
    exact (dist_le_norm_add_norm _ _).trans (by linarith [hf x, hf y])
  have hH := (holderOnWith_univ.1 (HolderOnWith.of_dist_lt_of_dist_le
    (NNReal.coe_pos.1 hr : (0 : ℝ≥0) < ⟨r, hr.le⟩) hloc hosc)).nnholderNorm_le
  have hsup : ‖f.toBoundedContinuousFunction‖ ≤ M :=
    (BoundedContinuousFunction.norm_le hM).2 fun x ↦ by
      simpa only [toBoundedContinuousFunction_apply] using hf x
  have hH' : (nnHolderNorm α (f.toBoundedContinuousFunction : X → Y) : ℝ) ≤
      M + 2 * M * r ^ (-(α : ℝ)) := by
    rw [coe_toBoundedContinuousFunction]
    exact_mod_cast hH
  rw [norm_def]
  linarith

end TauCeti.HolderSpace
