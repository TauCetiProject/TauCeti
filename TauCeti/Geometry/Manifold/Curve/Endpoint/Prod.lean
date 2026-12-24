/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import TauCeti.Geometry.Manifold.Curve.Endpoint.Basic
import Mathlib.Algebra.Order.Group.Pointwise.Bounds

/-!
# Inextendibility of curves dominated by their first coordinate

Let `F` be a complete metric space and `γ` a curve in `ℝ × F`, parametrized by a subset of a linear
order, such that the distance between the second coordinates at two parameters is at most the
displacement of the first, `dist (γ d).2 (γ c).2 ≤ (γ d).1 - (γ c).1` for `c ≤ d`. The first
coordinate is then nondecreasing. If it is bounded above, the curve is Cauchy towards its upper end
and has a future endpoint, so the curve is future inextendible iff its first coordinate is unbounded
above. Likewise it is past inextendible iff its first coordinate is unbounded below. Causal curves
in Minkowski space are an example.

## Main results

* `TauCeti.isFutureInextendible_iff_not_bddAbove_of_dist_snd_le` and
  `TauCeti.isPastInextendible_iff_not_bddBelow_of_dist_snd_le`.
-/

public section

open Filter Set
open scoped Pointwise

namespace TauCeti

variable {α F : Type*} [LinearOrder α] [Nonempty α] [PseudoMetricSpace F] [CompleteSpace F]
  {γ : α → ℝ × F} {s : Set α}

/-- A curve in `ℝ × F`, `F` complete, whose second coordinate moves by at most the displacement of
the first is future inextendible iff the first coordinate is unbounded above. -/
theorem isFutureInextendible_iff_not_bddAbove_of_dist_snd_le
    (h : ∀ c ∈ s, ∀ d ∈ s, c ≤ d → dist (γ d).2 (γ c).2 ≤ (γ d).1 - (γ c).1) :
    IsFutureInextendible γ s ↔ ¬BddAbove ((fun x ↦ (γ x).1) '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using (hasFutureEndpoint_empty γ (γ (Classical.arbitrary α))).not_isFutureInextendible
  have := hs.to_subtype
  have hmono : Monotone fun x : s ↦ (γ x).1 := fun c d hcd ↦
    sub_nonneg.1 (dist_nonneg.trans (h c c.property d d.property hcd))
  rw [isFutureInextendible_iff, not_iff_not]
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p.1, ?_⟩, fun hb ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hmono.ge_of_tendsto
      (continuous_fst.continuousAt.tendsto.comp (hasFutureEndpoint_iff.1 hp)) ⟨x, hx⟩
  · have hc : CauchySeq fun x : s ↦ (γ x).1 :=
      (tendsto_atTop_ciSup hmono (by rwa [image_eq_range] at hb)).cauchySeq
    simp only [hasFutureEndpoint_iff]
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hc ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle := h N N.property n n.property hn
    rw [Prod.dist_eq, max_eq_left (hle.trans (Real.sub_le_dist _ _))]
    exact hN n hn

/-- A curve in `ℝ × F`, `F` complete, whose second coordinate moves by at most the displacement of
the first is past inextendible iff the first coordinate is unbounded below. -/
theorem isPastInextendible_iff_not_bddBelow_of_dist_snd_le
    (h : ∀ c ∈ s, ∀ d ∈ s, c ≤ d → dist (γ d).2 (γ c).2 ≤ (γ d).1 - (γ c).1) :
    IsPastInextendible γ s ↔ ¬BddBelow ((fun x ↦ (γ x).1) '' s) := by
  -- Reverse the parameter by passing to the order dual, and negate the first coordinate.
  let f : ℝ × F ≃ₜ ℝ × F := (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl F)
  have hf (z : ℝ × F) : f z = (-z.1, z.2) := rfl
  have hφ : AntitoneOn (OrderDual.ofDual : αᵒᵈ → α) (OrderDual.ofDual ⁻¹' s) :=
    fun _ _ _ _ hcd ↦ OrderDual.ofDual_le_ofDual.2 hcd
  have hrev := hφ.isFutureInextendible_comp_iff (γ := γ)
  rw [image_preimage_eq s OrderDual.ofDual.surjective] at hrev
  have himage : (fun x : αᵒᵈ ↦ (f (γ (OrderDual.ofDual x))).1) '' (OrderDual.ofDual ⁻¹' s) =
      -((fun x ↦ (γ x).1) '' s) := by
    simp only [hf]
    rw [← image_neg_eq_neg, image_image, ← image_image (fun x ↦ -(γ x).1) OrderDual.ofDual,
      image_preimage_eq s OrderDual.ofDual.surjective]
  rw [← hrev, ← f.isClosedEmbedding.isFutureInextendible_comp_iff, ← bddAbove_neg, ← himage]
  refine isFutureInextendible_iff_not_bddAbove_of_dist_snd_le fun c hc d hd hcd ↦ ?_
  simp only [Function.comp_apply, hf]
  rw [dist_comm, neg_sub_neg]
  exact h (OrderDual.ofDual d) hd (OrderDual.ofDual c) hc (OrderDual.ofDual_le_ofDual.2 hcd)

end TauCeti
