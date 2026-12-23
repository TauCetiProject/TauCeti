/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions
public import TauCeti.Geometry.Manifold.Curve.Endpoint
import Mathlib.Algebra.Order.Group.Pointwise.Bounds

/-!
# Inextendibility of curves dominated by their first coordinate

Let `F` be a complete normed group and `γ` a curve in `ℝ × F` such that the displacement of the
second coordinate between two parameters is at most that of the first,
`‖(γ d).2 - (γ c).2‖ ≤ (γ d).1 - (γ c).1` for `c ≤ d`. The first coordinate is then nondecreasing.
If it is bounded above, the curve is Cauchy towards its upper end and has a future endpoint, so
the curve is future inextendible iff its first coordinate is unbounded above. Likewise it is past
inextendible iff its first coordinate is unbounded below. Causal curves in Minkowski space are an
example.

## Main results

* `TauCeti.isFutureInextendible_iff_not_bddAbove_of_norm_snd_sub_le` and
  `TauCeti.isPastInextendible_iff_not_bddBelow_of_norm_snd_sub_le`.
-/

public section

open Filter Set
open scoped Pointwise

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [CompleteSpace F] {γ : ℝ → ℝ × F} {s : Set ℝ}

/-- A curve in `ℝ × F`, `F` complete, whose second coordinate is displaced by at most the
displacement of the first is future inextendible iff the first coordinate is unbounded above. -/
theorem isFutureInextendible_iff_not_bddAbove_of_norm_snd_sub_le
    (h : ∀ c ∈ s, ∀ d ∈ s, c ≤ d → ‖(γ d).2 - (γ c).2‖ ≤ (γ d).1 - (γ c).1) :
    IsFutureInextendible γ s ↔ ¬BddAbove ((fun x ↦ (γ x).1) '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using (hasFutureEndpoint_empty γ (γ 0)).not_isFutureInextendible
  have := hs.to_subtype
  have hmono : Monotone fun x : s ↦ (γ x).1 := fun c d hcd ↦
    sub_nonneg.1 ((norm_nonneg _).trans (h c c.property d d.property hcd))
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
    rw [Prod.dist_eq, dist_eq_norm (γ n).2, max_eq_left (hle.trans (Real.sub_le_dist _ _))]
    exact hN n hn

/-- A curve in `ℝ × F`, `F` complete, whose second coordinate is displaced by at most the
displacement of the first is past inextendible iff the first coordinate is unbounded below. -/
theorem isPastInextendible_iff_not_bddBelow_of_norm_snd_sub_le
    (h : ∀ c ∈ s, ∀ d ∈ s, c ≤ d → ‖(γ d).2 - (γ c).2‖ ≤ (γ d).1 - (γ c).1) :
    IsPastInextendible γ s ↔ ¬BddBelow ((fun x ↦ (γ x).1) '' s) := by
  let f : ℝ × F ≃ₜ ℝ × F := (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl F)
  have himage : (fun x ↦ (f (γ (-x))).1) '' (-s) = -((fun x ↦ (γ x).1) '' s) := by
    rw [← image_neg_of_apply_neg_eq_neg (f := fun x ↦ (f (γ (-x))).1) fun x _ ↦ by simp [f]]
  rw [← isFutureInextendible_comp_neg_iff, ← f.isClosedEmbedding.isFutureInextendible_comp_iff,
    ← bddAbove_neg, ← himage]
  refine isFutureInextendible_iff_not_bddAbove_of_norm_snd_sub_le fun c hc d hd hcd ↦ ?_
  have := h _ hd _ hc (neg_le_neg hcd)
  rw [norm_sub_rev] at this
  simpa [f, sub_eq_add_neg, add_comm] using this

end TauCeti
