/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Mostly
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Geometry.Manifold.SmoothEmbedding.Slice
import TauCeti.Topology.Order.IntermediateValue

/-!
# Accumulating parallel Lagrangians

A union of horizontal lines in the plane is mostly Lagrangian exactly when its set of
heights is closed and discrete. In particular, taking a sequence of distinct heights
converging to a new height and including the limit line gives a closed counterexample
to dropping the frontier condition on strata in Ganatra, Pardon and Shende,
*Sectorial descent for wrapped Fukaya categories*, Example 1.9.

A connected patch projects to a single height because the union has empty interior.
At a nonisolated height the whole line would therefore be lower-dimensional, which
projection onto the first coordinate rules out.
-/

public section

open Manifold Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti.Examples.MostlyLagrangian

variable {σ : SmoothTwoForm (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × ℝ)} (hσ : σ.IsNondegenerate)
  {s : Set ℝ}

/-- Horizontal lines at discrete heights form an embedded Lagrangian submanifold,
even if some omitted height is a limit point. -/
theorem isEmbeddedSubmanifoldWith_horizontalLines (hs : IsDiscrete s) :
    IsEmbeddedSubmanifoldWith (𝓘(ℝ).prod 𝓘(ℝ)) (finrank ℝ (ℝ × ℝ) / 2)
      (fun x L ↦ (hσ.symplecticFormAt x).IsLagrangian L) ((univ : Set ℝ) ×ˢ s) := by
  rw [univ_prod]
  refine isEmbeddedSubmanifoldWith_preimage_of_isDiscrete continuous_snd hs fun y _ ↦ ?_
  have he : (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' {y} = range (fun t : ℝ ↦ (t, y)) := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rw [he]
  have hline : hσ.IsLagrangianEmbedding 𝓘(ℝ) (fun t : ℝ ↦ (t, y)) :=
    SmoothTwoForm.IsNondegenerate.isLagrangianEmbedding_of_finrank_eq_one
      (isSmoothEmbedding_prodMkLeft y) (finrank_self ℝ) (by simp)
  exact hline.isEmbeddedSubmanifoldWith_range

/-- The union of horizontal lines at heights in `s` is mostly Lagrangian precisely
when `s` is closed and discrete. -/
theorem isMostlyLagrangian_horizontalLines_iff :
    hσ.IsMostlyLagrangian ((univ : Set ℝ) ×ˢ s) ↔ IsClosed s ∧ IsDiscrete s := by
  refine ⟨fun h ↦ ?_, fun ⟨hc, hd⟩ ↦
    (isEmbeddedSubmanifoldWith_horizontalLines hσ hd).isMostlySubmanifold
      (isClosed_univ.prod hc)⟩
  refine ⟨?_, isDiscrete_iff_forall_mem_exists_isOpen.mpr fun y hy ↦ ?_⟩
  · simpa using h.isClosed.preimage (continuous_const.prodMk continuous_id :
      Continuous fun t : ℝ ↦ ((0 : ℝ), t))
  have hi := h.interior_eq_empty (by simp)
  rw [interior_prod_eq, interior_univ] at hi
  have hm := (h.isLowerDimensional_sdiff.image contMDiff_fst).isMeagre (by simp)
  obtain ⟨x, -, hx⟩ := Set.not_subset.mp
    (fun hs ↦ not_isMeagre_of_isOpen isOpen_univ univ_nonempty (hm.mono hs))
  have hp : (x, y) ∈ hσ.lagrangianLocus ((univ : Set ℝ) ×ˢ s) := by
    by_contra hn
    exact hx ⟨(x, y), ⟨⟨mem_univ _, hy⟩, hn⟩, rfl⟩
  obtain ⟨hp, U, hU, hu, f, hf, he, -⟩ := mem_submanifoldLocus.mp hp
  have hc := isPreconnected_range hf.contMDiff.continuous
  rw [he] at hc
  have hsub := hc.subsingleton_image_of_interior_eq_empty continuous_snd.continuousOn
    (t := s) (fun _ hp ↦ hp.1.2) (by simpa using hi)
  refine ⟨(fun t ↦ (x, t)) ⁻¹' U, hU.preimage (continuous_const.prodMk continuous_id),
    Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hu, hy⟩)⟩
  rintro t ⟨htu, hts⟩
  exact hsub ⟨(x, t), ⟨⟨mem_univ _, hts⟩, htu⟩, rfl⟩ ⟨(x, y), ⟨hp, hu⟩, rfl⟩

end TauCeti.Examples.MostlyLagrangian
