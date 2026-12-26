/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Radial.Projection
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# The boundary of a planar convex body

Let `K` be a bounded convex set with nonempty interior in a two-dimensional real inner product
space.

* The frontier of `K` is the trace of a closed Lipschitz curve that is injective on `[0, 2π)`
  (`Convex.exists_lipschitzWith_injOn_image_eq_frontier`): project the unit circle about an
  interior point radially onto the frontier.
* A line that meets the interior of `K` meets the frontier in exactly two points
  (`Convex.encard_frontier_inter_setOf_inner_eq`). Lines are given here as the level sets
  `{x | ⟪x, u⟫ = t}` of the linear functionals, and for a given `u` those meeting the interior are
  the ones with `t` strictly between the infimum and the supremum of `⟪·, u⟫` on `K`
  (`Convex.exists_mem_interior_inner_eq`).

Together these say that every coordinate function runs through each intermediate value exactly
twice along the boundary curve, which computes its variation. This is the geometric input to
Cauchy's perimeter formula.
-/

public section

open Metric Module Set
open scoped NNReal RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}

/-- **Boundary curve of a planar convex body.** In a two-dimensional real inner product space, the
frontier of a bounded convex set with nonempty interior is the trace of a `2π`-periodic Lipschitz
curve that is injective on `[0, 2π)`. -/
theorem Convex.exists_lipschitzWith_injOn_image_eq_frontier (hK : Convex ℝ K)
    (hE : finrank ℝ E = 2) (hb : Bornology.IsBounded K) (hint : (interior K).Nonempty) :
    ∃ (γ : ℝ → E) (C : ℝ≥0), LipschitzWith C γ ∧ Function.Periodic γ (2 * Real.pi) ∧
      InjOn γ (Ico 0 (2 * Real.pi)) ∧ γ '' Icc 0 (2 * Real.pi) = frontier K := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  obtain ⟨p, hp⟩ := hint
  rw [mem_interior_iff_mem_nhds] at hp
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hp
  obtain ⟨R, hR⟩ := hb.subset_closedBall p
  -- `c` is the unit circle about `p`, transported from `ℂ`.
  let e : ℂ ≃ₗᵢ[ℝ] E := Complex.isometryOfOrthonormal ((stdOrthonormalBasis ℝ E).reindex
    (finCongr hE))
  let c (θ : ℝ) : E := p + e (circleMap 0 1 θ)
  have hc : LipschitzWith 1 c := by
    have h := e.lipschitzWith.comp (lipschitzWith_circleMap 0 1)
    simpa [c] using (LipschitzWith.const p).add h
  have hbij := TauCeti.bijOn_frontierRadialProjection_sphere hK hp hb one_pos
  have hcs (θ : ℝ) : c θ ∈ sphere p 1 := by simp [c, mem_sphere_iff_norm]
  have hcim : c '' Icc 0 (2 * Real.pi) = sphere p 1 := by
    refine Subset.antisymm (image_subset_iff.2 fun θ _ ↦ hcs θ) fun x hx ↦ ?_
    have hx' : e.symm (x - p) ∈ sphere (0 : ℂ) |1| := by
      rw [mem_sphere_zero_iff_norm, e.symm.norm_map, abs_one, ← mem_sphere_iff_norm]
      exact hx
    rw [← image_circleMap_Ioc] at hx'
    obtain ⟨θ, hθ, h⟩ := hx'
    exact ⟨θ, Ioc_subset_Icc_self hθ, by simp [c, h]⟩
  have hlip := (TauCeti.lipschitzOnWith_frontierRadialProjection hK hρ hball hR one_pos).comp
    (hc.lipschitzOnWith (s := univ)) fun θ _ ↦ by simp [mem_sphere.1 (hcs θ)]
  refine ⟨TauCeti.frontierRadialProjection K p ∘ c, _, lipschitzOnWith_univ.1 hlip, fun θ ↦ ?_,
    ?_, ?_⟩
  · simp only [Function.comp_apply, c, periodic_circleMap 0 1 θ]
  · refine hbij.injOn.comp (fun θ hθ θ' hθ' h ↦ ?_) fun θ _ ↦ hcs θ
    exact injOn_circleMap_of_abs_sub_le' one_ne_zero (by simp) hθ hθ'
      (e.injective (add_left_cancel h))
  · rw [image_comp, hcim, hbij.image_eq]

/-- For a convex set `K` with nonempty interior, the linear functional `⟪·, u⟫` takes every value
strictly between its infimum and its supremum on `K` at an interior point of `K`. -/
theorem Convex.exists_mem_interior_inner_eq (hK : Convex ℝ K) (hint : (interior K).Nonempty)
    {u : E} {t : ℝ} (ht₁ : ∃ x ∈ K, ⟪x, u⟫ < t) (ht₂ : ∃ x ∈ K, t < ⟪x, u⟫) :
    ∃ x ∈ interior K, ⟪x, u⟫ = t := by
  have hsub : K ⊆ closure (interior K) :=
    (hK.closure_interior_eq_closure_of_nonempty_interior hint).symm ▸ subset_closure
  have hu : Continuous fun x : E ↦ ⟪x, u⟫ := by fun_prop
  obtain ⟨x, hxK, hx⟩ := ht₁
  obtain ⟨y, hyK, hy⟩ := ht₂
  obtain ⟨x', hx', hxi⟩ := mem_closure_iff.1 (hsub hxK) _ (isOpen_Iio.preimage hu) hx
  obtain ⟨y', hy', hyi⟩ := mem_closure_iff.1 (hsub hyK) _ (isOpen_Ioi.preimage hu) hy
  exact hK.interior.isPreconnected.intermediate_value hxi hyi hu.continuousOn ⟨hx'.le, hy'.le⟩

/-- In a two-dimensional real inner product space, a line `{x | ⟪x, u⟫ = t}` that meets the interior
of a bounded convex set `K` meets the frontier of `K` in exactly two points. -/
theorem Convex.encard_frontier_inter_setOf_inner_eq (hK : Convex ℝ K) (hE : finrank ℝ E = 2)
    (hb : Bornology.IsBounded K) {u : E} (hu : u ≠ 0) {t : ℝ}
    (ht : ∃ x ∈ interior K, ⟪x, u⟫ = t) :
    (frontier K ∩ {x | ⟪x, u⟫ = t}).encard = 2 := by
  obtain ⟨p, hp, rfl⟩ := ht
  have : Fact (finrank ℝ E = 1 + 1) := ⟨hE⟩
  -- The line is spanned by `p` and `p + w`, for a nonzero vector `w` orthogonal to `u`.
  obtain ⟨w, hw, hspan⟩ := finrank_eq_one_iff'.1 
    (Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 1) hu)
  have hline : {x | ⟪x, u⟫ = ⟪p, u⟫} = (line[ℝ, p, p + (w : E)] : Set E) := by
    ext x
    rw [mem_ofPred_eq, ← sub_eq_zero, ← inner_sub_left, SetLike.mem_coe,
      mem_affineSpan_pair_iff_exists_lineMap_eq,
      ← Submodule.mem_orthogonal_singleton_iff_inner_left]
    constructor
    · intro hx
      obtain ⟨s, hs⟩ := hspan ⟨x - p, hx⟩
      have hs' : s • (w : E) = x - p := congrArg Subtype.val hs
      exact ⟨s, by simp [AffineMap.lineMap_apply, hs']⟩
    · rintro ⟨s, rfl⟩
      simpa [AffineMap.lineMap_apply] using Submodule.smul_mem _ s w.property
  rw [hline]
  exact TauCeti.encard_frontier_inter_line hK (mem_interior_iff_mem_nhds.1 hp) hb
    (by simpa using hw)
