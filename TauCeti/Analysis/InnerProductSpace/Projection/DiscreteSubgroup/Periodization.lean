/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.DiscreteSubgroup
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Sums of translates of functions supported in a tube

Let `Λ` be a discrete subgroup of a finite-dimensional real inner product space `E`, with real span
`V`, and let `π : E → V` be the orthogonal projection. Let `w` be a continuous function on `E` that
vanishes at infinity and outside the tube `π ⁻¹' K` over a compact set `K` in `V`. The translates of
the tube by `Λ` have bounded overlap, so the sum of the translates of `w` by `Λ` is a finite sum at
every point. It is a bounded continuous function, and it tends to zero as the distance to `V` tends
to infinity.

## Main results

* `AddSubgroup.exists_boundedContinuousFunction_hasSum`: the sum of the translates as a bounded
  continuous function, with its bound and its decay.
-/

public section

open Filter Function Set
open scoped BoundedContinuousFunction Topology ZeroAtInfty

namespace AddSubgroup

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] (Λ : AddSubgroup E) [DiscreteTopology Λ]

/-- A continuous function that vanishes at infinity and outside a tube over a compact set has a
continuous sum of translates, which is bounded and tends to zero away from the span of the
periods. -/
theorem exists_boundedContinuousFunction_hasSum {K : Set (Submodule.span ℝ (Λ : Set E))}
    (hK : IsCompact K) :
    ∃ N : ℕ, ∀ w : C₀(E, F), (∀ z, spanProjection Λ z ∉ K → w z = 0) →
      ∃ v : E →ᵇ F, (∀ z, HasSum (fun a : Λ ↦ w (z - a)) (v z)) ∧
        ‖v‖ ≤ N * ‖w‖ ∧
          Tendsto v (Filter.comap (fun z ↦ ‖z - spanProjection Λ z‖) atTop) (𝓝 0) := by
  obtain ⟨N, hN⟩ := Λ.exists_encard_spanProjection_sub_mem_le hK
  refine ⟨N, fun w hw ↦ ?_⟩
  have hfin (z : E) : (support fun a : Λ ↦ w (z - a)).Finite :=
    (finite_of_encard_le_coe (hN z)).subset fun a ha ↦ by_contra fun h ↦ ha (hw _ h)
  have hsum (z : E) : HasSum (fun a : Λ ↦ w (z - a)) (∑ᶠ a : Λ, w (z - a)) := by
    rw [finsum_eq_sum_of_support_subset _ (hfin z).coe_toFinset.ge]
    exact hasSum_sum_of_ne_finset_zero fun a ha ↦ by simpa using ha
  -- At most `N` summands do not vanish.
  have hbound (z : E) (c : ℝ) (hc : 0 ≤ c) (h : ∀ a : Λ, ‖w (z - a)‖ ≤ c) :
      ‖∑ᶠ a : Λ, w (z - a)‖ ≤ N * c := by
    rw [finsum_eq_sum_of_support_subset _ (hfin z).coe_toFinset.ge]
    refine (norm_sum_le_of_le _ fun a _ ↦ h a).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    gcongr
    have h' := (encard_le_encard (s := support fun a : Λ ↦ w (z - a))
      fun a ha ↦ by_contra fun h ↦ ha (hw _ h)).trans (hN z)
    rw [← (hfin z).coe_toFinset, encard_coe_eq_coe_finsetCard] at h'
    exact_mod_cast h'
  have hcont : Continuous fun z ↦ ∑ᶠ a : Λ, w (z - a) := by
    refine continuous_finsum (fun a ↦ w.continuous.comp (continuous_id.sub continuous_const))
      fun z ↦ ⟨Metric.closedBall z 1, Metric.closedBall_mem_nhds z one_pos,
        (Λ.finite_setOf_exists_spanProjection_sub_mem hK (isCompact_closedBall z 1)).subset ?_⟩
    rintro a ⟨y, hy, hyB⟩
    exact ⟨y, hyB, by_contra fun h ↦ hy (hw _ h)⟩
  have hle (z : E) : ‖∑ᶠ a : Λ, w (z - a)‖ ≤ N * ‖w‖ :=
    hbound z _ (norm_nonneg _) fun a ↦ w.toBCF.norm_coe_le_norm (z - a)
  refine ⟨.ofNormedAddCommGroup _ hcont _ hle, hsum,
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) hle, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hw0 := Metric.tendsto_nhds.1 w.zero_at_infty' (ε / (N + 1)) (by positivity)
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, eventually_comap] at hw0
  obtain ⟨R, hR⟩ := eventually_atTop.1 hw0
  refine eventually_comap.2 (eventually_atTop.2 ⟨R, ?_⟩)
  rintro r hr z rfl
  rw [dist_zero_right]
  refine (hbound z (ε / (N + 1)) (by positivity) fun a ↦ ?_).trans_lt ?_
  · simpa using (hR _ (hr.trans (AddSubgroup.norm_sub_spanProjection_le z a)) (z - a) rfl).le
  · rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith

end AddSubgroup
