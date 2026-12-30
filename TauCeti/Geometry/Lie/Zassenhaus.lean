/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.GroupTheory.Nilpotent
import TauCeti.Geometry.Lie.PowerMap
import TauCeti.GroupTheory.Nilpotent.Closure

/-!
# Zassenhaus neighbourhoods in Lie groups

Every Lie group `G` has a *Zassenhaus neighbourhood*: a neighbourhood `U` of the identity such that
for every discrete subgroup `Γ` of `G`, the elements of `Γ` lying in `U` generate a nilpotent group
(`ModelWithCorners.exists_mem_nhds_one_isNilpotent_closure_of_lieGroup`).

The group need not be linear, finite-dimensional, connected or Hausdorff, and the base field is any
nontrivially normed field, so real, complex and `p`-adic Lie groups are included. For groups with a
representation inducing their topology, such as closed subgroups of `GL_N(ℂ)`, the theorem is
`MonoidHom.exists_mem_nhds_one_isNilpotent_closure`, which needs no smooth structure.

In a chart at the identity the commutator map is strictly differentiable at `(1, 1)` with derivative
zero, and it is constant on `G × {1}`. So a commutator `⁅g, h⁆` of elements near the identity is at
most half as far from the identity as `h`
(`ModelWithCorners.eventually_norm_extChartAt_commutatorElement_sub_le`). Iterated commutators of
elements of `Γ` near the identity therefore converge to the identity at a uniform rate. As `Γ` is
discrete, all the iterated commutators of some fixed length are trivial, and
`Subgroup.isNilpotent_closure_of_commutatorElement_mem` applies.

## References

* M. S. Raghunathan, *Discrete Subgroups of Lie Groups*, Ergebnisse der Mathematik 68, Springer,
  1972, Chapter VIII.
-/

public section

open Set Topology
open scoped Manifold ContDiff commutatorElement

namespace ModelWithCorners

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G]

/-- The points of the chart at `x` at distance less than `ε` from `x` form a neighbourhood
of `x`. -/
private theorem setOf_norm_extChartAt_sub_lt_mem_nhds (x : G) {ε : ℝ} (hε : 0 < ε) :
    {y | y ∈ (extChartAt I x).source ∧ ‖extChartAt I x y - extChartAt I x x‖ < ε} ∈ 𝓝 x := by
  filter_upwards [extChartAt_source_mem_nhds (I := I) x,
    (continuousAt_extChartAt (I := I) x).eventually (Metric.ball_mem_nhds _ hε)] with y hy hyε
  exact ⟨hy, mem_ball_iff_norm.1 hyε⟩

/-- Every neighbourhood of `x` contains the points of the chart at `x` at distance less than some
`ε > 0` from `x`. -/
private theorem exists_pos_forall_norm_extChartAt_sub_lt_mem {x : G} {N : Set G} (hN : N ∈ 𝓝 x) :
    ∃ ε > 0, ∀ y ∈ (extChartAt I x).source, ‖extChartAt I x y - extChartAt I x x‖ < ε → y ∈ N := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (extChartAt_preimage_mem_nhds (I := I) hN)
  refine ⟨ε, hε, fun y hy hyε ↦ ?_⟩
  simpa only [mem_preimage, (extChartAt I x).left_inv hy] using hsub (mem_ball_iff_norm.2 hyε)

/-- **Zassenhaus neighbourhoods in Lie groups.** Let `G` be a Lie group of smoothness at least
`minSmoothness 𝕜 1` (so `C¹` over `ℝ` or `ℂ`, and analytic over other fields). Its identity has a
neighbourhood `U` such that for every discrete subgroup `Γ` of `G`, the elements of `Γ` lying in `U`
generate a nilpotent group. -/
theorem exists_mem_nhds_one_isNilpotent_closure_of_lieGroup [Group G] {n : ℕ∞ω}
    (hn : minSmoothness 𝕜 1 ≤ n) [LieGroup I n G] :
    ∃ U ∈ 𝓝 (1 : G), ∀ Γ : Subgroup G, DiscreteTopology Γ →
      Group.IsNilpotent (Subgroup.closure ((Γ : Set G) ∩ U)) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I n
  let e := extChartAt I (1 : G)
  -- On the chart ball `B` of radius `r`, a commutator is half as far from `1` as its second entry.
  obtain ⟨r, hr, hcomm⟩ := Metric.eventually_nhds_iff_ball.1
    (I.eventually_norm_extChartAt_commutatorElement_sub_le G hn one_half_pos)
  let B : Set G := {g | g ∈ e.source ∧ ‖e g - e 1‖ < r}
  have hB : B ∈ 𝓝 (1 : G) := I.setOf_norm_extChartAt_sub_lt_mem_nhds 1 hr
  refine ⟨B ∩ B⁻¹, Filter.inter_mem hB (inv_mem_nhds_one G hB), fun Γ _ ↦ ?_⟩
  -- Only the identity of `Γ` lies in the chart ball of some radius `ε`, and `2⁻ᴷ r < ε`.
  obtain ⟨N, hN, hNΓ⟩ := (mem_nhds_subtype (Γ : Set G) 1 {1}).1 (by simp)
  obtain ⟨ε, hε, hεN⟩ := I.exists_pos_forall_norm_extChartAt_sub_lt_mem hN
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hε hr) one_half_lt_one
  refine Subgroup.isNilpotent_closure_of_commutatorElement_mem
    (V := fun k ↦ {g | g ∈ Γ ∧ g ∈ e.source ∧ ‖e g - e 1‖ < (1 / 2 : ℝ) ^ k * r}) (K := K)
    (fun g ⟨hg, hgB, hgB'⟩ ↦ ⟨inv_mem hg, hgB', by simpa using hgB⟩)
    (fun g ⟨hg, hgB, _⟩ ↦ ⟨hg, by simpa using hgB⟩) ?_ ?_
  · rintro k t ⟨ht, ⟨hte, htr⟩, _⟩ v ⟨hv, hve, hvk⟩
    have hvr : ‖e v - e 1‖ < r :=
      hvk.trans_le (mul_le_of_le_one_left hr.le (pow_le_one₀ (by norm_num) (by norm_num)))
    have h := hcomm (e t, e v) (by
      rw [← ball_prod_same]
      exact mk_mem_prod (mem_ball_iff_norm.2 htr) (mem_ball_iff_norm.2 hvr))
    simp only [e, (extChartAt I (1 : G)).left_inv hte, (extChartAt I (1 : G)).left_inv hve] at h
    refine ⟨Γ.commutator_le_self (Subgroup.commutator_mem_commutator ht hv), h.1, ?_⟩
    rw [pow_succ', mul_assoc]
    exact h.2.trans_lt (mul_lt_mul_of_pos_left hvk one_half_pos)
  · rintro v ⟨hv, hve, hvK⟩
    have hvN : v ∈ N := hεN v hve (hvK.trans ((lt_div_iff₀ hr).1 hK))
    simpa using show (⟨v, hv⟩ : Γ) ∈ ({1} : Set Γ) from hNΓ hvN

end ModelWithCorners
