/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Geometry.Symplectic.Floer.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic

/-!
# Pre-glued connecting trajectories

Let `u` and `v` be connecting trajectories of the Floer equation in a symplectic vector space, from
`x₀` to `x` and from `x` to `x₁`, and let `w_R = TauCeti.Floer.preglue x u v R` be the pre-glued
maps. If `u` and `v` lie in a compact set `K`, then for large `R` the maps `w_R + ξ`, for small
`ξ ∈ W^{1,q}(ℝ × S¹, V)`, take values in any given neighbourhood of `K`
(`TauCeti.SymplecticForm.exists_pos_eventually_preglue_add_continuousValue_mem`). So the solutions
that the gluing theorem finds near `w_R` stay where the Floer data are controlled.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on gluing index-one trajectories.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open CylinderSobolev Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {K : Set V} {x₀ x x₁ : ℝ → V} {u v : ℝ × ℝ → V}

/-- **Pre-glued maps stay near the broken trajectory.** Let `u` and `v` be connecting trajectories
in a compact set `K` that meet at `x`, and let `U` be a neighbourhood of `K`. Then there is `r > 0`
such that for every large gluing parameter `R` the maps `w_R + ξ` with `ξ ∈ W^{1,q}(ℝ × S¹, V)` of
norm at most `r` take values in `U`. -/
theorem exists_pos_eventually_preglue_add_continuousValue_mem
    (hu : ω.IsConnectingTrajectory H J K x₀ x u) (hv : ω.IsConnectingTrajectory H J K x x₁ v)
    (hK : IsCompact K) {U : Set V} (hU : U ∈ 𝓝ˢ K) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    ∃ r > 0, ∀ᶠ R in atTop, ∀ ξ : CylinderSobolev.W1p V q, ‖ξ‖ ≤ r → ∀ z,
      preglue x u v R z + continuousValue q ξ z ∈ U := by
  obtain ⟨W, hW, hKW, hWU⟩ := mem_nhdsSet_iff_exists.1 hU
  obtain ⟨δ, hδ, hδW⟩ := hK.exists_thickening_subset_open hW hKW
  set c := ‖continuousValue (V := V) q‖
  have hc : 0 < c + 1 := by positivity
  refine ⟨δ / 2 / (c + 1), by positivity, ?_⟩
  -- Off the neck `w_R` has values in `K`, and on the neck it is near `x`.
  have h₁ := Metric.tendstoUniformly_iff.1 hu.tendstoUniformly_atTop (δ / 4) (by positivity)
  have h₂ := Metric.tendstoUniformly_iff.1 hv.tendstoUniformly_atBot (δ / 4) (by positivity)
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 h₁
  obtain ⟨s₂, hs₂⟩ := eventually_atBot.1 h₂
  filter_upwards [eventually_ge_atTop (s₁ + 1), eventually_ge_atTop (1 - s₂)] with R hR₁ hR₂ ξ hξ z
  have hval : ‖continuousValue q ξ z‖ < δ / 2 := by
    calc ‖continuousValue q ξ z‖ ≤ ‖continuousValue q ξ‖ := (continuousValue q ξ).norm_coe_le_norm z
      _ ≤ c * ‖ξ‖ := (continuousValue q).le_opNorm ξ
      _ ≤ c * (δ / 2 / (c + 1)) := by gcongr
      _ < (c + 1) * (δ / 2 / (c + 1)) := by gcongr; linarith
      _ = δ / 2 := by field_simp
  have hpre : ∃ y ∈ K, ‖preglue x u v R z - y‖ < δ / 2 := by
    rcases le_total z.1 (-1) with hz | hz
    · exact ⟨_, hu.mem (z + (R, 0)), by rw [preglue_of_le_neg_one hz]; simpa using hδ⟩
    rcases le_total 1 z.1 with hz' | hz'
    · exact ⟨_, hv.mem (z - (R, 0)), by rw [preglue_of_one_le hz']; simpa using hδ⟩
    have hu' := hs₁ (z.1 + R) (by linarith) z.2
    have hv' := hs₂ (z.1 - R) (by linarith) z.2
    rw [dist_eq_norm'] at hu' hv'
    refine ⟨_, hu.right_mem hK.isClosed z.2, norm_preglue_sub_le.trans_lt ?_⟩
    rw [show z + (R, 0) = (z.1 + R, z.2) by ext <;> simp,
      show z - (R, 0) = (z.1 - R, z.2) by ext <;> simp]
    linarith
  obtain ⟨y, hy, hyz⟩ := hpre
  refine hWU (hδW (mem_thickening_iff.2 ⟨y, hy, ?_⟩))
  rw [dist_eq_norm, add_sub_right_comm]
  linarith [norm_add_le (preglue x u v R z - y) (continuousValue q ξ z)]

end TauCeti.SymplecticForm
