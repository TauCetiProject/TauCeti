/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Completion
public import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Group.ControlledClosure
import Mathlib.Analysis.Normed.Group.HomCompletion
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Topology.MetricSpace.Ultra.Completion

/-!
# Successive approximation for additive maps of normed groups

Let `f : X → G` be a bounded additive map from a complete normed group to a normed group, and let
`j : D → X` be additive. Suppose that every `f (j u)` is the image of an element whose norm is at
most a fixed multiple of `‖f (j u)‖`. Then every limit of elements `f (j u)` is in the range of `f`
(`AddMonoidHom.exists_apply_eq_of_mem_closure_range`). This is Mathlib's
`controlled_closure_of_complete` for the subgroup of all `f (j u)`, the range of an additive map,
without a sign condition on the constants (and without the norm bound on the preimage).

If `G` is the completion of an ultrametric group `L` and the elements of `L` have such preimages,
then every `y` in `G` is the sum of an element of `L` of at most the same norm and of an element
with an arbitrarily small preimage (`AddMonoidHom.exists_apply_eq_sub_coe_norm_le`). So sharper
bounds for the preimages of the elements of `L` pass to all of `G`.
-/

public section

namespace AddMonoidHom

/-- **Successive approximation.** Let `f : X → G` be additive and bounded on a complete normed group
`X`, and let `j : D → X` be additive, such that every `f (j u)` is the image of an element with norm
at most `C ‖f (j u)‖`. Then every element of the closure of the set of all `f (j u)` is in the range
of `f`. -/
theorem exists_apply_eq_of_mem_closure_range {X G D : Type*} [NormedAddCommGroup X]
    [CompleteSpace X] [NormedAddCommGroup G] [AddCommGroup D] (f : X →+ G) {B C : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ B * ‖x‖) (j : D →+ X)
    (hC : ∀ u, ∃ x, f x = f (j u) ∧ ‖x‖ ≤ C * ‖f (j u)‖) {g : G}
    (hg : g ∈ closure (Set.range fun u ↦ f (j u))) : ∃ x, f x = g := by
  have hsurj : (f.mkNormedAddGroupHom B hf).SurjectiveOnWith (f.comp j).range (|C| + 1) := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨x, hx, hxC⟩ := hC u
    refine ⟨x, hx, hxC.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    linarith [le_abs_self C]
  obtain ⟨x, hx, -⟩ := controlled_closure_of_complete (by positivity) one_pos hsurj g hg
  exact ⟨x, hx⟩

open UniformSpace NormedAddCommGroup in
/-- **Approximation with a small lifted remainder.** Let `f : X → Completion L` be additive and
bounded, where `X` is a complete normed group and `L` is ultrametric, such that every `x : L` is the
image of an element of norm at most `C ‖x‖`. Then for every `ε > 0`, every `y` in the completion is
the sum of some `x : L` with `‖x‖ ≤ ‖y‖` and of the image of an element of norm at most `ε ‖y‖`. -/
theorem exists_apply_eq_sub_coe_norm_le {X L : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    [SeminormedAddCommGroup L] [IsUltrametricDist L] (f : X →+ Completion L) {B C : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ B * ‖x‖) (hC : ∀ x : L, ∃ p, f p = x ∧ ‖p‖ ≤ C * ‖x‖)
    (y : Completion L) {ε : ℝ} (hε : 0 < ε) :
    ∃ (x : L) (p : X), f p = y - x ∧ ‖p‖ ≤ ε * ‖y‖ ∧ ‖x‖ ≤ ‖y‖ := by
  rcases eq_or_ne y 0 with rfl | hy
  · exact ⟨0, 0, by simp⟩
  have hC₀ : 0 < |C| + 1 := by positivity
  have hlift (x : L) : ∃ p, f.mkNormedAddGroupHom B hf p = toCompl x ∧ ‖p‖ ≤ (|C| + 1) * ‖x‖ := by
    obtain ⟨p, hp, hpC⟩ := hC x
    exact ⟨p, hp, hpC.trans (by gcongr; linarith [le_abs_self C])⟩
  -- Choose `x` so close to `y` that the preimage of `y - x` is as small as needed.
  obtain ⟨x, hx⟩ := Completion.denseRange_coe.exists_dist_lt y
    (show 0 < min ε 1 / (|C| + 1 + 1) * ‖y‖ by positivity)
  obtain ⟨p, hp, hpx⟩ := controlled_closure_range_of_complete norm_toCompl hC₀ one_pos hlift
    (y - x) (denseRange_toCompl _)
  rw [dist_eq_norm, div_mul_eq_mul_div, lt_div_iff₀' (by positivity)] at hx
  refine ⟨x, p, hp, (hpx.trans hx.le).trans (by gcongr; exact min_le_left _ _), ?_⟩
  rw [← Completion.norm_coe]
  refine IsUltrametricDist.norm_le_of_norm_sub_le le_rfl ((norm_sub_rev _ _).trans_le ?_)
  refine (le_mul_of_one_le_left (norm_nonneg _) (by linarith)).trans (hx.le.trans ?_)
  exact mul_le_of_le_one_left (norm_nonneg y) (min_le_right _ _)

end AddMonoidHom
