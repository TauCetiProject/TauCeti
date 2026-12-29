/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Completion
public import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Group.ControlledClosure
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Topology.MetricSpace.Ultra.Completion

/-!
# Successive approximation for additive maps of normed groups

Let `f : X → G` be a bounded additive map from a complete normed group to a normed group, and let
`j : D → X` be additive. Suppose that every `f (j u)` is the image of an element whose norm is at
most a fixed multiple of `‖f (j u)‖`. Then every limit of elements `f (j u)` is in the range of `f`
(`AddMonoidHom.exists_apply_eq_of_mem_closure_range`). This is Mathlib's
`controlled_closure_of_complete` for the subgroup of all `f (j u)`, the range of an additive map,
without a sign condition on the constants (and without the norm bound on the preimage).

Now let `G` be the completion of an ultrametric group `L`, and let `f : X → G` be a continuous
additive map from a complete seminormed group, such that the elements of `L` have such preimages.
Then every `y` in `G` is the sum of an element of `L` of at most the same norm and of the image of
an element of arbitrarily small norm (`AddMonoidHom.exists_apply_eq_sub_coe_norm_le`). So sharper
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

open UniformSpace in
/-- **Approximation with a small lifted remainder.** Let `f : X → Completion L` be additive and
continuous, where `X` is a complete seminormed group and `L` is ultrametric, such that every `x : L`
is the image of an element of norm at most `C ‖x‖`. Then for every `ε > 0`, every `y` in the
completion is the sum of some `x : L` with `‖x‖ ≤ ‖y‖` and of the image of an element of norm at
most `ε ‖y‖`. -/
theorem exists_apply_eq_sub_coe_norm_le {X L : Type*} [SeminormedAddCommGroup X] [CompleteSpace X]
    [SeminormedAddCommGroup L] [IsUltrametricDist L] {f : X →+ Completion L} (hf : Continuous f)
    {C : ℝ} (hC : ∀ x : L, ∃ p, f p = x ∧ ‖p‖ ≤ C * ‖x‖) (y : Completion L) {ε : ℝ} (hε : 0 < ε) :
    ∃ (x : L) (p : X), f p = y - x ∧ ‖p‖ ≤ ε * ‖y‖ ∧ ‖x‖ ≤ ‖y‖ := by
  -- Every `z` is close to some `x : L` of at most the same norm.
  have happrox (z : Completion L) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
      ∃ x : L, ‖z - x‖ ≤ δ * ‖z‖ ∧ ‖x‖ ≤ ‖z‖ := by
    rcases eq_or_ne z 0 with rfl | hz
    · exact ⟨0, by simp⟩
    obtain ⟨x, hx⟩ := Completion.denseRange_coe.exists_dist_lt z
      (show 0 < δ * ‖z‖ by positivity)
    rw [dist_eq_norm] at hx
    refine ⟨x, hx.le, ?_⟩
    rw [← Completion.norm_coe]
    exact IsUltrametricDist.norm_le_of_norm_sub_le le_rfl ((norm_sub_rev _ _).trans_le
      (hx.le.trans (mul_le_of_le_one_left (norm_nonneg z) hδ1)))
  -- So the preimages of the elements of `L` give preimages of all elements of the completion.
  obtain ⟨K, hK, hlift⟩ : ∃ K > 0, ∀ z, ∃ p, f p = z ∧ ‖p‖ ≤ K * ‖z‖ := by
    have h := (ContinuousLinearMap.mk f.toIntLinearMap
      (by simpa using hf)).exists_preimage_norm_le_of_approx (C := |C| + 1) one_half_lt_one
    simp only [ContinuousLinearMap.coe_mk', coe_toIntLinearMap] at h
    refine ⟨_, by norm_num; positivity, h fun z ↦ ?_⟩
    obtain ⟨x, hx, hxz⟩ := happrox z one_half_pos one_half_lt_one.le
    obtain ⟨p, hp, hpC⟩ := hC x
    refine ⟨p, by rwa [hp, dist_comm, dist_eq_norm], hpC.trans ?_⟩
    gcongr
    linarith [le_abs_self C]
  -- Choose `x` so close to `y` that the preimage of `y - x` is as small as needed.
  obtain ⟨x, hx, hxy⟩ := happrox y (δ := min 1 (ε / K)) (by positivity) (min_le_left _ _)
  obtain ⟨p, hp, hpx⟩ := hlift (y - x)
  refine ⟨x, p, hp, hpx.trans ((mul_le_mul_of_nonneg_left hx hK.le).trans ?_), hxy⟩
  rw [← mul_assoc]
  gcongr
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le).trans_eq (mul_div_cancel₀ ε hK.ne')

end AddMonoidHom
