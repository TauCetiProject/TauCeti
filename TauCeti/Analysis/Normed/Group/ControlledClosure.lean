/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Group.ControlledClosure

/-!
# Successive approximation in spaces of continuous functions

Let `f : X → C(K, Y)` be an additive map from a complete normed group to the continuous functions on
a compact space, bounded by `‖f x‖ ≤ B ‖x‖`, and let `j : D → X` be additive. Suppose that every
`f (j u)` is the image of an element whose norm is at most a fixed multiple of the size of
`f (j u)`. Then every uniform limit of functions `f (j u)` is in the range of `f`
(`AddMonoidHom.exists_apply_eq_of_forall_exists_dist_lt`). This is Mathlib's
`controlled_closure_of_complete` with the hypotheses stated pointwise on `K`.
-/

public section

namespace AddMonoidHom

/-- **Successive approximation in spaces of continuous functions.** Let `f : X → C(K, Y)` be
additive and bounded on a complete normed group `X`, and let `j : D → X` be additive, such that
every `f (j u)` is the image of an element with norm at most `C` times the size of `f (j u)`. Then
every uniform limit `g` of functions `f (j u)` is in the range of `f`. -/
theorem exists_apply_eq_of_forall_exists_dist_lt {X K Y D : Type*} [NormedAddCommGroup X]
    [CompleteSpace X] [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup Y] [AddCommGroup D]
    (f : X →+ C(K, Y)) {B C : ℝ} (hf : ∀ x z, ‖f x z‖ ≤ B * ‖x‖) (j : D →+ X)
    (hC : ∀ u r, 0 ≤ r → (∀ z, ‖f (j u) z‖ ≤ r) → ∃ x, f x = f (j u) ∧ ‖x‖ ≤ C * r) (g : C(K, Y))
    (hg : ∀ δ > 0, ∃ u, ∀ z, dist (f (j u) z) (g z) < δ) : ∃ x, f x = g := by
  let f' := f.mkNormedAddGroupHom |B| fun x ↦ (ContinuousMap.norm_le _ (by positivity)).2 fun z ↦
    (hf x z).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (norm_nonneg x))
  have hsurj : f'.SurjectiveOnWith (f.comp j).range (|C| + 1) := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨x, hx, hxC⟩ := hC u ‖f (j u)‖ (norm_nonneg _) (f (j u)).norm_coe_le_norm
    refine ⟨x, hx, hxC.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    linarith [le_abs_self C]
  obtain ⟨x, hx, -⟩ := controlled_closure_of_complete (by positivity) one_pos hsurj g <|
    Metric.mem_closure_iff.2 fun ε hε ↦ by
      obtain ⟨u, hu⟩ := hg (ε / 2) (half_pos hε)
      refine ⟨_, ⟨u, rfl⟩, lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).2 fun z ↦ ?_)
        (half_lt_self hε)⟩
      rw [dist_comm]
      exact (hu z).le
  exact ⟨x, hx⟩

end AddMonoidHom
