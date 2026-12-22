/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Partial sums of finitely many complex numbers

A finite family of complex numbers has a partial sum whose norm is at least a quarter of the sum of
the norms (`Complex.exists_subset_sum_norm_le`): each `‖z‖` is at most the sum of the positive and
negative parts of `re z` and `im z`, and each of these four parts is summed by a partial sum.
-/

public section

namespace Complex

/-- Some partial sum of finitely many complex numbers has norm at least a quarter of the sum of the
norms. -/
theorem exists_subset_sum_norm_le {ι : Type*} (F : Finset ι) (z : ι → ℂ) :
    ∃ E ⊆ F, ∑ k ∈ F, ‖z k‖ ≤ 4 * ‖∑ k ∈ E, z k‖ := by
  classical
  by_contra! h
  have key (f : ℂ →ₗ[ℝ] ℝ) (hf : ∀ w, f w ≤ ‖w‖) :
      4 * ∑ k ∈ F, max (f (z k)) 0 < ∑ k ∈ F, ‖z k‖ := by
    have h1 := h (F.filter fun k => 0 ≤ f (z k)) (Finset.filter_subset _ _)
    have h2 : ∑ k ∈ F, max (f (z k)) 0 = f (∑ k ∈ F.filter (fun k => 0 ≤ f (z k)), z k) := by
      rw [map_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ => by
        split_ifs with h <;> simp [h, le_of_not_ge]
    linarith [hf (∑ k ∈ F.filter (fun k => 0 ≤ f (z k)), z k)]
  have h1 := key reLm re_le_norm
  have h2 := key (-reLm) fun w => by simpa using re_le_norm (-w)
  have h3 := key imLm im_le_norm
  have h4 := key (-imLm) fun w => by simpa using im_le_norm (-w)
  simp only [LinearMap.neg_apply, reLm_coe, imLm_coe] at h1 h2 h3 h4
  have h5 : ∑ k ∈ F, ‖z k‖ ≤ ∑ k ∈ F, (max (z k).re 0 + max (-(z k).re) 0 +
      (max (z k).im 0 + max (-(z k).im) 0)) := Finset.sum_le_sum fun k _ => by
    have := norm_le_abs_re_add_abs_im (z k)
    rw [← max_zero_add_max_neg_zero_eq_abs_self, ← max_zero_add_max_neg_zero_eq_abs_self] at this
    simpa only [max_comm] using this
  simp only [Finset.sum_add_distrib] at h5
  linarith

end Complex
