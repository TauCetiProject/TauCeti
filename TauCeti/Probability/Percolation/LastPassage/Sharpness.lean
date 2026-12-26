/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.LastPassage.Basic
import Mathlib.Topology.UrysohnsLemma

/-!
# Sharpness of the last passage stability bound

On any nondegenerate interval one can realize the full error budget of every line
along a single path. Each line moves from its lower extreme to its upper extreme
during its own segment of the path.
-/

public section

open Set

namespace TauCeti.LastPassage

/-- The factor two in `abs_value_sub_value_le` is sharp for every choice of linewise
error bounds, even for continuous lines compared with the zero family. -/
theorem isGreatest_value_of_abs_le {n : ℕ} {x y : ℝ} (hxy : x < y)
    {c : Fin (n + 1) → ℝ} (hc : ∀ i, 0 ≤ c i) :
    IsGreatest {v | ∃ f : Fin (n + 1) → ℝ → ℝ, (∀ i, Continuous (f i)) ∧
      (∀ i t, t ∈ Icc x y → |f i t| ≤ c i) ∧ value f x y = v} (2 * ∑ i, c i) := by
  have upper (f : Fin (n + 1) → ℝ → ℝ) (hf : ∀ i t, t ∈ Icc x y → |f i t| ≤ c i) :
      value f x y ≤ 2 * ∑ i, c i := by
    have hz : value (fun _ : Fin (n + 1) ↦ fun _ ↦ 0) x y = 0 :=
      value_eq_of_forall_pathWeight_eq hxy.le fun τ _ ↦ by simp [pathWeight_def]
    simpa only [hz, zero_add] using value_le_add_of_abs_sub_le
      (f := f) (g := fun _ _ ↦ 0) (c := c) hxy.le (by simpa using hf)
  refine ⟨?_, ?_⟩
  · let τ : Fin (n + 2) → ℝ := fun j ↦ x + j.val * ((y - x) / (n + 1 : ℝ))
    have hm : StrictMono τ := by
      intro i j hij
      exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij)
        (div_pos (sub_pos.mpr hxy) (by positivity))) _
    have hτ : τ ∈ jumpTimes n x y := by
      refine mem_jumpTimes.mpr ⟨by simp [τ], ?_, hm.monotone⟩
      simp [τ, mul_div_cancel₀ _ (show (n : ℝ) + 1 ≠ 0 by positivity)]
    choose u h₀ h₁ hu using fun i : Fin (n + 1) ↦
      exists_continuous_zero_one_of_isClosed isClosed_singleton isClosed_singleton
        (disjoint_singleton.mpr (hm (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).ne)
    let f (i : Fin (n + 1)) (t : ℝ) := (2 * u i t - 1) * c i
    have hf (i) : Continuous (f i) := by unfold f; fun_prop
    have hb (i t) (_ : t ∈ Icc x y) : |f i t| ≤ c i := by
      unfold f
      rw [abs_mul, abs_of_nonneg (hc i)]
      exact mul_le_of_le_one_left (hc i) (abs_le.mpr (by
        obtain ⟨hl, hr⟩ := hu i t
        constructor <;> linarith))
    refine ⟨f, hf, hb, le_antisymm (upper f hb) ?_⟩
    refine le_trans ?_ (pathWeight_le_value hτ
      (bddAbove_image_pathWeight fun i ↦ (hf i).continuousOn))
    rw [pathWeight_def, Finset.mul_sum]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    simp [f, h₀ i (mem_singleton _), h₁ i (mem_singleton _), two_mul, sub_neg_eq_add]
  · rintro _ ⟨f, _, hf, rfl⟩
    exact upper f hf

end TauCeti.LastPassage
