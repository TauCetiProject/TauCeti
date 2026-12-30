/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The lower envelope of a convex set

For a convex set `C ⊆ ℝ × E`, the lower ends `v ↦ sInf {t | (t, v) ∈ C}` of its vertical fibres
form a convex function on every convex set of base points over which these fibres are nonempty
and bounded below (`Convex.convexOn_sInf_fiber`). When `C` is the strict epigraph over `s` of a
real-valued function, the lower envelope is that function. In general it describes only the lower
boundary of `C`, which is how it is used for the boundary charts of convex domains.
-/

public section

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- **The lower envelope of a convex set is convex.** Let `C ⊆ ℝ × E` be convex and `s ⊆ E`
convex, and suppose that over every `v ∈ s` the fibre `{t | (t, v) ∈ C}` is nonempty and
bounded below. Then `v ↦ sInf {t | (t, v) ∈ C}` is convex on `s`. -/
theorem Convex.convexOn_sInf_fiber {C : Set (ℝ × E)} (hC : Convex ℝ C) {s : Set E}
    (hs : Convex ℝ s) (hne : ∀ v ∈ s, {t : ℝ | (t, v) ∈ C}.Nonempty)
    (hbdd : ∀ v ∈ s, BddBelow {t : ℝ | (t, v) ∈ C}) :
    ConvexOn ℝ s fun v ↦ sInf {t : ℝ | (t, v) ∈ C} := by
  refine ⟨hs, fun v₁ hv₁ v₂ hv₂ a b ha hb hab ↦ ?_⟩
  -- Compare with convex combinations of points of `C` almost at the lower ends.
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨t₁, ht₁, ht₁ε⟩ := exists_lt_of_csInf_lt (hne v₁ hv₁) (lt_add_of_pos_right _ hε)
  obtain ⟨t₂, ht₂, ht₂ε⟩ := exists_lt_of_csInf_lt (hne v₂ hv₂) (lt_add_of_pos_right _ hε)
  have hmem := hC ht₁ ht₂ ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hmem
  have hle := csInf_le (hbdd _ (hs hv₁ hv₂ ha hb hab)) hmem
  have hε' : a * ε + b * ε = ε := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left ht₁ε.le ha, mul_le_mul_of_nonneg_left ht₂ε.le hb]
