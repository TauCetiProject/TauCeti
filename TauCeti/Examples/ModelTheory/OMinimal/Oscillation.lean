/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.ModelTheory.OMinimal.Monotonicity

/-!
# An oscillating function is not definable

The function `x ↦ x * sin (1 / x)` on `ℝ`, with value `0` at `0`, is continuous but changes
direction infinitely often near `0`. By the monotonicity theorem it is definable in no o-minimal
structure on `ℝ`.
-/

public section

open Filter Set
open scoped Real Topology

namespace TauCeti.OMinimalStructure

/-- The function `x ↦ x * sin (1 / x)`, with value `0` at `0`, is definable in no o-minimal
structure on `ℝ`. -/
theorem not_definableFunOn_mul_sin_inv (S : OMinimalStructure ℝ) :
    ¬ S.DefinableFunOn (fun x : Fin 1 → ℝ => x 0 * Real.sin (x 0)⁻¹) univ := by
  intro hf
  obtain ⟨F, hF⟩ := S.monotonicity (A := univ) (f := fun x => x * Real.sin x⁻¹) (by simpa using hf)
  -- Some interval `(0, ε)` avoids the exceptional set.
  obtain ⟨ε, hε, hεF⟩ : ∃ ε > 0, Disjoint (Ioo (0 : ℝ) ε) F := by
    have h : ((F : Set ℝ) \ {0})ᶜ ∈ 𝓝 (0 : ℝ) :=
      F.finite_toSet.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
    obtain ⟨ε, hε, h⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (mem_nhdsWithin_of_mem_nhds h)
    exact ⟨ε, hε, disjoint_left.2 fun x hx hxF => h hx ⟨hxF, hx.1.ne'⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
  -- The points `1 / t` with `t ≥ n * π` lie in this interval.
  have hmem {t : ℝ} (ht : n * π ≤ t) : t⁻¹ ∈ Ioo 0 ε := by
    have hnt : ε⁻¹ < t := hn.trans_le <|
      (le_mul_of_one_le_right n.cast_nonneg (by linarith [Real.two_le_pi])).trans ht
    exact ⟨inv_pos.2 ((inv_pos.2 hε).trans hnt), inv_lt_of_inv_lt₀ hε hnt⟩
  have h₀ := hmem le_rfl
  have h₁ : ((n + 1 : ℕ) * π)⁻¹ ∈ Ioo 0 ε := hmem (by push_cast; nlinarith [Real.pi_pos])
  have h₂ : (n * π + π / 2)⁻¹ ∈ Ioo 0 ε := hmem (by linarith [Real.pi_pos])
  have hzero (m : ℕ) : (m * π)⁻¹ * Real.sin ((m * π)⁻¹)⁻¹ = 0 := by simp [Real.sin_nat_mul_pi]
  have hne : (n * π)⁻¹ ≠ ((n + 1 : ℕ) * π)⁻¹ := by simp [Real.pi_ne_zero]
  obtain ⟨-, h | h | ⟨c, hc⟩⟩ := hF (Ioo 0 ε) (subset_sdiff.2 ⟨subset_univ _, hεF⟩) ordConnected_Ioo
  · exact hne (h.injOn h₀ h₁ ((hzero n).trans (hzero (n + 1)).symm))
  · exact hne (h.injOn h₀ h₁ ((hzero n).trans (hzero (n + 1)).symm))
  · have h := (hc _ h₂).trans ((hc _ h₀).symm.trans (hzero n))
    have hcos : |Real.cos (n * π)| = 1 := by simp [Real.cos_nat_mul_pi]
    rw [inv_inv, Real.sin_add_pi_div_two, mul_eq_zero] at h
    rcases h with h | h
    · exact h₂.1.ne' h
    · simp [h] at hcos

end TauCeti.OMinimalStructure
