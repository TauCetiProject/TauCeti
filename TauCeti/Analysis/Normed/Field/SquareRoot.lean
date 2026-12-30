/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuous functions whose square is close to a constant

If the square of a continuous function on a connected set is close to `m²`, the function itself is
close to one of `m` and `-m`, the same one on the whole set. For functions whose square is exactly
constant this is `IsPreconnected.eq_or_eq_neg_of_sq_eq` in Mathlib.

## Main results

* `IsPreconnected.exists_forall_norm_sub_mul_norm_le`: if `‖f² - m²‖ < ‖m‖²` on a preconnected set,
  then `‖f - κ‖ ‖m‖ ≤ ‖f² - m²‖` there, for a constant `κ` which is `m` or `-m`.
-/

public section

/-- Let `f` be continuous on a preconnected set with `‖f² - m²‖ < ‖m‖²`. Then `f` stays close to one
of the two square roots `κ = ± m` of `m²`, with `‖f - κ‖ ‖m‖ ≤ ‖f² - m²‖`. -/
theorem IsPreconnected.exists_forall_norm_sub_mul_norm_le {X 𝕜 : Type*} [TopologicalSpace X]
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] {H : Set X} (hH : IsPreconnected H) {f : X → 𝕜}
    (hf : ContinuousOn f H) {m : 𝕜} (h : ∀ x ∈ H, ‖f x ^ 2 - m ^ 2‖ < ‖m‖ ^ 2) :
    ∃ κ, (κ = m ∨ κ = -m) ∧ ∀ x ∈ H, ‖f x - κ‖ * ‖m‖ ≤ ‖f x ^ 2 - m ^ 2‖ := by
  have hprod (x : X) : ‖f x - m‖ * ‖f x + m‖ = ‖f x ^ 2 - m ^ 2‖ := by
    rw [← norm_mul]
    ring_nf
  have hsum (x : X) : 2 * ‖m‖ ≤ ‖f x - m‖ + ‖f x + m‖ := by
    have h₂ : ‖(2 : ℝ) • m‖ = 2 * ‖m‖ := by simp [norm_smul]
    rw [← h₂, two_smul, add_comm ‖f x - m‖]
    exact (by abel_nf : m + m = (f x + m) - (f x - m)) ▸ norm_sub_le _ _
  -- If the distances to `m` and `-m` agree, both are at least `‖m‖`.
  have hne : ∀ x ∈ H, ‖f x - m‖ ≠ ‖f x + m‖ := fun x hx he ↦ by
    have h₁ := h x hx
    have h₂ := hsum x
    rw [← hprod, he] at h₁
    rw [he] at h₂
    nlinarith [norm_nonneg m]
  have hc₁ : ContinuousOn (fun x ↦ ‖f x - m‖) H := (hf.sub continuousOn_const).norm
  have hc₂ : ContinuousOn (fun x ↦ ‖f x + m‖) H := (hf.add continuousOn_const).norm
  by_cases hlt : ∃ x ∈ H, ‖f x + m‖ < ‖f x - m‖
  · obtain ⟨x₁, hx₁, hlt⟩ := hlt
    refine ⟨-m, .inr rfl, fun x hx ↦ ?_⟩
    have hle : ‖f x + m‖ ≤ ‖f x - m‖ := le_of_not_gt fun hgt ↦ by
      obtain ⟨y, hy, he⟩ := hH.intermediate_value₂ hx hx₁ hc₁ hc₂ hgt.le hlt.le
      exact hne y hy he
    rw [sub_neg_eq_add, ← hprod, mul_comm ‖f x - m‖]
    gcongr
    linarith [hsum x]
  · push Not at hlt
    refine ⟨m, .inl rfl, fun x hx ↦ ?_⟩
    rw [← hprod]
    gcongr
    linarith [hsum x, hlt x hx]
