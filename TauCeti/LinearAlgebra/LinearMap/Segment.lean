/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic

/-!
# Nonnegative combinations of two linear maps joined by a segment of bijections

If every point `(1 - τ) f + τ g`, `τ ∈ [0, 1]`, of the segment between two linear maps is
bijective, then so is every combination `r f + s g` with real `r, s ≥ 0` not both zero
(`LinearMap.bijective_smul_add_smul_of_forall_mem_Icc`): it is `r + s` times the point
`τ = s / (r + s)` of the segment. So a straight-line homotopy of invertible maps stays one after its
ends are rescaled by positive numbers. More generally, for weights `k, l ≥ 0` and `τ ∈ [0, 1]`, the
point `(1 - τ) k f + τ l g` is bijective whenever `(1 - τ) k + τ l > 0`
(`LinearMap.bijective_smul_smul_add_smul_smul_of_forall_mem_Icc`). In particular, the segment
between two positive multiples of one bijective map consists of bijections
(`LinearMap.bijective_smul_smul_add_smul_smul`).
-/

public section

open Function Set

namespace LinearMap

/-- If every point of the segment between two linear maps is bijective, then so is every
combination `r f + s g` with real `r, s ≥ 0` not both zero. -/
theorem bijective_smul_add_smul_of_forall_mem_Icc {𝕜 X Y : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y] {f g : X →ₗ[𝕜] Y}
    (h : ∀ τ ∈ Icc (0 : ℝ) 1, Bijective ((1 - τ : 𝕜) • f + (τ : 𝕜) • g)) {r s : ℝ} (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hrs : 0 < r + s) : Bijective ((r : 𝕜) • f + (s : 𝕜) • g) := by
  have hne : (r + s : 𝕜) ≠ 0 := by exact_mod_cast hrs.ne'
  have hτ : s / (r + s) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs hrs.le, (div_le_one hrs).2 (le_add_of_nonneg_left hr)⟩
  -- `r f + s g` is `r + s` times the point `τ = s / (r + s)` of the segment.
  have key : (r : 𝕜) • f + (s : 𝕜) • g =
      (r + s : 𝕜) • ((1 - (s / (r + s) : ℝ) : 𝕜) • f + ((s / (r + s) : ℝ) : 𝕜) • g) := by
    rw [smul_add, smul_smul, smul_smul]
    push_cast
    congr 2 <;> field_simp
    ring
  rw [key]
  exact (LinearEquiv.smulOfNeZero 𝕜 Y _ hne).bijective.comp (h _ hτ)

/-- If every point of the segment between `f` and `g` is bijective, so is
`(1 - τ) k f + τ l g` for `τ ∈ [0, 1]` and real weights `k, l ≥ 0` with `(1 - τ) k + τ l > 0`. -/
theorem bijective_smul_smul_add_smul_smul_of_forall_mem_Icc {𝕜 X Y : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y] {f g : X →ₗ[𝕜] Y}
    (h : ∀ τ ∈ Icc (0 : ℝ) 1, Bijective ((1 - τ : 𝕜) • f + (τ : 𝕜) • g)) {τ k l : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hk : 0 ≤ k) (hl : 0 ≤ l) (hkl : 0 < (1 - τ) * k + τ * l) :
    Bijective ((1 - τ : 𝕜) • (k : 𝕜) • f + (τ : 𝕜) • (l : 𝕜) • g) := by
  have := bijective_smul_add_smul_of_forall_mem_Icc h (mul_nonneg (sub_nonneg.2 hτ.2) hk)
    (mul_nonneg hτ.1 hl) hkl
  rwa [RCLike.ofReal_mul, RCLike.ofReal_mul, RCLike.ofReal_sub, RCLike.ofReal_one, ← smul_smul,
    ← smul_smul] at this

/-- The segment between two positive multiples `r f` and `s f` of a bijective linear map `f`
consists of bijective maps. -/
theorem bijective_smul_smul_add_smul_smul {𝕜 X Y : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y] {f : X →ₗ[𝕜] Y}
    (hf : Bijective f) {τ r s : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hr : 0 < r) (hs : 0 < s) :
    Bijective ((1 - τ : 𝕜) • (r : 𝕜) • f + (τ : 𝕜) • (s : 𝕜) • f) := by
  have hpos : 0 < (1 - τ) * r + τ * s := by
    rcases hτ.2.eq_or_lt with rfl | hτ₁
    · simpa using hs
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hτ₁) hr) (mul_nonneg hτ.1 hs.le)
  exact bijective_smul_smul_add_smul_smul_of_forall_mem_Icc
    (fun σ _ ↦ by rwa [← add_smul, sub_add_cancel, one_smul]) hτ hr.le hs.le hpos

end LinearMap
