/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Convex.Strong.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Basic
import TauCeti.Analysis.Convex.Midpoint.Basic

/-!
# Semiconcave functions

We use `StrongConcaveOn s (-C) u` for semiconcavity with constant `C` on a real normed space,
and `StrongConvexOn s (-C) u` for semiconvexity. In a real inner product space semiconcavity
is equivalent to concavity of `x ↦ u x - C / 2 * ‖x‖ ^ 2`, by `strongConcaveOn_iff_convex`.

A semiconcave function has second differences bounded by `C ‖z‖ ^ 2`. Conversely, a lower
semicontinuous function on a convex set whose second differences are so bounded is semiconcave
with constant `C`. Both conditions concern one line at a time, and on the real line the bound says
that `-(u - C / 2 ‖·‖ ^ 2)` is midpoint convex, which Jensen's theorem
`TauCeti.convexOn_of_midpoint` upgrades to convexity.

## Main results

* `StrongConcaveOn.sub_two_mul_add_le`: a semiconcave function with constant `C` satisfies
  `u (x + z) - 2 u x + u (x - z) ≤ C ‖z‖ ^ 2` whenever `x ± z ∈ s`.
* `TauCeti.strongConcaveOn_neg_iff_forall_sub_two_mul_add_le`: for lower semicontinuous `u` on a
  convex subset of a real normed space, semiconcavity with constant `C` is equivalent to this
  bound on second differences.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §3.3.3.
-/

public section

noncomputable section

open Set
open scoped InnerProductSpace NNReal

namespace TauCeti

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {u : E → ℝ}

/-- A semiconcave function with constant `C` has second differences at most `C ‖z‖ ^ 2`. -/
theorem _root_.StrongConcaveOn.sub_two_mul_add_le {C : ℝ} (hu : StrongConcaveOn s (-C) u)
    {x z : E} (h₁ : x + z ∈ s) (h₂ : x - z ∈ s) :
    u (x + z) - 2 * u x + u (x - z) ≤ C * ‖z‖ ^ 2 := by
  have h := hu.2 h₁ h₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hx : (1 / 2 : ℝ) • (x + z) + (1 / 2 : ℝ) • (x - z) = x := by module
  have hz : x + z - (x - z) = (2 : ℝ) • z := by module
  simp only [hx, hz, norm_smul, Real.norm_two, smul_eq_mul] at h
  linear_combination 2 * h

/-- The bound on second differences gives semiconcavity on the real line, where `‖·‖ ^ 2` satisfies
the parallelogram law: the bound says that `-(f - C / 2 ‖·‖ ^ 2)` is midpoint convex, and
`TauCeti.convexOn_of_midpoint`, Jensen's theorem, upgrades midpoint convexity. -/
private theorem strongConcaveOn_neg_of_forall_sub_two_mul_add_le {T : Set ℝ} {f : ℝ → ℝ} {C : ℝ}
    (hT : Convex ℝ T) (hf : LowerSemicontinuousOn f T)
    (h : ∀ t r, t + r ∈ T → t - r ∈ T → f (t + r) - 2 * f t + f (t - r) ≤ C * ‖r‖ ^ 2) :
    StrongConcaveOn T (-C) f := by
  rw [strongConcaveOn_iff_convex, ← neg_convexOn_iff]
  refine convexOn_of_midpoint hT ?_ fun x hx y hy ↦ ?_
  · have hq : LowerSemicontinuousOn (fun x : ℝ ↦ -C / 2 * ‖x‖ ^ 2) T :=
      (continuous_const.mul (continuous_norm.pow 2)).lowerSemicontinuous.lowerSemicontinuousOn T
    exact continuous_neg.comp_lowerSemicontinuousOn_antitone (hf.add hq) fun _ _ h ↦ neg_le_neg h
  · have hmx : midpoint ℝ x y + (2⁻¹ : ℝ) • (x - y) = x := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]
      module
    have hmy : midpoint ℝ x y - (2⁻¹ : ℝ) • (x - y) = y := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]
      module
    have h' := h (midpoint ℝ x y) ((2⁻¹ : ℝ) • (x - y)) (by rwa [hmx]) (by rwa [hmy])
    have hpar := parallelogram_law_with_norm ℝ (midpoint ℝ x y) ((2⁻¹ : ℝ) • (x - y))
    rw [hmx, hmy] at h' hpar
    simp only [Pi.neg_apply]
    linear_combination (1 / 2 : ℝ) * h' - C / 4 * hpar

/-- **Second differences characterize semiconcavity.** On a convex subset of a real normed space,
a lower semicontinuous function is semiconcave with constant `C` if and only if
`u (x + z) - 2 u x + u (x - z) ≤ C ‖z‖ ^ 2` whenever `x ± z` lie in the set. -/
theorem strongConcaveOn_neg_iff_forall_sub_two_mul_add_le {C : ℝ} (hs : Convex ℝ s)
    (hu : LowerSemicontinuousOn u s) :
    StrongConcaveOn s (-C) u ↔
      ∀ x z, x + z ∈ s → x - z ∈ s → u (x + z) - 2 * u x + u (x - z) ≤ C * ‖z‖ ^ 2 := by
  refine ⟨fun h x z h₁ h₂ ↦ h.sub_two_mul_add_le h₁ h₂,
    fun h ↦ ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  -- On the line through the endpoints the second-difference constant is scaled by ‖y - x‖².
  set ℓ : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y with hℓ
  have hℓc : Continuous ℓ := by
    rw [hℓ]
    exact AffineMap.lineMap_continuous
  have hℓ' (t r : ℝ) : ℓ (t + r) = ℓ t + r • (y - x) ∧ ℓ (t - r) = ℓ t - r • (y - x) := by
    simp only [hℓ, AffineMap.lineMap_apply_module']
    constructor <;> module
  have hline (t r : ℝ) (h₁ : t + r ∈ ℓ ⁻¹' s) (h₂ : t - r ∈ ℓ ⁻¹' s) :
      (u ∘ ℓ) (t + r) - 2 * (u ∘ ℓ) t + (u ∘ ℓ) (t - r) ≤ C * ‖y - x‖ ^ 2 * ‖r‖ ^ 2 := by
    rw [mem_preimage, (hℓ' t r).1] at h₁
    rw [mem_preimage, (hℓ' t r).2] at h₂
    have h' := h (ℓ t) (r • (y - x)) h₁ h₂
    rw [norm_smul, mul_pow] at h'
    simp only [Function.comp_apply, (hℓ' t r).1, (hℓ' t r).2]
    linear_combination h'
  have e₀ : ℓ 0 = x := by rw [hℓ, AffineMap.lineMap_apply_zero]
  have e₁ : ℓ 1 = y := by rw [hℓ, AffineMap.lineMap_apply_one]
  have e : ℓ b = a • x + b • y := by
    obtain rfl : a = 1 - b := by linarith
    rw [hℓ, AffineMap.lineMap_apply_module]
  have hx₀ : (0 : ℝ) ∈ ℓ ⁻¹' s := by rwa [mem_preimage, e₀]
  have hy₁ : (1 : ℝ) ∈ ℓ ⁻¹' s := by rwa [mem_preimage, e₁]
  have h' : a * u x + b * u y + a * b * (-(C * ‖y - x‖ ^ 2) / 2) ≤ u (a • x + b • y) := by
    simpa only [Function.comp_apply, e₀, e₁, smul_eq_mul, mul_zero, mul_one, zero_add, zero_sub,
      norm_neg, norm_one, one_pow, e] using
      (strongConcaveOn_neg_of_forall_sub_two_mul_add_le (hs.affine_preimage ℓ)
        (hu.comp hℓc.continuousOn (mapsTo_preimage ℓ s)) hline).2 hx₀ hy₁ ha hb hab
  simp only [smul_eq_mul]
  rw [norm_sub_rev x y]
  linear_combination h'

end Normed

end TauCeti
