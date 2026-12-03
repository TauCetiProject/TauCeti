/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trigonometric

/-!
# The parabolic maximum principle on `e^{-t} sin x` and on `u = t`

This file runs the weak maximum and minimum principles for the heat operator `∂ₜ - Δ`
(`TauCeti.le_of_deriv_le_laplacian_le_parabolicBoundary`,
`TauCeti.ge_of_laplacian_le_deriv_ge_parabolicBoundary`) on two explicit functions on the cylinder
`[0, T] × [0, π]`. Its parabolic boundary is the bottom `{0} × [0, π]` together with the lateral
side `[0, T] × {0, π}`; the top `{T} × (0, π)` is not part of it.

* **A solution.** `u(t, x) = e^{-t} sin x` solves the heat equation `∂ₜu = Δu`
  (`deriv_exp_neg_mul_sin_eq_laplacian`). It is at most `1` on the parabolic boundary, where it is
  `sin x` at the bottom and `0` on the lateral side, so the maximum principle bounds it by `1` on
  the whole cylinder (`exp_neg_mul_sin_le_one`). The bound is attained at the bottom point
  `(0, π / 2)`, which is therefore a maximum over the cylinder (`isMaxOn_exp_neg_mul_sin`), and
  it is attained nowhere else (`exp_neg_mul_sin_lt_one`): the maximum lies on the parabolic
  boundary, at `t = 0`.
* **A supersolution.** `u(t, x) = t` has `∂ₜu - Δu = 1 ≥ 0` (`deriv_id_sub_laplacian_const`), so
  it is a supersolution of the heat equation, and it is not a subsolution. The minimum principle
  applies to it: `u ≥ 0` on the parabolic boundary gives `u ≥ 0` on the cylinder, so its minimum
  `0` is attained on the bottom (`isMinOn_fst`). The maximum principle does not apply, and the
  maximum `T` of `u` is attained at every top point `(T, x)` (`isMaxOn_fst`), which for `T > 0`
  and `0 < x < π` is not on the parabolic boundary (`notMem_parabolicBoundary_of_mem_Ioo`).
* **The subsolution hypothesis is needed.** For supersolutions the conclusion of the maximum
  principle fails: `u(t, x) = t sin x` has `∂ₜu - Δu = (1 + t) sin x ≥ 0` on the cylinder and
  vanishes on the parabolic boundary, but `u(T, π / 2) = T > 0`
  (`not_forall_le_of_laplacian_le_deriv_le_parabolicBoundary`).

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.3.3, Theorem 4.
-/

public section

namespace TauCeti.Examples.ParabolicMaximumPrinciple

open InnerProductSpace Laplacian Set
open scoped Real

/-- The frontier of `[0, π]` is `{0, π}`, so the lateral side of the parabolic boundary of
`[0, T] × [0, π]` is `[0, T] × {0, π}`. -/
private theorem frontier_Icc_zero_pi : frontier (Icc 0 π) = {0, π} :=
  frontier_Icc Real.pi_pos.le

/-! ### The solution `e^{-t} sin x` -/

/-- `u(t, x) = e^{-t} sin x` solves the heat equation: `∂ₜu = Δu`, both sides being
`-e^{-t} sin x`. -/
theorem deriv_exp_neg_mul_sin_eq_laplacian (t x : ℝ) :
    deriv (fun s => Real.exp (-s) * Real.sin x) t =
      Δ (fun y => Real.exp (-t) * Real.sin y) x := by
  have hΔ : Δ (fun y => Real.exp (-t) * Real.sin y) x = -(Real.exp (-t) * Real.sin x) := by
    simp
  rw [hΔ, ((hasDerivAt_neg t).exp.mul_const (Real.sin x)).deriv]
  ring

/-- **The maximum principle on `e^{-t} sin x`.** On the cylinder `[0, T] × [0, π]`, the solution
`e^{-t} sin x` of the heat equation is at most `1`, its maximum on the parabolic boundary. -/
theorem exp_neg_mul_sin_le_one {T : ℝ} :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ Icc 0 π → Real.exp (-t) * Real.sin x ≤ 1 :=
  le_of_deriv_le_laplacian_le_parabolicBoundary (u := fun t x => Real.exp (-t) * Real.sin x)
    isCompact_Icc (by fun_prop) (fun _ _ _ _ => by fun_prop) (fun _ _ _ _ => by fun_prop)
    (fun t _ x _ => (deriv_exp_neg_mul_sin_eq_laplacian t x).le)
    (fun x _ => by simpa using Real.sin_le_one x)
    (fun t _ x hx => by
      rw [frontier_Icc_zero_pi] at hx
      rcases hx with rfl | rfl <;> simp)

/-- The maximum of `e^{-t} sin x` over the cylinder `[0, T] × [0, π]` is attained at the bottom
point `(0, π / 2)` of the parabolic boundary, where its value is `1`. -/
theorem isMaxOn_exp_neg_mul_sin {T : ℝ} :
    IsMaxOn (fun p : ℝ × ℝ => Real.exp (-p.1) * Real.sin p.2) (Icc 0 T ×ˢ Icc 0 π)
      (0, π / 2) := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  simpa using exp_neg_mul_sin_le_one ht hx

/-- Away from the point `(0, π / 2)`, `e^{-t} sin x < 1` for `t ≥ 0` and `x ∈ [0, π]`: the maximum
`1` of `e^{-t} sin x` over a cylinder `[0, T] × [0, π]` is attained only at that point of the
parabolic boundary. -/
theorem exp_neg_mul_sin_lt_one {t x : ℝ} (ht : 0 ≤ t) (hx : x ∈ Icc 0 π)
    (hne : (t, x) ≠ (0, π / 2)) : Real.exp (-t) * Real.sin x < 1 := by
  have hsin := Real.sin_le_one x
  rcases ht.eq_or_lt with rfl | htpos
  · -- At the bottom, `sin x = 1` on `[0, π]` only at `x = π / 2`.
    have hx' : x ≠ π / 2 := fun h => hne (by rw [h])
    simp only [neg_zero, Real.exp_zero, one_mul]
    refine hsin.lt_of_ne fun h => hx' ?_
    -- `sin x = cos (x - π / 2)`, and `cos` is `1` on `(-2π, 2π)` only at `0`.
    rw [← Real.cos_sub_pi_div_two, Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hx.1, Real.pi_pos])
      (by linarith [hx.2, Real.pi_pos])] at h
    linarith
  · -- At positive times the factor `e^{-t}` is strictly below `1`.
    calc Real.exp (-t) * Real.sin x ≤ Real.exp (-t) * 1 :=
          mul_le_mul_of_nonneg_left hsin (Real.exp_pos _).le
      _ < 1 := by rw [mul_one]; exact Real.exp_lt_one_iff.mpr (by linarith)

/-! ### The supersolution `u = t` -/

/-- `u(t, x) = t` has `∂ₜu - Δu = 1`: it is a supersolution of the heat equation and not a
subsolution. -/
theorem deriv_id_sub_laplacian_const (t x : ℝ) :
    deriv (fun s : ℝ => s) t - Δ (fun _ : ℝ => t) x = 1 := by
  rw [laplacian_const, deriv_id'']
  simp

/-- **The minimum principle on `u = t`.** On the cylinder `[0, T] × [0, π]`, the supersolution
`u(t, x) = t` of the heat equation is nonnegative, its minimum on the parabolic boundary, so its
minimum over the cylinder is attained at every bottom point `(0, x)`. -/
theorem isMinOn_fst {T : ℝ} (x : ℝ) :
    IsMinOn (fun p : ℝ × ℝ => p.1) (Icc 0 T ×ˢ Icc 0 π) (0, x) := by
  -- The bound is derived from the minimum principle, whose hypotheses this check exercises.
  have h := ge_of_laplacian_le_deriv_ge_parabolicBoundary (u := fun t (_ : ℝ) => t)
    (K := Icc 0 π) (T := T) (m := 0) isCompact_Icc (by fun_prop) (fun _ _ _ _ => by fun_prop)
    (fun _ _ _ _ => by fun_prop)
    (fun t _ x _ => by linarith [deriv_id_sub_laplacian_const t x]) (fun _ _ => le_rfl)
    (fun _ ht _ _ => ht.1)
  rintro ⟨t, y⟩ ⟨ht, hy⟩
  exact h ht hy

/-- The maximum `T` of the supersolution `u(t, x) = t` over the cylinder `[0, T] × [0, π]` is
attained at every top point `(T, x)`. For `T > 0` and `0 < x < π` such a point is not on the
parabolic boundary (`notMem_parabolicBoundary_of_mem_Ioo`): no maximum principle forbids it, since
`u` is not a subsolution. -/
theorem isMaxOn_fst {T : ℝ} (x : ℝ) :
    IsMaxOn (fun p : ℝ × ℝ => p.1) (Icc 0 T ×ˢ Icc 0 π) (T, x) := by
  rintro ⟨t, y⟩ ⟨ht, -⟩
  exact ht.2

/-- For `T > 0` and `0 < x < π`, the top point `(T, x)` of the cylinder `[0, T] × [0, π]` lies
neither on the bottom `{0} × [0, π]` nor on the lateral side `[0, T] × {0, π}` of its parabolic
boundary. -/
theorem notMem_parabolicBoundary_of_mem_Ioo {T x : ℝ} (hT : 0 < T) (hx : x ∈ Ioo 0 π) :
    (T, x) ∉ ({0} : Set ℝ) ×ˢ Icc 0 π ∪ Icc 0 T ×ˢ frontier (Icc 0 π) := by
  rw [frontier_Icc_zero_pi]
  rintro (⟨hT0, -⟩ | ⟨-, hx0 | hxπ⟩)
  · exact hT.ne' hT0
  · exact hx.1.ne' hx0
  · exact hx.2.ne hxπ

/-! ### The subsolution hypothesis is needed -/

/-- The weak maximum principle fails for supersolutions. For every `T > 0` there is a function `u`
on the cylinder `[0, T] × [0, π]`, continuous there and smooth inside, with `Δu ≤ ∂ₜu` in the open
cylinder and `u ≤ 0` on the parabolic boundary, but not `u ≤ 0` on the cylinder: the function
`u(t, x) = t sin x` at the point `(T, π / 2)`. So the subsolution hypothesis of
`TauCeti.le_of_deriv_le_laplacian_le_parabolicBoundary` cannot be replaced by the supersolution
one. -/
theorem not_forall_le_of_laplacian_le_deriv_le_parabolicBoundary {T : ℝ} (hT : 0 < T) :
    ¬ ∀ u : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ Icc 0 π) →
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior (Icc 0 π) → ContDiffAt ℝ 2 (u t) x) →
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior (Icc 0 π) →
        DifferentiableAt ℝ (fun s => u s x) t) →
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior (Icc 0 π) →
        Δ (u t) x ≤ deriv (fun s => u s x) t) →
      (∀ ⦃x⦄, x ∈ Icc 0 π → u 0 x ≤ 0) →
      (∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ frontier (Icc 0 π) → u t x ≤ 0) →
      ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ Icc 0 π → u t x ≤ 0 := by
  intro h
  have hle := h (fun t x => t * Real.sin x) (by fun_prop) (fun _ _ _ _ => by fun_prop)
    (fun _ _ _ _ => by fun_prop)
    (fun t ht x hx => by
      rw [interior_Icc] at hx
      have hs := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
      have hΔ := laplacian_const_mul_sin_const_mul t 1 x
      simp only [one_mul, one_pow, neg_one_mul] at hΔ
      rw [hΔ]
      simp only [deriv_mul_const_field', deriv_id'', one_mul]
      nlinarith [ht.1])
    (fun _ _ => by simp)
    (fun t _ x hx => by
      rw [frontier_Icc_zero_pi] at hx
      rcases hx with rfl | rfl <;> simp)
    (show T ∈ Icc 0 T from ⟨hT.le, le_rfl⟩)
    (show π / 2 ∈ Icc 0 π from ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  simp only [Real.sin_pi_div_two, mul_one] at hle
  linarith

end TauCeti.Examples.ParabolicMaximumPrinciple
