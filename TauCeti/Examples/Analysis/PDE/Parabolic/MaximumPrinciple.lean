/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trigonometric

/-!
# The parabolic maximum principle on explicit functions on `(0, π)`

On the cylinder `[0, T] × [0, π]`, the weak maximum principle for the heat equation
(`TauCeti.le_of_deriv_le_laplacian_le_parabolicBoundary`) bounds a subsolution `∂ₜu ≤ Δu` by its
values on the parabolic boundary, the bottom `{0} × [0, π]` together with the lateral side
`[0, T] × {0, π}`; the minimum principle (`TauCeti.ge_of_laplacian_le_deriv_ge_parabolicBoundary`)
bounds a supersolution `Δu ≤ ∂ₜu` from below in the same way. This file checks both on explicit
functions, with time as the first variable.

* **A solution.** `u(t, x) = e^{-t} sin x` solves the heat equation `∂ₜu = Δu`
  (`deriv_exp_neg_mul_sin_eq_laplacian`). It is at most `1` on the parabolic boundary, so the
  maximum principle bounds it by `1` on the whole cylinder, and this bound is attained at the
  bottom point `(0, π / 2)` (`isMaxOn_exp_neg_mul_sin`). That is the only point of the cylinder
  where `u = 1` (`exp_neg_mul_sin_eq_one_iff`): the maximum lies on the parabolic boundary, as the
  principle requires.
* **A supersolution.** `u(t, x) = t` has `∂ₜu - Δu = 1`, so it is a supersolution and nowhere a
  subsolution (`laplacian_const_lt_deriv_id`). The minimum principle bounds it below by its minimum
  `0` on the parabolic boundary (`isMinOn_fst`). Its maximum `T` is attained at every point of the
  top `{T} × [0, π]` (`isMaxOn_fst`), including the points `(T, x)`, `0 < x < π`, which are not on
  the parabolic boundary. The maximum principle does not forbid this, since `u` is not a
  subsolution.
* **The subsolution hypothesis is needed.** For supersolutions the conclusion of the maximum
  principle fails: `u(t, x) = t sin x` has `∂ₜu - Δu = (1 + t) sin x ≥ 0` on the cylinder and
  vanishes on the parabolic boundary, but `u(T, π / 2) = T > 0`
  (`not_forall_le_of_laplacian_le_deriv_le_parabolicBoundary`).

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, Section 2.3.3, Theorem 4
  (the weak maximum principle for the heat equation).
-/

public section

namespace TauCeti.Examples.ParabolicMaximumPrinciple

open Set Real InnerProductSpace Laplacian

/-- On the real line, the Laplacian of `y ↦ c sin y` is `-c sin y`. -/
private theorem laplacian_const_mul_sin (c x : ℝ) :
    Δ (fun y ↦ c * sin y) x = -(c * sin x) := by
  have h : (fun y ↦ c * sin y) = c • fun y ↦ sin (1 * y) := by
    ext y
    simp
  rw [h, laplacian_smul c (by fun_prop), laplacian_sin_const_mul]
  simp

/-- The frontier of `[0, π]` is `{0, π}`, and `sin` vanishes there. -/
private theorem sin_eq_zero_of_mem_frontier {x : ℝ} (hx : x ∈ frontier (Icc 0 π)) : sin x = 0 := by
  rw [frontier_Icc pi_pos.le] at hx
  rcases hx with rfl | rfl
  · exact sin_zero
  · exact sin_pi

/-- `u(t, x) = e^{-t} sin x` solves the heat equation `∂ₜu = Δu`. -/
theorem deriv_exp_neg_mul_sin_eq_laplacian (t x : ℝ) :
    deriv (fun s ↦ exp (-s) * sin x) t = Δ (fun y ↦ exp (-t) * sin y) x := by
  have h : HasDerivAt (fun s ↦ exp (-s) * sin x) (-(exp (-t) * sin x)) t := by
    convert ((hasDerivAt_neg t).exp).mul_const (sin x) using 1
    ring
  rw [h.deriv, laplacian_const_mul_sin]

/-- `u(t, x) = e^{-t} sin x` attains its maximum over the cylinder `[0, T] × [0, π]` at the point
`(0, π / 2)` of the bottom of the cylinder. The bound `u ≤ 1` is the conclusion of the weak
maximum principle, since `u ≤ 1` on the parabolic boundary. -/
theorem isMaxOn_exp_neg_mul_sin {T : ℝ} :
    IsMaxOn (Function.uncurry fun t x ↦ exp (-t) * sin x) (Icc 0 T ×ˢ Icc 0 π) (0, π / 2) := by
  rintro ⟨t, x⟩ hp
  have hle := le_of_deriv_le_laplacian_le_parabolicBoundary (u := fun t x ↦ exp (-t) * sin x)
    (T := T) (m := 1) isCompact_Icc (by fun_prop) (fun _ _ _ _ ↦ by fun_prop)
    (fun _ _ _ _ ↦ by fun_prop)
    (fun t _ x _ ↦ (deriv_exp_neg_mul_sin_eq_laplacian t x).le)
    (fun x _ ↦ by simpa using sin_le_one x)
    (fun t _ x hx ↦ by simp [sin_eq_zero_of_mem_frontier hx]) hp.1 hp.2
  simpa using hle

/-- On the cylinder `[0, ∞) × [0, π]`, `e^{-t} sin x = 1` holds only at `(0, π / 2)`: the maximum
of `u(t, x) = e^{-t} sin x` over each cylinder `[0, T] × [0, π]` lies on the parabolic boundary. -/
theorem exp_neg_mul_sin_eq_one_iff {t x : ℝ} (ht : 0 ≤ t) (hx : x ∈ Icc 0 π) :
    exp (-t) * sin x = 1 ↔ t = 0 ∧ x = π / 2 := by
  refine ⟨fun h ↦ ?_, fun ⟨h₀, h₁⟩ ↦ by simp [h₀, h₁]⟩
  have hexp : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hsin : sin x ≤ 1 := sin_le_one x
  have hsin₀ : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2
  have hexp₁ : exp (-t) = 1 := by nlinarith [exp_pos (-t)]
  have hsin₁ : sin x = 1 := by nlinarith [exp_pos (-t)]
  refine ⟨by simpa using exp_eq_one_iff (-t) |>.mp hexp₁, ?_⟩
  have hcos : cos x = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [sin_sq_add_cos_sq x])
  exact injOn_cos hx ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (hcos.trans cos_pi_div_two.symm)

/-- `u(t, x) = t` is a strict supersolution of the heat equation, `Δu < ∂ₜu`, at every point. In
particular it is nowhere a subsolution. -/
theorem laplacian_const_lt_deriv_id (t x : ℝ) :
    Δ (fun _ : ℝ ↦ t) x < deriv (fun s : ℝ ↦ s) t := by
  rw [laplacian_const]
  simp

/-- `u(t, x) = t` attains its minimum `0` over the cylinder `[0, T] × [0, π]` at every point
`(0, x)` of the bottom. The bound `0 ≤ u` is the conclusion of the weak minimum principle, since
`u` is a supersolution and `0 ≤ u` on the parabolic boundary. -/
theorem isMinOn_fst {T x : ℝ} : IsMinOn Prod.fst (Icc 0 T ×ˢ Icc 0 π) (0, x) := by
  rintro ⟨t, y⟩ hp
  -- The bound `0 ≤ t` is read off `hp` too; it is derived from the minimum principle to check
  -- that `u = t` meets its hypotheses.
  have hge := ge_of_laplacian_le_deriv_ge_parabolicBoundary (u := fun t (_ : ℝ) ↦ t)
    (T := T) (m := 0) isCompact_Icc (by fun_prop) (fun _ _ _ _ ↦ by fun_prop)
    (fun _ _ _ _ ↦ by fun_prop) (fun t _ x _ ↦ (laplacian_const_lt_deriv_id t x).le)
    (fun _ _ ↦ le_rfl) (fun t ht _ _ ↦ ht.1) hp.1 hp.2
  simpa using hge

/-- `u(t, x) = t` attains its maximum `T` over the cylinder `[0, T] × [0, π]` at every point
`(T, x)` of the top, also when `0 < x < π`, where `(T, x)` is not on the parabolic boundary. This
does not contradict the maximum principle, since `u` is not a subsolution
(`laplacian_const_lt_deriv_id`). -/
theorem isMaxOn_fst {T x : ℝ} : IsMaxOn Prod.fst (Icc 0 T ×ˢ Icc 0 π) (T, x) :=
  fun _ hp ↦ hp.1.2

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
        DifferentiableAt ℝ (fun s ↦ u s x) t) →
      (∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior (Icc 0 π) →
        Δ (u t) x ≤ deriv (fun s ↦ u s x) t) →
      (∀ ⦃x⦄, x ∈ Icc 0 π → u 0 x ≤ 0) →
      (∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ frontier (Icc 0 π) → u t x ≤ 0) →
      ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ Icc 0 π → u t x ≤ 0 := by
  intro h
  have hle := h (fun t x ↦ t * sin x) (by fun_prop) (fun _ _ _ _ ↦ by fun_prop)
    (fun _ _ _ _ ↦ by fun_prop)
    (fun t ht x hx ↦ by
      rw [interior_Icc] at hx
      have hs := sin_pos_of_pos_of_lt_pi hx.1 hx.2
      rw [laplacian_const_mul_sin]
      simp only [deriv_mul_const_field', deriv_id'', one_mul]
      nlinarith [ht.1])
    (fun _ _ ↦ by simp) (fun t _ x hx ↦ by simp [sin_eq_zero_of_mem_frontier hx])
    (show T ∈ Icc 0 T from ⟨hT.le, le_rfl⟩)
    (show π / 2 ∈ Icc 0 π from ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)
  simp only [sin_pi_div_two, mul_one] at hle
  linarith

end TauCeti.Examples.ParabolicMaximumPrinciple
