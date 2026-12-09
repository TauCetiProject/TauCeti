/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.MulAction

/-!
# Norm scaling under scalar actions

A bounded scalar action by an element of norm at most one does not increase norms
(`TauCeti.norm_smul_le_of_norm_le_one`), and one by an element of norm at most `Δ / ‖x‖` sends
`x` into the closed ball of radius `Δ ≥ 0` (`TauCeti.norm_smul_le_of_norm_le_div`). The difference
`a • X - b • Y` of two scalar multiples has norm at most `‖a‖ * ‖X - Y‖ + ‖a - b‖ * ‖Y‖`
(`TauCeti.norm_smul_sub_smul_le`), so it is at most `δ` once `‖a‖ ≤ 1` and `X - Y`, `a - b` are
small enough relative to `δ` and a bound `B` for `‖Y‖` (`TauCeti.norm_smul_sub_smul_le_of_le`).
Scaling a unit vector by a nonnegative real `r` gives a vector of norm `r`
(`TauCeti.norm_smul_of_mem_sphere`): this is the norm of the point at radius `r` on a ray from the
origin, as used in polar coordinates.

If acting by `u` turns the weighted norm `‖e‖ * r` into `‖u • e‖ * s` for every `e`, then
acting by `u ^ n` turns `‖e‖ * r ^ n` into `‖u ^ n • e‖ * s ^ n`. Only a monoid action and a
real-valued norm are needed. With `s = 1` and `r = ‖u‖` this is the scaling law
`‖u ^ n • e‖ = ‖e‖ * ‖u‖ ^ n` for an element `u` by which acting scales every norm by `‖u‖`;
the weighted form also covers `s = 0`. For a family `u i` in a commutative monoid with weights
`s i` and `r i`, the monomial `uᵗ = ∏ᵢ u i ^ t i` scales weighted norms in the same way. The
one-step hypothesis holds for left multiplication by `u` whenever `‖u * x‖ = ‖u‖ * ‖x‖` for
every `x` and `‖u‖ * s = r`.

## Main results

* `TauCeti.norm_smul_le_of_norm_le_one`: `‖r • x‖ ≤ ‖x‖` whenever `‖r‖ ≤ 1`.
* `TauCeti.norm_smul_le_of_norm_le_div`: `‖r • x‖ ≤ Δ` whenever `0 ≤ Δ` and `‖r‖ ≤ Δ / ‖x‖`.
* `TauCeti.norm_smul_sub_smul_le`: `‖a • X - b • Y‖ ≤ ‖a‖ * ‖X - Y‖ + ‖a - b‖ * ‖Y‖`.
* `TauCeti.norm_smul_sub_smul_le_of_le`: `‖a • X - b • Y‖ ≤ δ` whenever `‖a‖ ≤ 1`,
  `‖X - Y‖ ≤ δ / 2`, `‖a - b‖ ≤ δ / (2 (B + 1))` and `‖Y‖ ≤ B`.
* `TauCeti.norm_smul_of_mem_sphere`: `‖r • u‖ = r` for `0 ≤ r` and `u` on the unit sphere.
* `TauCeti.norm_smul_mul_of_norm_mul`: `‖u • e‖ * s = ‖e‖ * r` for left multiplication by `u`
  whenever `‖u * x‖ = ‖u‖ * ‖x‖` for every `x` and `‖u‖ * s = r`.
* `TauCeti.norm_pow_smul_mul_pow`: `‖u ^ n • e‖ * s ^ n = ‖e‖ * r ^ n` whenever
  `‖u • e‖ * s = ‖e‖ * r` for every `e`.
* `TauCeti.norm_finsuppProd_pow_smul_mul_finsuppProd`: `‖uᵗ • e‖ * sᵗ = ‖e‖ * rᵗ` whenever
  `‖u i • e‖ * s i = ‖e‖ * r i` for every `i` and `e`.
-/

public section

namespace TauCeti

/-- A bounded scalar action by an element of norm at most one does not increase norms. -/
theorem norm_smul_le_of_norm_le_one {α β : Type*} [SeminormedRing α] [SeminormedAddGroup β]
    [SMulZeroClass α β] [IsBoundedSMul α β] {r : α} (hr : ‖r‖ ≤ 1) (x : β) : ‖r • x‖ ≤ ‖x‖ :=
  (norm_smul_le r x).trans (mul_le_of_le_one_left (norm_nonneg x) hr)

/-- A bounded scalar action by an element of norm at most `Δ / ‖x‖`, for `0 ≤ Δ`, sends `x` to a
vector of norm at most `Δ`. When `‖x‖ = 0` the conclusion holds for every `r`; with the
convention `Δ / 0 = 0` the hypothesis then reads `‖r‖ ≤ 0`. -/
theorem norm_smul_le_of_norm_le_div {α β : Type*} [SeminormedRing α] [SeminormedAddGroup β]
    [SMulZeroClass α β] [IsBoundedSMul α β] {r : α} {x : β} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hr : ‖r‖ ≤ Δ / ‖x‖) : ‖r • x‖ ≤ Δ := by
  refine (norm_smul_le r x).trans ?_
  rcases (norm_nonneg x).eq_or_lt with hx | hx
  · rwa [← hx, mul_zero]
  · exact (le_div_iff₀ hx).1 hr

/-- The difference of two scalar multiples splits as `a • X - b • Y = a • (X - Y) + (a - b) • Y`,
so its norm is at most `‖a‖ * ‖X - Y‖ + ‖a - b‖ * ‖Y‖`. -/
theorem norm_smul_sub_smul_le {α β : Type*} [SeminormedRing α] [SeminormedAddCommGroup β]
    [Module α β] [IsBoundedSMul α β] (a b : α) (X Y : β) :
    ‖a • X - b • Y‖ ≤ ‖a‖ * ‖X - Y‖ + ‖a - b‖ * ‖Y‖ := by
  rw [← sub_add_sub_cancel (a • X) (a • Y) (b • Y), ← smul_sub, ← sub_smul]
  exact (norm_add_le _ _).trans (add_le_add (norm_smul_le _ _) (norm_smul_le _ _))

/-- A tolerance form of `TauCeti.norm_smul_sub_smul_le`: if `‖a‖ ≤ 1`, `‖X - Y‖ ≤ δ / 2`,
`‖a - b‖ ≤ δ / (2 (B + 1))` and `‖Y‖ ≤ B`, then `‖a • X - b • Y‖ ≤ δ`. The hypotheses force
`0 ≤ δ` and `0 ≤ B`; the `+ 1` keeps the tolerance for `a - b` meaningful when `B = 0`. -/
theorem norm_smul_sub_smul_le_of_le {α β : Type*} [SeminormedRing α] [SeminormedAddCommGroup β]
    [Module α β] [IsBoundedSMul α β] {a b : α} {X Y : β} {δ B : ℝ}
    (ha : ‖a‖ ≤ 1) (hXY : ‖X - Y‖ ≤ δ / 2) (hab : ‖a - b‖ ≤ δ / (2 * (B + 1)))
    (hY : ‖Y‖ ≤ B) : ‖a • X - b • Y‖ ≤ δ := by
  have hB : 0 ≤ B := (norm_nonneg Y).trans hY
  have hδ : 0 ≤ δ := by linarith [norm_nonneg (X - Y)]
  have h₁ : ‖a‖ * ‖X - Y‖ ≤ δ / 2 := (mul_le_of_le_one_left (norm_nonneg _) ha).trans hXY
  have h₂ : ‖a - b‖ * ‖Y‖ ≤ δ / 2 := by
    calc ‖a - b‖ * ‖Y‖ ≤ δ / (2 * (B + 1)) * (B + 1) :=
          mul_le_mul hab (hY.trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)
            (by positivity)
      _ = δ / 2 := by field_simp
  exact (norm_smul_sub_smul_le a b X Y).trans (by linarith)

/-- Scaling a unit vector by a nonnegative real `r` gives a vector of norm `r`. -/
theorem norm_smul_of_mem_sphere {E : Type*} [SeminormedAddGroup E] [SMul ℝ E]
    [NormSMulClass ℝ E] {r : ℝ} (hr : 0 ≤ r) (u : Metric.sphere (0 : E) 1) :
    ‖r • (u : E)‖ = r := by
  rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr]

/-- If left multiplication by `u` scales every norm by `‖u‖` and `‖u‖ * s = r`, then acting by `u`
on its own type changes the weighted norm `‖e‖ * r` into `‖u • e‖ * s`. This is the one-step
hypothesis of `TauCeti.norm_pow_smul_mul_pow`; `u` need not be a unit. -/
theorem norm_smul_mul_of_norm_mul {R : Type*} [Mul R] [Norm R] {u : R} {r s : ℝ}
    (hu : ∀ x : R, ‖u * x‖ = ‖u‖ * ‖x‖) (hrs : ‖u‖ * s = r) (e : R) :
    ‖u • e‖ * s = ‖e‖ * r := by
  rw [smul_eq_mul, hu, mul_right_comm, hrs, mul_comm]

/-- If acting by `u` changes the weighted norm `‖e‖ * r` into `‖u • e‖ * s` for every `e`, then
acting by `u ^ n` changes `‖e‖ * r ^ n` into `‖u ^ n • e‖ * s ^ n`. -/
theorem norm_pow_smul_mul_pow {M E : Type*} [Monoid M] [MulAction M E] [Norm E] {u : M}
    {r s : ℝ} (hu : ∀ e : E, ‖u • e‖ * s = ‖e‖ * r) (n : ℕ) (e : E) :
    ‖u ^ n • e‖ * s ^ n = ‖e‖ * r ^ n := by
  induction n generalizing e with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ', mul_smul]
    calc ‖u • u ^ n • e‖ * (s * s ^ n) = ‖u • u ^ n • e‖ * s * s ^ n := by ac_rfl
      _ = ‖u ^ n • e‖ * s ^ n * r := by rw [hu]; ac_rfl
      _ = ‖e‖ * (r * r ^ n) := by rw [ih]; ac_rfl

/-- If each `u i` scales norms by `r i / s i`, in the weighted form
`‖u i • e‖ * s i = ‖e‖ * r i`, then the monomial `uᵗ = ∏ᵢ u i ^ t i` scales the weighted norms:
`‖uᵗ • e‖ * sᵗ = ‖e‖ * rᵗ`. -/
theorem norm_finsuppProd_pow_smul_mul_finsuppProd {σ M E : Type*} [CommMonoid M] [MulAction M E]
    [Norm E] {r s : σ → ℝ} (u : σ → M) (hu : ∀ i (e : E), ‖u i • e‖ * s i = ‖e‖ * r i)
    (t : σ →₀ ℕ) (e : E) :
    ‖(t.prod fun i m ↦ u i ^ m) • e‖ * t.prod (s · ^ ·) = ‖e‖ * t.prod (r · ^ ·) := by
  classical
  simp only [Finsupp.prod]
  induction t.support using Finset.induction_on generalizing e with
  | empty => simp
  | insert i S hi ih =>
    simp only [Finset.prod_insert hi, mul_smul]
    calc ‖u i ^ t i • (∏ j ∈ S, u j ^ t j) • e‖ * (s i ^ t i * ∏ j ∈ S, s j ^ t j)
        = ‖u i ^ t i • (∏ j ∈ S, u j ^ t j) • e‖ * s i ^ t i * ∏ j ∈ S, s j ^ t j := by ac_rfl
      _ = ‖(∏ j ∈ S, u j ^ t j) • e‖ * (∏ j ∈ S, s j ^ t j) * r i ^ t i := by
          rw [norm_pow_smul_mul_pow (hu i)]; ac_rfl
      _ = ‖e‖ * (r i ^ t i * ∏ j ∈ S, r j ^ t j) := by rw [ih]; ac_rfl

end TauCeti
