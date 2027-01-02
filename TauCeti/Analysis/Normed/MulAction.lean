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
(`TauCeti.norm_smul_le_of_norm_le_one`), one by an element of norm at most `Δ / ‖x‖` sends `x`
into the closed ball of radius `Δ ≥ 0` (`TauCeti.norm_smul_le_of_norm_le_div`). A bounded monoid
action satisfies `‖r • x‖ ≤ ‖r‖ * ‖x‖` without requiring `r • 0 = 0`
(`TauCeti.norm_smul_le_of_mulAction`), and over a seminormed ring `‖a ^ n • x‖ ≤ ‖a‖ ^ n * ‖x‖`
without requiring `‖1‖ = 1` either (`TauCeti.norm_pow_smul_le`). Scaling a unit vector by a
nonnegative real `r` gives a vector of norm `r` (`TauCeti.norm_smul_of_mem_sphere`):
this is the norm of the point at radius `r` on a ray from the origin, as used in polar
coordinates. Scaling a vector of norm `s > 0` by a real `t > 1` gives a vector of norm greater than
`s` (`TauCeti.lt_norm_smul_of_norm_eq`).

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
* `TauCeti.norm_smul_le_of_norm_le_mul`: `‖r • x‖ ≤ p * (q * ‖x‖)` whenever `‖r‖ ≤ p * q`.
* `TauCeti.norm_smul_le_of_norm_le_div`: `‖r • x‖ ≤ Δ` whenever `0 ≤ Δ` and `‖r‖ ≤ Δ / ‖x‖`.
* `TauCeti.norm_smul_le_of_mulAction`: `‖r • x‖ ≤ ‖r‖ * ‖x‖` for a bounded monoid action,
  without `SMulZeroClass`.
* `TauCeti.norm_pow_smul_le`: `‖a ^ n • x‖ ≤ ‖a‖ ^ n * ‖x‖` for a bounded monoid action of a
  seminormed ring, without `NormOneClass`.
* `TauCeti.norm_smul_of_mem_sphere`: `‖r • u‖ = r` for `0 ≤ r` and `u` on the unit sphere.
* `TauCeti.norm_smul_mem_Ioo_of_mem_sphere`: for `0 ≤ a` and `r ∈ (a, b)` the sphere of radius `r`
  lies in the shell `a < ‖x‖ < b`.
* `TauCeti.smul_coe_sphere_eq_iff` recovers the unit direction and nonnegative radius of a
  vector of positive norm.
* `TauCeti.lt_norm_smul_of_norm_eq`: `s < ‖t • x‖` for `‖x‖ = s > 0` and `1 < t`.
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

/-- A product bound on the norm of a scalar gives a weighted bound on its action.
Neither factor needs a separate sign hypothesis. -/
theorem norm_smul_le_of_norm_le_mul {α β : Type*} [SeminormedAddGroup α] [SeminormedAddGroup β]
    [SMulZeroClass α β] [IsBoundedSMul α β] {r : α} {p q : ℝ} (hr : ‖r‖ ≤ p * q) (x : β) :
    ‖r • x‖ ≤ p * (q * ‖x‖) := by
  rw [← mul_assoc]
  exact (norm_smul_le r x).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))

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

/-- A bounded monoid action satisfies `‖r • x‖ ≤ ‖r‖ * ‖x‖`, as in Mathlib's `norm_smul_le`, but
without assuming `SMulZeroClass` (`r • 0 = 0`). Since `1 • 0 = 0`, boundedness already gives
`‖r • 0‖ = 0`. -/
theorem norm_smul_le_of_mulAction {α β : Type*} [Monoid α] [SeminormedAddGroup α]
    [SeminormedAddGroup β] [MulAction α β] [IsBoundedSMul α β] (r : α) (x : β) :
    ‖r • x‖ ≤ ‖r‖ * ‖x‖ := by
  have h0 : dist (r • (0 : β)) 0 ≤ 0 := by
    simpa only [one_smul, dist_self, mul_zero] using dist_pair_smul r 1 (0 : β)
  calc ‖r • x‖ = dist (r • x) 0 := (dist_zero_right _).symm
    _ ≤ dist (r • x) (r • 0) + dist (r • 0) 0 := dist_triangle _ _ _
    _ ≤ dist r 0 * dist x 0 + 0 := add_le_add (dist_smul_pair r x 0) h0
    _ = ‖r‖ * ‖x‖ := by rw [add_zero, dist_zero_right, dist_zero_right]

/-- For a bounded monoid action of a seminormed ring on a seminormed group,
`‖a ^ n • x‖ ≤ ‖a‖ ^ n * ‖x‖` for every `n`, without assuming `NormOneClass` (`‖1‖ = 1`) or
`SMulZeroClass` (`a • 0 = 0`). -/
theorem norm_pow_smul_le {R E : Type*} [SeminormedRing R] [SeminormedAddGroup E]
    [MulAction R E] [IsBoundedSMul R E] (a : R) (x : E) (n : ℕ) :
    ‖a ^ n • x‖ ≤ ‖a‖ ^ n * ‖x‖ := by
  rcases n with _ | n
  · simp
  · exact (norm_smul_le_of_mulAction _ x).trans
      (mul_le_mul_of_nonneg_right (norm_pow_le' a n.succ_pos) (norm_nonneg _))

/-- Scaling a unit vector by a nonnegative real `r` gives a vector of norm `r`. -/
theorem norm_smul_of_mem_sphere {E : Type*} [SeminormedAddGroup E] [SMul ℝ E]
    [NormSMulClass ℝ E] {r : ℝ} (hr : 0 ≤ r) (u : Metric.sphere (0 : E) 1) :
    ‖r • (u : E)‖ = r := by
  rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr]

/-- For `r ∈ (a, b)` and `0 ≤ a`, the sphere of radius `r`, parametrized by the unit sphere, lies in
the shell `{a < ‖x‖ < b}`. -/
theorem norm_smul_mem_Ioo_of_mem_sphere {E : Type*} [SeminormedAddGroup E] [SMul ℝ E]
    [NormSMulClass ℝ E] {a b r : ℝ} (ha : 0 ≤ a) (hr : r ∈ Set.Ioo a b)
    (θ : Metric.sphere (0 : E) 1) : ‖r • (θ : E)‖ ∈ Set.Ioo a b := by
  rwa [norm_smul_of_mem_sphere (ha.trans hr.1.le)]

/-- A nonnegative multiple of a unit vector equals a vector of positive norm exactly when
the unit vector gives its direction and the scalar gives its norm. -/
theorem smul_coe_sphere_eq_iff {E : Type*} [SeminormedAddGroup E] [MulAction ℝ E]
    [NormSMulClass ℝ E] {r : ℝ} (hr : 0 ≤ r) (u : Metric.sphere (0 : E) 1) {x : E}
    (hx : 0 < ‖x‖) :
    r • (u : E) = x ↔ (u : E) = ‖x‖⁻¹ • x ∧ r = ‖x‖ := by
  rw [eq_inv_smul_iff₀ hx.ne']
  constructor
  · intro h
    have hnorm := congrArg norm h
    rw [norm_smul_of_mem_sphere hr] at hnorm
    exact ⟨by rwa [← hnorm], hnorm⟩
  · rintro ⟨hu, rfl⟩
    exact hu

/-- For `‖x‖ = s > 0` and a real `t > 1`, the vector `t • x` has norm greater than `s`. -/
theorem lt_norm_smul_of_norm_eq {E : Type*} [SeminormedAddGroup E] [SMul ℝ E]
    [NormSMulClass ℝ E] {x : E} {s t : ℝ} (hs : 0 < s) (hxs : ‖x‖ = s) (ht : 1 < t) :
    s < ‖t • x‖ := by
  rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans ht.le), hxs]
  exact lt_mul_left hs ht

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
