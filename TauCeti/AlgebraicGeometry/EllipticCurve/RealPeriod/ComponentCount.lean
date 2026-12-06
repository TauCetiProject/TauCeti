/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.RealPeriod.Basic
-- Proof-only: where `Ψ₂Sq` is positive with one real root, and the three-real-root factorization.
import TauCeti.AlgebraicGeometry.EllipticCurve.RealPeriod.OneRealRoot
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Real

/-!
# The number of real components of a real Weierstrass curve

The real points of an elliptic curve `W` over `ℝ` form one circle when `Δ < 0` and two circles when
`Δ > 0` (Silverman, *Advanced Topics*, Corollary V.2.3.1). This file defines the count
`WeierstrassCurve.realComponentCount` as the total function `2` if `0 < Δ` and `1` otherwise, and
relates it to the real period integral `∫_{Ψ₂Sq(x) > 0} dx / √Ψ₂Sq(x)`.

On the real-root side, the cubic `Ψ₂Sq(x) = 4x³ + b₂x² + 2b₄x + b₆` has a largest real root `e`,
beyond which it is positive. With three real roots `e₁ < e₂ < e`, its discriminant `16 Δ` is
`4⁴ ((e₁ - e₂) (e₁ - e) (e₂ - e))²`, so `Δ > 0`; with one real root, `Δ < 0`. In the first case the
two components lie over `[e₁, e₂]` and `[e, ∞)` and carry equal parts of the integral; in the second
case the only component lies over `[e, ∞)`. So in both cases the real period integral is
`realComponentCount W` times the integral over `(e, ∞)`
(`WeierstrassCurve.realPeriodLIntegral_eq_realComponentCount_mul`). The integral over `(e, ∞)` is
half the least positive real period of the period lattice, which is how the real period becomes
`realComponentCount W` times the least positive real period.

## Main definitions

* `WeierstrassCurve.realComponentCount`: `2` if `0 < Δ`, and `1` otherwise.

## Main results

* `WeierstrassCurve.realComponentCount_variableChange`: the count is invariant under a change of
  variables.
* `WeierstrassCurve.Δ_eq_of_eq_prod_three_roots`: if `Ψ₂Sq = 4 (X - e₁)(X - e₂)(X - e₃)`, then
  `Δ = 16 ((e₁ - e₂)(e₁ - e₃)(e₂ - e₃))²`.
* `WeierstrassCurve.realPeriodLIntegral_eq_realComponentCount_mul`: with `e` the largest real root
  of `Ψ₂Sq`, the real period integral is `realComponentCount W` times the integral over `(e, ∞)`.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Graduate Texts in
  Mathematics 151, Springer, 1994, §V.2.
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], Appendix C, §16.
-/

public section

open MeasureTheory Polynomial Set

namespace WeierstrassCurve

variable (W : WeierstrassCurve ℝ)

/-- The **number of real components** of a Weierstrass curve over `ℝ`: `2` if `0 < Δ`, and `1`
otherwise. Classically, for an elliptic curve this is the number of connected components of its
real points, one circle when `Δ < 0` and two when `Δ > 0` (Silverman, *Advanced Topics*,
Corollary V.2.3.1); the definition is the discriminant test only. The function is total, and also
returns `1` on a singular curve. -/
noncomputable def realComponentCount : ℕ :=
  if 0 < W.Δ then 2 else 1

variable {W}

/-- A real Weierstrass curve with positive discriminant has two real components. -/
theorem realComponentCount_of_pos (h : 0 < W.Δ) : W.realComponentCount = 2 :=
  by simp [realComponentCount, h]

/-- A real Weierstrass curve with nonpositive discriminant has one real component. -/
theorem realComponentCount_of_nonpos (h : W.Δ ≤ 0) : W.realComponentCount = 1 :=
  by simp [realComponentCount, h.not_gt]

variable (W)

/-- The number of real components is invariant under a change of variables, which multiplies `Δ`
by the positive number `u⁻¹²`. -/
@[simp]
theorem realComponentCount_variableChange (C : VariableChange ℝ) :
    (C • W).realComponentCount = W.realComponentCount := by
  have hu : (0 : ℝ) < (C.u⁻¹ : ℝˣ) ^ 12 := Even.pow_pos (by decide) (Units.ne_zero _)
  simp only [realComponentCount, variableChange_Δ, mul_pos_iff_of_pos_left hu]

/-- **The discriminant with three real roots**: if `Ψ₂Sq = 4 (X - e₁)(X - e₂)(X - e₃)`, then
`Δ = 16 ((e₁ - e₂)(e₁ - e₃)(e₂ - e₃))²`. -/
theorem Δ_eq_of_eq_prod_three_roots {e₁ e₂ e₃ : ℝ}
    (h : W.Ψ₂Sq = C 4 * (X - C e₁) * (X - C e₂) * (X - C e₃)) :
    W.Δ = 16 * ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2 := by
  have hc : W.twoTorsionPolynomial =
      ⟨4, -4 * (e₁ + e₂ + e₃), 4 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃), -4 * (e₁ * e₂ * e₃)⟩ := by
    apply (Cubic.toPoly_injective _ _).mp
    apply Polynomial.funext
    intro x
    rw [← W.Ψ₂Sq_eq, h]
    simp only [Cubic.toPoly, eval_add, eval_mul, eval_sub, eval_C, eval_pow, eval_X]
    ring
  have hd := W.twoTorsionPolynomial_discr
  rw [hc] at hd
  simp only [Cubic.discr] at hd
  linear_combination -hd / 16

/-- On an elliptic curve over `ℝ`, let `e` be a root of `Ψ₂Sq` beyond which it is positive. Then
either `Ψ₂Sq = 4 (X - e) ((X - a)² + b²)` with `b ≠ 0`, or `Ψ₂Sq = 4 (X - e₁)(X - e₂)(X - e)` with
`e₁ < e₂ < e`. -/
private theorem one_real_root_or_three_real_roots [W.IsElliptic] {e : ℝ} (he : W.Ψ₂Sq.IsRoot e)
    (hpos : ∀ ⦃x⦄, e < x → 0 < W.Ψ₂Sq.eval x) :
    (∃ a b : ℝ, b ≠ 0 ∧ ∀ x, W.Ψ₂Sq.eval x = 4 * (x - e) * ((x - a) ^ 2 + b ^ 2)) ∨
      ∃ e₁ e₂, e₁ < e₂ ∧ e₂ < e ∧ W.Ψ₂Sq = C 4 * (X - C e₁) * (X - C e₂) * (X - C e) := by
  -- Dividing by `X - e` leaves the quadratic `4 ((X - a)² + c)`.
  set a := -(W.b₂ + 4 * e) / 8
  set c := (W.b₂ * e + 4 * e ^ 2 + 2 * W.b₄) / 4 - (W.b₂ + 4 * e) ^ 2 / 64
  have hΨ (x : ℝ) : W.Ψ₂Sq.eval x = 4 * (x - e) * ((x - a) ^ 2 + c) := by
    have := he.eq_zero
    simp only [WeierstrassCurve.Ψ₂Sq, eval_add, eval_mul, eval_pow, eval_C, eval_X, a, c] at this ⊢
    linear_combination this
  rcases lt_or_ge 0 c with hc | hc
  · exact .inl ⟨a, √c, (Real.sqrt_pos.mpr hc).ne', fun x ↦ by rw [hΨ, Real.sq_sqrt hc.le]⟩
  -- Otherwise the quadratic has the real roots `a ± s`.
  set s := √(-c)
  have hs : s ^ 2 = -c := Real.sq_sqrt (by linarith)
  have hfac (x : ℝ) : W.Ψ₂Sq.eval x = 4 * (x - (a - s)) * (x - (a + s)) * (x - e) := by
    rw [hΨ]
    linear_combination 4 * (x - e) * hs
  have hpoly : W.Ψ₂Sq = C 4 * (X - C (a - s)) * (X - C (a + s)) * (X - C e) :=
    Polynomial.funext fun x ↦ by simp [hfac]
  -- Both lie at most at `e`, and `a - s = e` would make `e` a triple root.
  have h₂ : a + s ≤ e := le_of_not_gt fun h ↦ (hpos h).ne' (by rw [hfac]; ring)
  have h₁ : a - s < e := lt_of_le_of_ne (by linarith [Real.sqrt_nonneg (-c)]) fun h ↦
    W.isUnit_Δ.ne_zero (by rw [W.Δ_eq_of_eq_prod_three_roots hpoly, h, sub_self]; ring)
  exact .inr (Affine.exists_Ψ₂Sq_eq_prod_three_roots (W := W.toAffine) he hpos h₁
    (by rw [hfac]; simp))

/-- **The real period integral counts the real components**: on an elliptic curve over `ℝ`, if `e`
is a root of `Ψ₂Sq` beyond which it is positive (its largest real root), then
`∫_{Ψ₂Sq(x) > 0} dx / √Ψ₂Sq(x)` is `W.realComponentCount` times `∫_e^∞ dx / √Ψ₂Sq(x)`. -/
theorem realPeriodLIntegral_eq_realComponentCount_mul [W.IsElliptic] {e : ℝ}
    (he : W.Ψ₂Sq.IsRoot e) (hpos : ∀ ⦃x⦄, e < x → 0 < W.Ψ₂Sq.eval x) :
    W.realPeriodLIntegral =
      W.realComponentCount * ∫⁻ x in Ioi e, ENNReal.ofReal (√(W.Ψ₂Sq.eval x))⁻¹ := by
  rcases W.one_real_root_or_three_real_roots he hpos with ⟨a, b, hb, hW⟩ | ⟨e₁, e₂, h₁₂, h₂₃, h⟩
  · -- One real root: `Δ < 0`, and `Ψ₂Sq` is positive exactly on `(e, ∞)`.
    have hset : {x | 0 < W.Ψ₂Sq.eval x} = Ioi e :=
      ext (W.eval_Ψ₂Sq_pos_iff_of_one_real_root hb hW)
    rw [realComponentCount_of_nonpos (W.Δ_neg_of_one_real_root hb hW).le, Nat.cast_one, one_mul,
      realPeriodLIntegral_def, hset]
  · -- Three real roots: `Δ > 0`, and the two components carry equal integrals.
    have hΔ : 0 < W.Δ := by
      have : (e₁ - e₂) * (e₁ - e) * (e₂ - e) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith)
      rw [W.Δ_eq_of_eq_prod_three_roots h]
      positivity
    rw [realComponentCount_of_pos hΔ, W.realPeriodLIntegral_eq_two_mul_setLIntegral_Ioi h₁₂ h₂₃ h,
      Nat.cast_ofNat]

end WeierstrassCurve
