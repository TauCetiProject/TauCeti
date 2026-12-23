/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Explicit multiples of affine points

Explicit models of modular curves are found by computing the multiples `n • P` of a point
`P = (0, 0)` on a Weierstrass curve one chord at a time, and by comparing their `X`-coordinates.
This file supplies the two general steps.

* `WeierstrassCurve.Affine.Point.exists_succ_nsmul_eq_some`: if `n • (0, 0) = (x, y)` with
  `x ≠ 0`, then `(n + 1) • (0, 0)` is the third point of the chord through `(x, y)` and `(0, 0)`,
  with slope `y / x`.
* `WeierstrassCurve.Affine.Point.X_ne_of_add_lt_addOrderOf`: if `j < k` and
  `j + k < addOrderOf P`, then the affine multiples `j • P` and `k • P` have distinct
  `X`-coordinates, since `k • P ≠ ±(j • P)`.

The coordinates are stated as equations `x' = …`, `y' = …` to be proved, through
`WeierstrassCurve.Affine.Point.exists_eq_some_of_eq`, so that a caller can choose a normal form
for them.
-/

public section

namespace WeierstrassCurve.Affine.Point

variable {F : Type*} [Field F] {W : WeierstrassCurve F}

/-- A point equal to `(x', y')` is the affine point `(x, y)` whenever `x' = x` and `y' = y`; the
nonsingularity proof is transported along the equations. -/
theorem exists_eq_some_of_eq {Q : W.toAffine.Point} {x y x' y' : F}
    {h : W.toAffine.Nonsingular x' y'} (hQ : Q = .some x' y' h) (hx : x' = x) (hy : y' = y) :
    ∃ h : W.toAffine.Nonsingular x y, Q = .some x y h := by
  subst hx hy
  exact ⟨h, hQ⟩

variable [DecidableEq F]

/-- **One step of the chain of multiples of `(0, 0)`.** If `n • (0, 0)` is an affine point
`(x, y)` with `x ≠ 0`, then `(n + 1) • (0, 0)` is the affine point with coordinates
`addX x 0 (y / x)` and `addY x 0 y (y / x)`. -/
theorem exists_succ_nsmul_eq_some {h₀ : W.toAffine.Nonsingular 0 0} {n : ℕ} {x y x' y' : F}
    (hn : ∃ h, n • Point.some 0 0 h₀ = .some x y h) (hx : x ≠ 0)
    (hx' : W.toAffine.addX x 0 (y / x) = x') (hy' : W.toAffine.addY x 0 y (y / x) = y') :
    ∃ h, (n + 1) • Point.some 0 0 h₀ = .some x' y' h := by
  obtain ⟨h, hn⟩ := hn
  rw [succ_nsmul, hn, Point.add_of_X_ne hx]
  refine exists_eq_some_of_eq rfl ?_ ?_
  · rwa [slope_of_X_ne hx, sub_zero, sub_zero]
  · rwa [slope_of_X_ne hx, sub_zero, sub_zero]

/-- Two affine multiples `j • P` and `k • P` with `j < k` and `j + k < addOrderOf P` have
distinct `X`-coordinates, since `k • P ≠ ±(j • P)`. -/
theorem X_ne_of_add_lt_addOrderOf {P : W.toAffine.Point} {j k : ℕ} (hjk : j < k)
    (hk : j + k < addOrderOf P) {x₁ y₁ x₂ y₂ : F} {h₁ : W.toAffine.Nonsingular x₁ y₁}
    {h₂ : W.toAffine.Nonsingular x₂ y₂} (hjP : j • P = .some x₁ y₁ h₁)
    (hkP : k • P = .some x₂ y₂ h₂) : x₁ ≠ x₂ := by
  intro hx
  rcases (Point.X_eq_iff (h₁ := h₁) (h₂ := h₂)).mp hx with e | e <;> rw [← hjP, ← hkP] at e
  · exact hjk.ne (nsmul_injOn_Iio_addOrderOf (by simp only [Set.mem_Iio]; omega)
      (by simp only [Set.mem_Iio]; omega) e)
  · exact nsmul_ne_zero_of_lt_addOrderOf (by omega) hk (by rw [add_nsmul, e, neg_add_cancel])

end WeierstrassCurve.Affine.Point
