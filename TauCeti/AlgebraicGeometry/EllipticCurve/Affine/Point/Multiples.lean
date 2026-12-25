/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.GroupTheory.OrderOfElement
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic

/-!
# Explicit multiples of affine points

Explicit models of modular curves are found by computing the multiples `n • P` of a point
`P`, typically `(0, 0)`, on a Weierstrass curve one chord at a time, and by comparing their
`X`-coordinates. This file supplies the two general steps.

* `WeierstrassCurve.Affine.Point.exists_succ_nsmul_eq_some`: if `n • (x₀, y₀) = (x, y)` with
  `x ≠ x₀`, then `(n + 1) • (x₀, y₀)` is the negation of the third intersection point of the curve
  with the chord through `(x, y)` and `(x₀, y₀)`, of slope `(y - y₀) / (x - x₀)`.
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

variable [DecidableEq F]

/-- **One step of the chain of multiples of an affine point.** If `n • (x₀, y₀)` is an affine
point `(x, y)` with `x ≠ x₀`, then `(n + 1) • (x₀, y₀)` is the affine point with coordinates
`addX x x₀ ℓ` and `addY x x₀ y ℓ`, for the slope `ℓ = (y - y₀) / (x - x₀)` of the chord. -/
theorem exists_succ_nsmul_eq_some {x₀ y₀ : F} {h₀ : W.toAffine.Nonsingular x₀ y₀} {n : ℕ}
    {x y x' y' : F} (hn : ∃ h, n • Point.some x₀ y₀ h₀ = .some x y h) (hx : x ≠ x₀)
    (hx' : W.toAffine.addX x x₀ ((y - y₀) / (x - x₀)) = x')
    (hy' : W.toAffine.addY x x₀ y ((y - y₀) / (x - x₀)) = y') :
    ∃ h, (n + 1) • Point.some x₀ y₀ h₀ = .some x' y' h := by
  obtain ⟨h, hn⟩ := hn
  rw [succ_nsmul, hn, Point.add_of_X_ne hx]
  refine exists_eq_some_of_eq rfl ?_ ?_
  · rwa [slope_of_X_ne hx]
  · rwa [slope_of_X_ne hx]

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
