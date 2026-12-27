/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CubicDiscriminant
import Mathlib.Tactic.LinearCombination

/-!
# Divisors of a monic cubic and of its discriminant, and the discriminant at a root

Two divisibility transfers for the monic cubic `f(x) = x³ + a₂x² + a₄x + a₆` over a commutative
ring. A divisor of `f(x)` divides `f'(x)²` exactly when it divides the quartic
`3x⁴ + 4a₂x³ + 6a₄x² + 12a₆x + (4a₂a₆ − a₄²)`; and a common divisor of `f(x)` and `f'(x)²` divides
`Cubic.discr ⟨1, a₂, a₄, a₆⟩`.

Both are certified by explicit polynomial identities in `x`, so no hypothesis beyond the
divisibilities is needed — no domain, no ellipticity, nothing about the ring beyond commutativity.

Composing them is the algebraic half of the sharp discriminant bound in Nagell–Lutz: a divisor of
the cubic which also divides that quartic divides the cubic's discriminant.

The second transfer also shows that a repeated root modulo `d` forces `d` to divide the
discriminant: if `x`, `y`, `z` have the elementary symmetric functions `-a₂`, `a₄`, `-a₆`
modulo `d`, so that the cubic is `(X - x)(X - y)(X - z)` modulo `d`, and `x ≡ y`, then `x` is a
common root of the cubic and its derivative modulo `d`.

At a root `t` of the cubic, the discriminant is also an expression in the derivative alone,
`s² ((a² - 3b) - s)` for `s = f'(t)`.

## Main results

* `TauCeti.Cubic.discr_eq_deriv_sq_mul_of_root`
* `TauCeti.Cubic.dvd_derivative_sq_iff`
* `TauCeti.Cubic.dvd_discr`
* `TauCeti.Cubic.dvd_discr_of_dvd_sub`

## Provenance

The first two lemmas are ported from the AINTLIB `NagellLutz` project
(`github.com/CBirkbeck/AINTLIB`, Apache-2.0), at `dev/modular-curves @ 9fec8eba7652`,
`LutzNagell/LutzNagellTheorem/GeneralDiscriminant.lean`, where the two identities appear inline
inside the discriminant argument rather than as separate lemmas.
-/

public section

namespace TauCeti.Cubic

variable {R : Type*} [CommRing R] {d a₂ a₄ a₆ x : R}

/-- If `d` divides the monic cubic `f(x) = x³ + a₂x² + a₄x + a₆`, then `d` divides `f'(x)²` if and
only if it divides the quartic `3x⁴ + 4a₂x³ + 6a₄x² + 12a₆x + (4a₂a₆ − a₄²)`.

The two are related by `f'(x)² + (that quartic) = (12x + 4a₂) · f(x)`, an identity in `x`. -/
theorem dvd_derivative_sq_iff (hf : d ∣ x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆) :
    d ∣ (3 * x ^ 2 + 2 * a₂ * x + a₄) ^ 2 ↔
      d ∣ 3 * x ^ 4 + 4 * a₂ * x ^ 3 + 6 * a₄ * x ^ 2 + 12 * a₆ * x + (4 * a₂ * a₆ - a₄ ^ 2) := by
  have hid : (3 * x ^ 2 + 2 * a₂ * x + a₄) ^ 2 =
      (12 * x + 4 * a₂) * (x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆) -
        (3 * x ^ 4 + 4 * a₂ * x ^ 3 + 6 * a₄ * x ^ 2 + 12 * a₆ * x + (4 * a₂ * a₆ - a₄ ^ 2)) := by
    ring
  rw [hid, dvd_sub_right (hf.mul_left _)]

/-- If `d` divides both the monic cubic `f(x) = x³ + a₂x² + a₄x + a₆` and `f'(x)²`, then it divides
the cubic's discriminant.

`Cubic.discr ⟨1, a₂, a₄, a₆⟩` is an explicit combination of `f(x)` and `f'(x)²`, an identity in
`x`. -/
theorem dvd_discr (hf : d ∣ x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆)
    (hderiv : d ∣ (3 * x ^ 2 + 2 * a₂ * x + a₄) ^ 2) :
    d ∣ (_root_.Cubic.mk 1 a₂ a₄ a₆).discr := by
  have hid : (_root_.Cubic.mk 1 a₂ a₄ a₆).discr =
      (27 * x ^ 3 + 27 * a₂ * x ^ 2 + 27 * a₄ * x - 4 * a₂ ^ 3 + 18 * a₂ * a₄ - 27 * a₆) *
          (x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆)
        - (3 * x ^ 2 + 2 * a₂ * x - a₂ ^ 2 + 4 * a₄) * (3 * x ^ 2 + 2 * a₂ * x + a₄) ^ 2 := by
    simp only [_root_.Cubic.discr]; ring
  exact hid ▸ dvd_sub (hf.mul_left _) (hderiv.mul_left _)

/-- **A repeated root modulo `d` makes `d` divide the discriminant.** If `x`, `y`, `z` are the roots
of the monic cubic `X³ + a₂X² + a₄X + a₆` modulo `d`, that is `d` divides `x + y + z + a₂`,
`xy + xz + yz − a₄` and `xyz + a₆`, and `x ≡ y` modulo `d`, then `d` divides the cubic's
discriminant. -/
theorem dvd_discr_of_dvd_sub {y z : R} (h₁ : d ∣ x + y + z + a₂)
    (h₂ : d ∣ x * y + x * z + y * z - a₄) (h₃ : d ∣ x * y * z + a₆) (h : d ∣ x - y) :
    d ∣ (_root_.Cubic.mk 1 a₂ a₄ a₆).discr := by
  obtain ⟨u, hu⟩ := h₁
  obtain ⟨w, hw⟩ := h₂
  obtain ⟨r, hr⟩ := h₃
  obtain ⟨e, he⟩ := h
  -- the cubic is `(X - x)(X - y)(X - z) + d (u X² - w X + r)`, and `x - y = d e`
  refine dvd_discr (x := x) ⟨u * x ^ 2 - w * x + r, ?_⟩
    (dvd_pow ⟨e * (x - z) + 2 * u * x - w, ?_⟩ two_ne_zero)
  · linear_combination x ^ 2 * hu - x * hw + hr
  · linear_combination 2 * x * hu - hw + (x - z) * he

/-- At a root `t` of the monic cubic `t³ + at² + bt + c`, its discriminant is
`s² ((a² - 3b) - s)` for the derivative `s = 3t² + 2at + b`. -/
theorem discr_eq_deriv_sq_mul_of_root {a b c t : R} (heq : t ^ 3 + a * t ^ 2 + b * t + c = 0) :
    a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c - 27 * c ^ 2 + 18 * a * b * c =
      (3 * t ^ 2 + 2 * a * t + b) ^ 2 * ((a ^ 2 - 3 * b) - (3 * t ^ 2 + 2 * a * t + b)) := by
  obtain rfl : c = -(t ^ 3 + a * t ^ 2 + b * t) := by linear_combination heq
  ring

end TauCeti.Cubic
