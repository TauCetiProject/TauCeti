/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
import TauCeti.NumberTheory.EllipticDivisibilitySequence.Scaling

/-!
# The division polynomials of a quadratic twist

Let `E` be a Weierstrass curve over a commutative ring and `D = t² - 4n`. The invariants `bᵢ` of the
quadratic twist `E.quadraticTwistOf t n` are those of `E` scaled by `D ^ (i / 2)`, so its division
polynomials at `Dz` are those of `E` at `z`, scaled by a power of `D`: this file proves
`ΨSqₘ(Dz) = D ^ (m² - 1) ΨSqₘ(z)` (`WeierstrassCurve.eval_ΨSq_quadraticTwistOf`), which extends
`WeierstrassCurve.eval_Ψ₂Sq_quadraticTwistOf` to every `m`.

## References

* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], Exercise 3.7 and X.§2.
-/

public section

open Polynomial

namespace WeierstrassCurve

variable {A : Type*} [CommRing A] (E : WeierstrassCurve A) (t n : A)

/-- The `3`-division polynomial of the quadratic twist at `Dz` is `D⁴ Ψ₃(z)`, with
`D = t² - 4n`. -/
theorem eval_Ψ₃_quadraticTwistOf (z : A) :
    (E.quadraticTwistOf t n).Ψ₃.eval ((t ^ 2 - 4 * n) * z) =
      (t ^ 2 - 4 * n) ^ 4 * E.Ψ₃.eval z := by
  simp only [Ψ₃, b₂_quadraticTwistOf, b₄_quadraticTwistOf, b₆_quadraticTwistOf,
    b₈_quadraticTwistOf, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
  ring

/-- The polynomial `preΨ₄` of the quadratic twist at `Dz` is `D⁶ preΨ₄(z)`, with
`D = t² - 4n`. -/
theorem eval_preΨ₄_quadraticTwistOf (z : A) :
    (E.quadraticTwistOf t n).preΨ₄.eval ((t ^ 2 - 4 * n) * z) =
      (t ^ 2 - 4 * n) ^ 6 * E.preΨ₄.eval z := by
  simp only [preΨ₄, b₂_quadraticTwistOf, b₄_quadraticTwistOf, b₆_quadraticTwistOf,
    b₈_quadraticTwistOf, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
  ring

/-- The polynomial `preΨₘ` of the quadratic twist at `Dz`, with `D = t² - 4n`, is `preΨₘ(z)` times
`D ^ ((m² - 1) / 2)` for `m` odd and `D ^ ((m² - 4) / 2)` for `m` even. -/
theorem eval_preΨ_quadraticTwistOf (m : ℤ) (z : A) :
    ((E.quadraticTwistOf t n).preΨ m).eval ((t ^ 2 - 4 * n) * z) =
      (t ^ 2 - 4 * n) ^ (m.natAbs ^ 2 / 2 - if Even m then 2 else 0) * (E.preΨ m).eval z := by
  simp only [preΨ, ← coe_evalRingHom, map_preNormEDS, map_pow]
  simp only [coe_evalRingHom, eval_Ψ₂Sq_quadraticTwistOf, eval_Ψ₃_quadraticTwistOf,
    eval_preΨ₄_quadraticTwistOf, mul_pow, ← pow_mul]
  exact preNormEDS_pow_mul ..

/-- **The division polynomials of a quadratic twist**: `ΨSqₘ` of the twist at `Dz` is
`D ^ (m² - 1) ΨSqₘ(z)`, with `D = t² - 4n`. -/
theorem eval_ΨSq_quadraticTwistOf (m : ℤ) (z : A) :
    ((E.quadraticTwistOf t n).ΨSq m).eval ((t ^ 2 - 4 * n) * z) =
      (t ^ 2 - 4 * n) ^ (m.natAbs ^ 2 - 1) * (E.ΨSq m).eval z := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rw [ΨSq, ΨSq, eval_mul, eval_mul, eval_pow, eval_pow, eval_preΨ_quadraticTwistOf, mul_pow,
    ← pow_mul]
  split_ifs with h
  · obtain ⟨j, hj⟩ := Int.natAbs_even.mpr h
    have hsq : m.natAbs ^ 2 = 4 * j ^ 2 := by rw [hj]; ring
    have hj1 : 1 ≤ j ^ 2 := Nat.one_le_pow _ _ (by omega)
    rw [eval_Ψ₂Sq_quadraticTwistOf, hsq,
      show 4 * j ^ 2 - 1 = (4 * j ^ 2 / 2 - 2) * 2 + 3 by omega]
    ring
  · obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp (Int.natAbs_even.not.mpr h)
    have hsq : m.natAbs ^ 2 = 2 * (2 * j ^ 2 + 2 * j) + 1 := by rw [hj]; ring
    rw [hsq, eval_one, eval_one, Nat.add_sub_cancel,
      show (2 * (2 * j ^ 2 + 2 * j) + 1) / 2 - 0 = 2 * j ^ 2 + 2 * j by omega]
    ring

end WeierstrassCurve
