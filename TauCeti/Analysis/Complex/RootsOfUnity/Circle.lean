/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Roots of unity in the circle

Mathlib's `ZMod.toCircle : AddChar (ZMod n) Circle` sends `j` to `e^{2πi j / n}`. This file records
that its values are exactly the `n`-th roots of unity of the circle, in the form used to compare
points of the circle with the same `n`-th power. These are the facts needed to identify the orbits
of the cyclic rotation groups `ℤ/n` acting on the circle, as in the quotient constructions of lens
spaces.

## Main results

* `ZMod.toCircle_intCast_eq_circleExp`: the value at the class of an integer `j` is the point
  `Circle.exp (2πj / n)`.
* `ZMod.toCircle_pow_eq_one`: every value of `ZMod.toCircle` is an `n`-th root of unity.
* `ZMod.exists_toCircle_eq_of_pow_eq_one`: every `n`-th root of unity in the circle is a value
  of `ZMod.toCircle`.
* `ZMod.toCircle_pow_mul_eq_self_iff`: for `n` coprime to `b`, multiplication by `toCircle k ^ b`
  fixes a nonzero complex number only for `k = 0`, so `ℤ/n` acts freely on `ℂ \ {0}` this way.
* `ZMod.exists_toCircle_pow_eq_toCircle`: for `n` coprime to `b`, every `n`-th root of unity
  `toCircle j` is the `b`-th power of an `n`-th root of unity.
* `Circle.natCard_ker_zpowGroupHom`: an integer-power kernel has cardinality `|q|`,
  with `Nat.card = 0` for the infinite zero-power kernel.
* `ZMod.natCard_toCircle_pow_eq_one`: for arbitrary `b`, exactly `gcd(n, b)` elements `k` have
  `toCircle k ^ b = 1`, so the kernel of this action of `ℤ/n` has order `gcd(n, b)`.
-/

public section

namespace ZMod

variable {n : ℕ} [NeZero n]

open Real in
/-- The value of `ZMod.toCircle` at the class of an integer `j` is the point `exp (2πj / n)` of
the circle, the form of `ZMod.toCircle_intCast` in terms of `Circle.exp`. -/
theorem toCircle_intCast_eq_circleExp (j : ℤ) :
    toCircle (j : ZMod n) = Circle.exp (2 * π * j / n) := by
  ext
  rw [toCircle_intCast, Circle.coe_exp]
  push_cast
  ring_nf

/-- The values of `ZMod.toCircle` are `n`-th roots of unity. -/
theorem toCircle_pow_eq_one (j : ZMod n) : toCircle j ^ n = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, natCast_self, zero_mul, AddChar.map_zero_eq_one]

/-- **The `n`-th roots of unity in the circle are the values of `ZMod.toCircle`.** -/
theorem exists_toCircle_eq_of_pow_eq_one {ζ : Circle} (hζ : ζ ^ n = 1) :
    ∃ j : ZMod n, toCircle j = ζ := by
  obtain ⟨j, hj⟩ := (bijective_rootsOfUnityAddChar (n := n)).2 ⟨toUnits ζ, by
    rw [mem_rootsOfUnity, ← map_pow, hζ, map_one]⟩
  exact ⟨j, by simpa using congrArg (fun u : rootsOfUnity n Circle ↦ ((u : Circleˣ) : Circle)) hj⟩

/-- Since `toCircle` is injective, `toCircle k ^ b = 1` exactly when `b • k = 0`. -/
theorem toCircle_pow_eq_one_iff {b : ℕ} {k : ZMod n} : toCircle k ^ b = 1 ↔ b • k = 0 := by
  rw [← AddChar.map_nsmul_eq_pow, ← (toCircle (N := n)).map_zero_eq_one, injective_toCircle.eq_iff]

/-- **The rotations by `b`-th powers of `n`-th roots of unity act freely.** For `n` coprime to `b`,
multiplication by `toCircle k ^ b` fixes a nonzero complex number `w` only for `k = 0`. -/
theorem toCircle_pow_mul_eq_self_iff {b : ℕ} (hnb : n.Coprime b) {w : ℂ} (hw : w ≠ 0)
    {k : ZMod n} : ((toCircle k ^ b : Circle) : ℂ) * w = w ↔ k = 0 := by
  rw [mul_eq_right₀ hw, Circle.coe_eq_one, toCircle_pow_eq_one_iff, nsmul_eq_mul,
    ((isUnit_iff_coprime b n).2 hnb.symm).mul_right_eq_zero]

/-- **Every `n`-th root of unity is a `b`-th power of one** when `n` is coprime to `b`: each value
`toCircle j` is `toCircle k ^ b` for some `k : ZMod n`. -/
theorem exists_toCircle_pow_eq_toCircle {b : ℕ} (hnb : n.Coprime b) (j : ZMod n) :
    ∃ k : ZMod n, toCircle k ^ b = toCircle j := by
  -- `b` is a unit `u` of `ℤ/n`, so `k = u⁻¹ j` works.
  obtain ⟨u, hu⟩ := (isUnit_iff_coprime b n).2 hnb.symm
  refine ⟨(u⁻¹ : (ZMod n)ˣ) * j, ?_⟩
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← hu, ← mul_assoc, Units.mul_inv, one_mul]

/-- **The kernel of the rotations by `b`-th powers of `n`-th roots of unity has order
`gcd(n, b)`.** Exactly `gcd(n, b)` elements `k ∈ ℤ/n` have `toCircle k ^ b = 1`, that is, act
trivially on `ℂ` by multiplication by `toCircle k ^ b`. So this action of `ℤ/n` is effective
exactly when `n` and `b` are coprime. -/
theorem natCard_toCircle_pow_eq_one (b : ℕ) :
    Nat.card {k : ZMod n // toCircle k ^ b = 1} = n.gcd b := by
  refine (Nat.card_congr (Equiv.subtypeEquivRight fun k ↦ ?_)).trans
    ((IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod n) b).trans (by rw [Nat.card_zmod]))
  rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, toCircle_pow_eq_one_iff]

end ZMod

namespace Circle

/-- The integer-power kernel in the circle has `Nat.card = |q|`, including `q = 0`,
when the kernel is infinite and `Nat.card` is zero. -/
theorem natCard_ker_zpowGroupHom (q : ℤ) :
    Nat.card (zpowGroupHom (α := Circle) q).ker = q.natAbs := by
  have hker : (zpowGroupHom (α := Circle) q).ker = (powMonoidHom q.natAbs).ker := by
    ext t
    simp only [MonoidHom.mem_ker, zpowGroupHom_apply, powMonoidHom_apply,
      pow_natAbs_eq_one]
  rw [hker]
  by_cases hq : q = 0
  · subst q
    simp [Nat.card_eq_zero_of_infinite]
  · have : NeZero q.natAbs := ⟨Int.natAbs_ne_zero.mpr hq⟩
    exact TauCeti.natCard_powMonoidHom_ker Circle q.natAbs

end Circle
