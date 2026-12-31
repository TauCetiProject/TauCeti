/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Powers of a ring seminorm

For a ring seminorm `f` and an exponent `p ∈ (0, 1]`, the function `a ↦ f a ^ p` is again a ring
seminorm, `RingSeminorm.rpow`. The triangle inequality follows from the concavity estimate
`(a + b) ^ p ≤ a ^ p + b ^ p`. If `f` is power-multiplicative, then so is its power
(`IsPowMul.ringSeminormRpow`), and the `n`-th power map is isometric from `f` to its power with
exponent `1 / n` (`IsPowMul.ringSeminormRpow_inv_natCast_pow`). For multiplicative seminorms, also
with the exponent `0`, see `MulRingSeminorm.rpow`.
-/

public section

namespace RingSeminorm

variable {R : Type*} [NonUnitalRing R]

/-- The `p`-th power `a ↦ f a ^ p` of a ring seminorm `f`, for `p ∈ (0, 1]`. -/
noncomputable def rpow (f : RingSeminorm R) {p : ℝ} (hp : p ∈ Set.Ioc 0 1) : RingSeminorm R where
  toFun a := f a ^ p
  map_zero' := by simp [hp.1.ne']
  add_le' a b := (Real.rpow_le_rpow (apply_nonneg f _) (map_add_le_add f a b) hp.1.le).trans
    (Real.rpow_add_le_add_rpow (apply_nonneg f a) (apply_nonneg f b) hp.1.le hp.2)
  neg' a := by simp
  mul_le' a b := (Real.rpow_le_rpow (apply_nonneg f _) (map_mul_le_mul f a b) hp.1.le).trans_eq
    (Real.mul_rpow (apply_nonneg f a) (apply_nonneg f b))

@[simp]
theorem rpow_apply (f : RingSeminorm R) {p : ℝ} (hp : p ∈ Set.Ioc 0 1) (a : R) :
    f.rpow hp a = f a ^ p :=
  (rfl)

/-- The `p`-th power of `f` has the same order on `R` as `f`. -/
theorem rpow_le_rpow_iff (f : RingSeminorm R) {p : ℝ} (hp : p ∈ Set.Ioc 0 1) {a b : R} :
    f.rpow hp a ≤ f.rpow hp b ↔ f a ≤ f b := by
  rw [rpow_apply, rpow_apply,
    Real.rpow_le_rpow_iff (apply_nonneg f a) (apply_nonneg f b) hp.1]

@[simp]
theorem rpow_one (f : RingSeminorm R) : f.rpow (Set.right_mem_Ioc.2 one_pos) = f :=
  ext fun a ↦ by simp

end RingSeminorm

/-- The powers of a power-multiplicative ring seminorm are power-multiplicative. -/
theorem IsPowMul.ringSeminormRpow {R : Type*} [Ring R] {f : RingSeminorm R} (hf : IsPowMul f)
    {p : ℝ} (hp : p ∈ Set.Ioc 0 1) : IsPowMul (f.rpow hp) := fun a n hn ↦ by
  rw [RingSeminorm.rpow_apply, RingSeminorm.rpow_apply, hf a hn,
    Real.rpow_pow_comm (apply_nonneg f a)]

/-- If `f` is a power-multiplicative ring seminorm, then the `n`-th power map is isometric from `f`
to `f ^ (1 / n)`. -/
theorem IsPowMul.ringSeminormRpow_inv_natCast_pow {R : Type*} [Ring R] {f : RingSeminorm R}
    (hf : IsPowMul f) {n : ℕ} (hn : (n : ℝ)⁻¹ ∈ Set.Ioc 0 1) (a : R) :
    f.rpow hn (a ^ n) = f a := by
  have h : 0 < n := Nat.cast_pos.1 (inv_pos.1 hn.1)
  rw [RingSeminorm.rpow_apply, hf a h, Real.pow_rpow_inv_natCast (apply_nonneg f a) h.ne']
