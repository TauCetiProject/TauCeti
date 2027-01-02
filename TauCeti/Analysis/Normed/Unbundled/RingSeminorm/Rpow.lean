/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.Normed.Unbundled.RingSeminorm

/-!
# Powers of a ring seminorm

For a ring seminorm `f` and an exponent `p ∈ (0, 1]`, the function `a ↦ f a ^ p` is again a ring
seminorm, `RingSeminorm.rpow`. The triangle inequality follows from the concavity estimate
`(a + b) ^ p ≤ a ^ p + b ^ p`. If `f` is power-multiplicative, then so is its power
(`IsPowMul.ringSeminormRpow`). For multiplicative seminorms, also with the exponent `0`, see
`MulRingSeminorm.rpow`.

The power with exponent `1 / m`, for a natural number `m ≠ 0`, is the root `RingSeminorm.nthRoot`.
If `f` is power-multiplicative, then the `m`-th power map is isometric from `f` to its `m`-th root
(`IsPowMul.ringSeminormNthRoot_pow`).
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
theorem IsPowMul.ringSeminormRpow {R : Type*} [NonUnitalRing R] [Pow R ℕ] {f : RingSeminorm R}
    (hf : IsPowMul f) {p : ℝ} (hp : p ∈ Set.Ioc 0 1) : IsPowMul (f.rpow hp) := by
  simpa only [← RingSeminorm.rpow_apply f hp] using hf.rpow (apply_nonneg f) p

namespace RingSeminorm

variable {R F : Type*} [NonUnitalRing R] [FunLike F R ℝ] [RingSeminormClass F R ℝ]

/-- The `m`-th root `a ↦ f a ^ (1 / m)` of a ring seminorm `f`, for a natural number `m ≠ 0`. -/
noncomputable def nthRoot (f : F) (m : ℕ) [NeZero m] : RingSeminorm R :=
  (RingSeminorm.ofClass f).rpow (p := (m : ℝ)⁻¹)
    ⟨inv_pos.2 (Nat.cast_pos.2 (NeZero.pos m)),
      inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (NeZero.pos m))⟩

theorem nthRoot_apply (f : F) (m : ℕ) [NeZero m] (a : R) :
    nthRoot f m a = f a ^ (m : ℝ)⁻¹ := by
  rw [nthRoot, rpow_apply, coe_ofClass]

/-- The `m`-th root of `f` has the same order on `R` as `f`. -/
@[simp]
theorem nthRoot_le_nthRoot_iff {f : F} {m : ℕ} [NeZero m] {a b : R} :
    nthRoot f m a ≤ nthRoot f m b ↔ f a ≤ f b := by
  rw [nthRoot, rpow_le_rpow_iff, coe_ofClass]

end RingSeminorm

section NthRoot

variable {R F : Type*} [NonUnitalRing R] [Pow R ℕ] [FunLike F R ℝ] [RingSeminormClass F R ℝ] {f : F}

/-- The roots of a power-multiplicative ring seminorm are power-multiplicative. -/
theorem IsPowMul.ringSeminormNthRoot (hf : IsPowMul f) (m : ℕ) [NeZero m] :
    IsPowMul (RingSeminorm.nthRoot f m) :=
  IsPowMul.ringSeminormRpow (f := RingSeminorm.ofClass f) (by rwa [RingSeminorm.coe_ofClass]) _

/-- If `f` is a power-multiplicative ring seminorm, then the `m`-th power map is isometric from `f`
to `f ^ (1 / m)`. -/
theorem IsPowMul.ringSeminormNthRoot_pow (hf : IsPowMul f) (m : ℕ) [NeZero m] (a : R) :
    RingSeminorm.nthRoot f m (a ^ m) = f a := by
  rw [RingSeminorm.nthRoot_apply, hf a (NeZero.pos m),
    Real.pow_rpow_inv_natCast (apply_nonneg f a) (NeZero.ne m)]

end NthRoot
