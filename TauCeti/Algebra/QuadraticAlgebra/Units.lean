/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Units in quadratic algebras

`omegaUnit` lifts the distinguished generator `ω` of `QuadraticAlgebra R (-1) b` to a unit
using `QuadraticAlgebra.mem_unitary`; `omegaUnit_coe_inv` computes its inverse as `star ω`.
If `2 ≠ 0` in the base ring,
`isPrimitiveRoot_omega_neg_one_zero` and `isPrimitiveRoot_omega_neg_one_one` give its orders
at `b = 0` and `b = 1`, respectively, using the `IsPrimitiveRoot` API.
The same hypothesis transfers `NeZero (2)` to any quadratic algebra.
-/

public section

namespace TauCeti.QuadraticAlgebra

open _root_.QuadraticAlgebra

variable {R : Type*} [CommRing R]

/-- The distinguished generator `ω` of `QuadraticAlgebra R (-1) b` as a unit. -/
def omegaUnit (b : R) : (QuadraticAlgebra R (-1) b)ˣ :=
  Unitary.toUnits ⟨ω, mem_unitary (by simp [norm_def])⟩

/-- The underlying element of `omegaUnit b` is the generator `ω`. -/
@[simp]
theorem omegaUnit_coe (b : R) : (omegaUnit b : QuadraticAlgebra R (-1) b) = ω := by
  rw [omegaUnit, Unitary.toUnits]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk]

/-- The inverse of `omegaUnit b` coerces to the conjugate `star ω`. -/
@[simp]
theorem omegaUnit_coe_inv (b : R) : (↑((omegaUnit b)⁻¹) : QuadraticAlgebra R (-1) b) = star ω := by
  rw [omegaUnit, Unitary.val_inv_toUnits_apply, ← Unitary.star_eq_inv, Unitary.coe_star]

/-- Nonvanishing of `2` in the base ring implies nonvanishing in the quadratic algebra. -/
instance [NeZero (2 : R)] (a b : R) : NeZero (2 : QuadraticAlgebra R a b) :=
  ⟨fun h => NeZero.ne (2 : R) (by simpa using congrArg re h)⟩

/-- If `2 ≠ 0` in the base ring, the unit `ω` with `ω² = -1` has order four. -/
theorem isPrimitiveRoot_omega_neg_one_zero [NeZero (2 : R)] :
    IsPrimitiveRoot (omegaUnit (0 : R)) 4 := by
  rw [← IsPrimitiveRoot.coe_units_iff, omegaUnit_coe, IsPrimitiveRoot.iff_orderOf]
  let w : QuadraticAlgebra R (-1) 0 := ω
  have hsq : w ^ 2 = -1 := by
    rw [pow_two, omega_mul_omega_eq_mk]
    ext <;> simp
  have hfour : w ^ 4 = 1 := by
    calc
      w ^ 4 = (w ^ 2) ^ 2 := pow_mul w 2 2
      _ = 1 := by simp [hsq]
  have hnot : ¬w ^ 2 = 1 := by
    rw [hsq]
    exact (IsPrimitiveRoot.neg_one_of_two_ne_zero
      (NeZero.ne (2 : QuadraticAlgebra R (-1) 0))).ne_one (by decide)
  exact orderOf_eq_prime_pow (p := 2) (n := 1) hnot hfour

/-- If `2 ≠ 0` in the base ring, the unit `ω` with `ω² = ω - 1` has order six. -/
theorem isPrimitiveRoot_omega_neg_one_one [NeZero (2 : R)] :
    IsPrimitiveRoot (omegaUnit (1 : R)) 6 := by
  rw [← IsPrimitiveRoot.coe_units_iff, omegaUnit_coe]
  let w : QuadraticAlgebra R (-1) 1 := ω
  have hsq : w ^ 2 = ⟨-1, 1⟩ := by rw [pow_two, omega_mul_omega_eq_mk]
  have hcube : w ^ 3 = -1 := by
    rw [pow_succ', hsq, omega_mul_mk]
    ext <;> simp
  have hodd : Odd (3 : ℕ) := by decide
  have hnegcube : (-w) ^ 3 = 1 := by rw [hodd.neg_pow, hcube, neg_neg]
  have hne : -w ≠ 1 := by
    intro h
    have hwi : w.im = 0 := by simpa using congrArg im h
    have him : (1 : R) = 0 := by simpa only [w, im_omega] using hwi
    exact NeZero.ne (2 : R) (by rw [← one_add_one_eq_two, him, add_zero])
  have horder : orderOf (-w) = 3 := orderOf_eq_prime hnegcube hne
  have hprim : IsPrimitiveRoot (-w) 3 := IsPrimitiveRoot.iff_orderOf.mpr horder
  have htwo : (2 : QuadraticAlgebra R (-1) 1) ≠ 0 := NeZero.ne (2 : QuadraticAlgebra R (-1) 1)
  simpa only [neg_neg] using hprim.neg_of_odd hodd htwo

end TauCeti.QuadraticAlgebra
