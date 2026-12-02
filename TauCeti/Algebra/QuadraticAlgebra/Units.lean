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
using `QuadraticAlgebra.mem_unitary`. If `2 ≠ 0` in the base ring,
`isPrimitiveRoot_omega_neg_one_zero` and `isPrimitiveRoot_omega_neg_one_one` give its orders
at `b = 0` and `b = 1`, respectively, using the `IsPrimitiveRoot` API.
The same hypothesis gives `neg_one_ne_one` in any quadratic algebra.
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

/-- If `2 ≠ 0` in `R`, then `-1` is not `1` in `QuadraticAlgebra R a b`. -/
theorem neg_one_ne_one [NeZero (2 : R)] (a b : R) : (-1 : QuadraticAlgebra R a b) ≠ 1 := by
  intro h
  have hre : (-1 : R) = 1 := by
    simpa only [re_neg, re_one] using congrArg re h
  exact (IsPrimitiveRoot.neg_one_of_two_ne_zero (NeZero.ne (2 : R))).ne_one
    (by decide) hre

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
    exact neg_one_ne_one (R := R) (-1) 0
  exact orderOf_eq_prime_pow (p := 2) (n := 1) hnot hfour

/-- If `2 ≠ 0` in the base ring, the unit `ω` with `ω² = ω - 1` has order six. -/
theorem isPrimitiveRoot_omega_neg_one_one [NeZero (2 : R)] :
    IsPrimitiveRoot (omegaUnit (1 : R)) 6 := by
  rw [← IsPrimitiveRoot.coe_units_iff, omegaUnit_coe, IsPrimitiveRoot.iff_orderOf]
  let w : QuadraticAlgebra R (-1) 1 := ω
  have hsq : w ^ 2 = ⟨-1, 1⟩ := by rw [pow_two, omega_mul_omega_eq_mk]
  have hcube : w ^ 3 = -1 := by
    rw [pow_succ', hsq, omega_mul_mk]
    ext <;> simp
  have hsix : w ^ 6 = 1 := by
    calc
      w ^ 6 = (w ^ 3) ^ 2 := pow_mul w 3 2
      _ = 1 := by simp [hcube]
  refine orderOf_eq_of_pow_and_pow_div_prime hsix fun p hp hd ↦ ?_
  have hdvd : p ∣ 2 * 3 := hd
  rcases hp.dvd_mul.mp hdvd with h2 | h3
  · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    subst p
    intro h
    exact neg_one_ne_one (R := R) (-1) 1 (hcube.symm.trans h)
  · have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
    subst p
    intro h
    have hcoord : (⟨-1, 1⟩ : QuadraticAlgebra R (-1) 1) = 1 := hsq.symm.trans h
    have him : (1 : R) = 0 := by simpa only [im_one] using congrArg im hcoord
    exact NeZero.ne (2 : R) (by rw [← one_add_one_eq_two, him, add_zero])

end TauCeti.QuadraticAlgebra
