/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.QuadraticAlgebra.Discriminant

/-!
# Units of the Gaussian and Eisenstein orders

The coordinate generator `ω` lifts to `unitsOmega` when the constant parameter is `-1`.
In the Gaussian and Eisenstein orders these lifts are primitive roots of orders four and six,
respectively, and every unit is a power of the corresponding lift.
-/

public section

namespace QuadraticAlgebra

/-- The coordinate generator `ω` of `QuadraticAlgebra R (-1) b` as a unit. -/
def unitsOmega {R : Type*} [CommRing R] (b : R) : (QuadraticAlgebra R (-1) b)ˣ :=
  Unitary.toUnits ⟨ω, mem_unitary (by simp [norm_def])⟩

/-- The underlying element of `unitsOmega b` is the coordinate generator `ω`. -/
@[simp] theorem unitsOmega_coe {R : Type*} [CommRing R] (b : R) :
    (↑(unitsOmega b) : QuadraticAlgebra R (-1) b) = ω := by
  rw [unitsOmega, Unitary.val_toUnits_apply]

/-- The Eisenstein coordinate generator `ω` satisfies `ω² - ω + 1 = 0`. -/
theorem omega_sq_sub_omega_add_one {R : Type*} [CommRing R] :
    (ω : QuadraticAlgebra R (-1) 1) ^ 2 - ω + 1 = 0 := by
  rw [sq, omega_mul_omega_eq_mk]
  ext <;> norm_num

/-- The Gaussian coordinate generator `unitsOmega 0` is a primitive fourth root of unity. -/
theorem isPrimitiveRoot_unitsOmega_zero : IsPrimitiveRoot (unitsOmega (0 : ℤ)) 4 := by
  have : IsDomain (QuadraticAlgebra ℤ (-1) 0) :=
    QuadraticAlgebra.Int.isDomain_iff.mpr (not_isSquare_of_neg (by norm_num [discr_def]))
  have hfour : (4 : ℕ) = 2 ^ (1 + 1) := by norm_num
  rw [← IsPrimitiveRoot.coe_units_iff, unitsOmega_coe,
    ← Polynomial.isRoot_cyclotomic_iff_charZero (by decide : 0 < 4), hfour,
    Polynomial.cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
    pow_one, Polynomial.IsRoot.def, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
  rw [sq, omega_mul_omega_eq_mk]
  ext <;> norm_num

/-- The Eisenstein coordinate generator `unitsOmega 1` is a primitive sixth root of unity. -/
theorem isPrimitiveRoot_unitsOmega_one : IsPrimitiveRoot (unitsOmega (1 : ℤ)) 6 := by
  have : IsDomain (QuadraticAlgebra ℤ (-1) 1) :=
    QuadraticAlgebra.Int.isDomain_iff.mpr (not_isSquare_of_neg (by norm_num [discr_def]))
  rw [← IsPrimitiveRoot.coe_units_iff, unitsOmega_coe,
    ← Polynomial.isRoot_cyclotomic_iff_charZero (by decide : 0 < 6), Polynomial.cyclotomic_six]
  simpa only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] using omega_sq_sub_omega_add_one

/-- Each unit in the Gaussian order is a power of `unitsOmega 0`. -/
theorem exists_pow_unitsOmega_zero (u : (QuadraticAlgebra ℤ (-1) 0)ˣ) :
    ∃ n : ℕ, unitsOmega (0 : ℤ) ^ n = u := by
  have hd : discr (-1 : ℤ) 0 < 0 := by norm_num [discr_def]
  rcases units_re_or_im_of_discr_lt_zero hd u with (h | h) | (hi | hi)
  · exact ⟨0, by rw [pow_zero, h]⟩
  · refine ⟨2, Units.ext ?_⟩
    rw [h]
    ext <;> norm_num [pow_succ, re_mul, im_mul]
  all_goals
    have hn := norm_eq_one_of_discr_nonpos hd.le u
    have hr : (u : QuadraticAlgebra ℤ (-1) 0).re = 0 := by
      norm_num [norm_def, hi] at hn
      nlinarith
  · refine ⟨1, Units.ext ?_⟩
    ext <;> norm_num [hr, hi]
  · refine ⟨3, Units.ext ?_⟩
    ext <;> norm_num [pow_succ, re_mul, im_mul, hr, hi]

/-- The cube of the Eisenstein coordinate generator is `-1`. -/
theorem unitsOmega_one_pow_three : unitsOmega (1 : ℤ) ^ 3 = -1 := by
  apply Units.ext
  ext <;> norm_num [pow_succ, re_mul, im_mul]

/-- Each unit in the Eisenstein order is a power of `unitsOmega 1`. -/
theorem exists_pow_unitsOmega_one (u : (QuadraticAlgebra ℤ (-1) 1)ˣ) :
    ∃ n : ℕ, unitsOmega (1 : ℤ) ^ n = u := by
  have hd : discr (-1 : ℤ) 1 < 0 := by norm_num [discr_def]
  have hneg := unitsOmega_one_pow_three
  have hpos (v : (QuadraticAlgebra ℤ (-1) 1)ˣ) (hi : (v : QuadraticAlgebra ℤ (-1) 1).im = 1) :
      ∃ n : ℕ, unitsOmega (1 : ℤ) ^ n = v := by
    have hn := norm_eq_one_of_discr_nonpos hd.le v
    have hr : (v : QuadraticAlgebra ℤ (-1) 1).re *
        ((v : QuadraticAlgebra ℤ (-1) 1).re + 1) = 0 := by
      norm_num [norm_def, hi] at hn
      nlinarith
    rcases mul_eq_zero.mp hr with hr | hr
    · refine ⟨1, Units.ext ?_⟩
      ext <;> norm_num [hr, hi]
    · have hre : (v : QuadraticAlgebra ℤ (-1) 1).re = -1 := by omega
      refine ⟨2, Units.ext ?_⟩
      ext <;> norm_num [pow_succ, re_mul, im_mul, hre, hi]
  rcases units_re_or_im_of_discr_lt_zero hd u with (h | h) | (hi | hi)
  · exact ⟨0, by rw [pow_zero, h]⟩
  · exact ⟨3, hneg.trans h.symm⟩
  · exact hpos u hi
  · have him : (↑(-u) : QuadraticAlgebra ℤ (-1) 1).im = 1 := by simp [hi]
    obtain ⟨n, hn⟩ := hpos (-u) him
    exact ⟨3 + n, by rw [pow_add, hneg, hn, neg_one_mul, neg_neg]⟩

end QuadraticAlgebra
