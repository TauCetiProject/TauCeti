/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.QuadraticAlgebra.Discriminant
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Units in quadratic algebras

`omegaUnit` lifts the distinguished generator `ω` of `QuadraticAlgebra R (-1) b` to a unit
using `QuadraticAlgebra.mem_unitary`; `omegaUnit_coe_inv` computes its inverse as `star ω`.
If `2 ≠ 0` in the base ring,
`isPrimitiveRoot_omegaUnit_zero` and `isPrimitiveRoot_omegaUnit_one` give its orders
at `b = 0` and `b = 1`, respectively, using the `IsPrimitiveRoot` API.

Over `ℤ`, the negative-discriminant unit classification gives
`zpowers_omegaUnit_zero` and `zpowers_omegaUnit_one`. Combining generation with the
primitive-root results gives `natCard_units_gaussian` and `natCard_units_eisenstein`.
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
  rw [omegaUnit, Unitary.val_toUnits_apply]

/-- The inverse of `omegaUnit b` coerces to the conjugate `star ω`. -/
@[simp]
theorem omegaUnit_coe_inv (b : R) : (↑((omegaUnit b)⁻¹) : QuadraticAlgebra R (-1) b) = star ω := by
  rw [omegaUnit, Unitary.val_inv_toUnits_apply, ← Unitary.star_eq_inv, Unitary.coe_star]

/-- The Gaussian coordinate generator as a unit squares to `-1`. -/
@[simp] theorem omegaUnit_zero_sq : omegaUnit (0 : R) ^ 2 = -1 := by
  apply Units.ext
  simp [omega_pow_two_eq_add]

/-- The Eisenstein coordinate generator as a unit cubes to `-1`. -/
@[simp] theorem omegaUnit_one_pow_three : omegaUnit (1 : R) ^ 3 = -1 := by
  apply Units.ext
  have hsub : (ω : QuadraticAlgebra R (-1) 1) ^ 2 - ω = -1 :=
    eq_neg_iff_add_eq_zero.mpr omega_sq_sub_omega_add_one
  have hsq : (ω : QuadraticAlgebra R (-1) 1) ^ 2 = ω - 1 := by
    calc
      _ = ((ω : QuadraticAlgebra R (-1) 1) ^ 2 - ω) + ω :=
        (sub_add_cancel _ _).symm
      _ = _ := by rw [hsub, neg_add_eq_sub]
  simp only [Units.val_pow_eq_pow_val, omegaUnit_coe, Units.val_neg, Units.val_one]
  rw [pow_succ, hsq, sub_mul, one_mul, ← pow_two]
  exact hsub

/-- If `2 ≠ 0` in the base ring, the unit `ω` with `ω² = -1` has order four. -/
theorem isPrimitiveRoot_omegaUnit_zero [NeZero (2 : R)] :
    IsPrimitiveRoot (omegaUnit (0 : R)) 4 := by
  rw [← IsPrimitiveRoot.coe_units_iff, omegaUnit_coe, IsPrimitiveRoot.iff_orderOf]
  let w : QuadraticAlgebra R (-1) 0 := ω
  have hsq : w ^ 2 = -1 := by
    simpa [-omegaUnit_zero_sq] using congrArg Units.val (omegaUnit_zero_sq (R := R))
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
theorem isPrimitiveRoot_omegaUnit_one [NeZero (2 : R)] : IsPrimitiveRoot (omegaUnit (1 : R)) 6 := by
  rw [← IsPrimitiveRoot.coe_units_iff, omegaUnit_coe]
  let w : QuadraticAlgebra R (-1) 1 := ω
  have hcube : w ^ 3 = -1 := by
    simpa [-omegaUnit_one_pow_three] using
      congrArg Units.val (omegaUnit_one_pow_three (R := R))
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

/-- Each unit in the Gaussian order is a power of `omegaUnit 0`. -/
theorem exists_pow_omegaUnit_zero (u : (QuadraticAlgebra ℤ (-1) 0)ˣ) :
    ∃ n : ℕ, omegaUnit (0 : ℤ) ^ n = u := by
  have hd : discr (-1 : ℤ) 0 < 0 := by norm_num [discr_def]
  rcases units_re_or_im_of_discr_lt_zero hd u with (h | h) | (hi | hi)
  · exact ⟨0, by rw [pow_zero, h]⟩
  · exact ⟨2, omegaUnit_zero_sq.trans h.symm⟩
  all_goals
    have hn := norm_eq_one_of_discr_nonpos hd.le u
    have hr : (u : QuadraticAlgebra ℤ (-1) 0).re = 0 := by
      norm_num [norm_def, hi] at hn
      nlinarith
  · refine ⟨1, Units.ext ?_⟩
    ext <;> norm_num [hr, hi]
  · refine ⟨3, Units.ext ?_⟩
    rw [pow_succ, omegaUnit_zero_sq, neg_one_mul]
    ext <;> norm_num [hr, hi]

/-- Each unit in the Eisenstein order is a power of `omegaUnit 1`. -/
theorem exists_pow_omegaUnit_one (u : (QuadraticAlgebra ℤ (-1) 1)ˣ) :
    ∃ n : ℕ, omegaUnit (1 : ℤ) ^ n = u := by
  have hd : discr (-1 : ℤ) 1 < 0 := by norm_num [discr_def]
  have hneg := omegaUnit_one_pow_three (R := ℤ)
  have hpos (v : (QuadraticAlgebra ℤ (-1) 1)ˣ) (hi : (v : QuadraticAlgebra ℤ (-1) 1).im = 1) :
      ∃ n : ℕ, omegaUnit (1 : ℤ) ^ n = v := by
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

/-- The Gaussian unit group is generated by `omegaUnit 0`. -/
theorem zpowers_omegaUnit_zero : Subgroup.zpowers (omegaUnit (0 : ℤ)) = ⊤ :=
  (Subgroup.zpowers _).eq_top_iff'.mpr fun u ↦
    Submonoid.powers_le_zpowers _ <|
      (Submonoid.mem_powers_iff _ _).mpr (exists_pow_omegaUnit_zero u)

/-- The Eisenstein unit group is generated by `omegaUnit 1`. -/
theorem zpowers_omegaUnit_one : Subgroup.zpowers (omegaUnit (1 : ℤ)) = ⊤ :=
  (Subgroup.zpowers _).eq_top_iff'.mpr fun u ↦
    Submonoid.powers_le_zpowers _ <|
      (Submonoid.mem_powers_iff _ _).mpr (exists_pow_omegaUnit_one u)

/-- The Gaussian order has four units. -/
theorem natCard_units_gaussian : Nat.card (QuadraticAlgebra ℤ (-1) 0)ˣ = 4 :=
  (orderOf_eq_card_of_zpowers_eq_top zpowers_omegaUnit_zero).symm.trans
    (isPrimitiveRoot_omegaUnit_zero (R := ℤ)).eq_orderOf.symm

/-- The Eisenstein order has six units. -/
theorem natCard_units_eisenstein : Nat.card (QuadraticAlgebra ℤ (-1) 1)ˣ = 6 :=
  (orderOf_eq_card_of_zpowers_eq_top zpowers_omegaUnit_one).symm.trans
    (isPrimitiveRoot_omegaUnit_one (R := ℤ)).eq_orderOf.symm

end TauCeti.QuadraticAlgebra
