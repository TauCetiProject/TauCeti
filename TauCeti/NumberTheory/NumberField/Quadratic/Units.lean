/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Quadratic.Radicand
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import TauCeti.Algebra.Squarefree
import TauCeti.Data.Nat.Totient
import TauCeti.NumberTheory.NumberField.Units.Dirichlet
import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers
import TauCeti.NumberTheory.NumberField.Units.Torsion
import TauCeti.RingTheory.RootsOfUnity.FourthAndSixth
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/-!
# Roots of unity and units of quadratic fields

A quadratic field `K` contains the roots of unity `±1`, and further roots of unity only in two
cases. If `K = ℚ(√d)` with `d` squarefree, the torsion subgroup of the units of `K` has order `4`
when `d = -1`, order `6` when `d = -3`, and order `2` otherwise. In terms of the field
discriminant `D`, there are four roots of unity for `D = -4`, six for `D = -3`, and two otherwise.
For an imaginary quadratic field the unit rank is zero, so these roots of unity are all the units
of the ring of integers.

A primitive root of unity of order `n` in `K` has degree `φ(n) ≤ 2` over `ℚ`, so `n` divides
`4` or `6`. A primitive fourth root of unity is a square root of `-1`, and a primitive sixth
root `ζ` gives the square root `2ζ - 1` of `-3`. Since the squarefree radicand is the only
squarefree integer other than `1` with a square root in `K`
(`NumberField.eq_of_sq_eq_intCast_of_squarefree`), these force `d = -1` and `d = -3`. Conversely
`θ = √-1` is a primitive fourth root of unity, and `(1 + √-3)/2` is a primitive sixth root of
unity (`TauCeti.RingTheory.RootsOfUnity.FourthAndSixth`); these generate the exceptional torsion
subgroups.

## Main results

* `TauCeti.NumberField.Units.torsionOrder_eq_two_or_four_or_six`: a field of degree at most `2`
  has two, four or six roots of unity.
* `TauCeti.NumberField.Units.torsionOrder_eq_of_minpoly_eq_X_sq_sub_C`: the torsion order of
  `ℚ(√d)` for squarefree `d` is `4` if `d = -1`, `6` if `d = -3`, and `2` otherwise.
* `TauCeti.NumberField.Units.torsionOrder_eq_of_finrank_eq_two`: the torsion order of a quadratic
  field of discriminant `D` is `4` if `D = -4`, `6` if `D = -3`, and `2` otherwise.
* `TauCeti.NumberField.Units.torsion_eq_top_of_isTotallyComplex`: every unit of an imaginary
  quadratic field is a root of unity.
* `TauCeti.NumberField.Units.card_units_of_isTotallyComplex`: the number of units of an
  imaginary quadratic field.
* `TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr`: the number of units of an
  imaginary quadratic field in terms of its discriminant.
* `TauCeti.NumberField.Units.eq_one_or_neg_one_of_isTotallyComplex`: apart from discriminants
  `-3` and `-4`, the only units of an imaginary quadratic field are `±1`.
* `QuadraticAlgebra.isPrimitiveRoot_omega_neg_one` and
  `QuadraticAlgebra.isPrimitiveRoot_omega_neg_three`: the coordinate generator `ω` is a primitive
  root of order `4` in the Gaussian model and of order `6` in the Eisenstein model. The
  corresponding units have the same orders by `IsPrimitiveRoot.isUnit_unit`.
-/

public section

open Polynomial NumberField NumberField.Units Module
open scoped NumberField

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}

namespace Units

/-- **A field of degree at most two has two, four or six roots of unity.** A primitive root of
unity of order `n = torsionOrder K` has degree `φ(n) ≤ 2`, so `n ∈ {1, 2, 3, 4, 6}`, and `n` is
even since `-1` is a root of unity. -/
theorem torsionOrder_eq_two_or_four_or_six (hK : finrank ℚ K ≤ 2) :
    torsionOrder K = 2 ∨ torsionOrder K = 4 ∨ torsionOrder K = 6 := by
  have h := TauCeti.Nat.totient_le_two_iff.1
    ((totient_torsionOrder_le_finrank (K := K)).trans hK)
  obtain ⟨k, hk⟩ := even_torsionOrder K
  have := torsionOrder_ne_zero K
  omega

/-- A primitive fourth root of unity in a quadratic field forces the radicand `-1`: it squares
to `-1`. -/
private theorem eq_neg_one_of_isPrimitiveRoot_four (hK : finrank ℚ K = 2)
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hd : Squarefree d) {μ : K} (hμ : IsPrimitiveRoot μ 4) :
    d = -1 := by
  have hμ2 : μ ^ 2 = ((-1 : ℤ) : K) := by
    rw [(hμ.pow (by norm_num) (show 4 = 2 * 2 by rfl)).eq_neg_one_of_two_right]
    norm_num
  exact (eq_of_sq_eq_intCast_of_squarefree hK hmin hd hμ2 squarefree_one.neg
    (by norm_num)).symm

/-- A primitive sixth root of unity `μ` in a quadratic field forces the radicand `-3`: since
`μ² - μ + 1 = 0`, the element `2μ - 1` squares to `-3`. -/
private theorem eq_neg_three_of_isPrimitiveRoot_six (hK : finrank ℚ K = 2)
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hd : Squarefree d) {μ : K} (hμ : IsPrimitiveRoot μ 6) :
    d = -3 := by
  have h := isPrimitiveRoot_six_iff.1 hμ
  have hz : (2 * μ - 1) ^ 2 = ((-3 : ℤ) : K) := by
    push_cast
    linear_combination 4 * h
  exact (eq_of_sq_eq_intCast_of_squarefree hK hmin hd hz Int.prime_three.squarefree.neg
    (by norm_num)).symm

/-- **The roots of unity in a quadratic field.** If `K = ℚ(θ)` with `θ² = d` squarefree, the
torsion subgroup of the units of `K` has order `4` if `d = -1`, order `6` if `d = -3`, and order
`2` otherwise. -/
theorem torsionOrder_eq_of_minpoly_eq_X_sq_sub_C (hK : finrank ℚ K = 2)
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hd : Squarefree d) :
    torsionOrder K = if d = -1 then 4 else if d = -3 then 6 else 2 := by
  obtain ⟨μ, hμ⟩ := exists_isPrimitiveRoot_torsionOrder (K := K)
  rcases torsionOrder_eq_two_or_four_or_six hK.le with h | h | h <;> rw [h] at hμ ⊢
  · -- Only two roots of unity: the exceptional radicands would supply more.
    split_ifs with h1 h3
    · subst h1
      have := dvd_torsionOrder_of_isPrimitiveRoot
        (isPrimitiveRoot_four_of_sq_eq_neg_one (θ := (θ : K)) (by
          rw [coe_gen_sq hmin]
          norm_num))
      omega
    · subst h3
      have := dvd_torsionOrder_of_isPrimitiveRoot
        (isPrimitiveRoot_one_add_div_two_of_sq_eq_neg_three (θ := (θ : K)) (by
          rw [coe_gen_sq hmin]
          norm_num))
      omega
    · rfl
  · simp [eq_neg_one_of_isPrimitiveRoot_four hK hmin hd hμ]
  · simp [eq_neg_three_of_isPrimitiveRoot_six hK hmin hd hμ]

/-- **The units of an imaginary quadratic field are roots of unity.** The unit rank of a totally
complex quadratic field is `0 + 1 - 1 = 0`. -/
theorem torsion_eq_top_of_isTotallyComplex [IsTotallyComplex K] (hK : finrank ℚ K = 2) :
    torsion K = ⊤ :=
  torsion_eq_top_of_rank_eq_zero
    (rank_eq_zero_of_isTotallyComplex_of_finrank_eq_two K hK)

/-- **The number of units of an imaginary quadratic field.** If `K = ℚ(θ)` is imaginary
quadratic with `θ² = d` squarefree, the ring of integers of `K` has four units if `d = -1`, six
units if `d = -3`, and two units otherwise. -/
theorem card_units_of_isTotallyComplex [IsTotallyComplex K] (hK : finrank ℚ K = 2)
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hd : Squarefree d) :
    Nat.card (𝓞 K)ˣ = if d = -1 then 4 else if d = -3 then 6 else 2 := by
  rw [← torsionOrder_eq_of_minpoly_eq_X_sq_sub_C hK hmin hd, torsionOrder,
    torsion_eq_top_of_isTotallyComplex hK, Subgroup.card_top]

/-- **The roots of unity in a quadratic field from its discriminant.** The torsion subgroup of
the units of a quadratic field of discriminant `D` has order `4` if `D = -4`, order `6` if
`D = -3`, and order `2` otherwise. -/
theorem torsionOrder_eq_of_finrank_eq_two (hK : finrank ℚ K = 2) :
    torsionOrder K = if discr K = -4 then 4 else if discr K = -3 then 6 else 2 := by
  obtain ⟨θ, d, hmin, hgen, hd⟩ := exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hK
  rw [torsionOrder_eq_of_minpoly_eq_X_sq_sub_C hK hmin hd]
  by_cases h4 : d % 4 = 1
  · rw [discr_eq_of_squarefree_of_mod_four_eq_one hmin hgen hd h4]
    have h1 : d ≠ -1 := by rintro rfl; norm_num at h4
    have h4' : d ≠ -4 := by rintro rfl; norm_num at h4
    simp [h1, h4']
  · rw [discr_eq_four_mul_of_mod_four_ne_one hmin hgen hd h4]
    have h3 : d ≠ -3 := by rintro rfl; norm_num at h4
    have h3' : 4 * d ≠ -3 := by omega
    simp [h3, h3', show 4 * d = -4 ↔ d = -1 by omega]

/-- **The number of units of an imaginary quadratic field from its discriminant.** An imaginary
quadratic field of discriminant `D` has four units if `D = -4`, six units if `D = -3`, and two
units otherwise. -/
theorem card_units_of_isTotallyComplex_of_discr [IsTotallyComplex K] (hK : finrank ℚ K = 2) :
    Nat.card (𝓞 K)ˣ = if discr K = -4 then 4 else if discr K = -3 then 6 else 2 := by
  rw [← torsionOrder_eq_of_finrank_eq_two hK, torsionOrder,
    torsion_eq_top_of_isTotallyComplex hK, Subgroup.card_top]

/-- **The units of an imaginary quadratic field are `±1`**, unless its discriminant is `-3` or
`-4`. -/
theorem eq_one_or_neg_one_of_isTotallyComplex [IsTotallyComplex K] (hK : finrank ℚ K = 2)
    (h4 : discr K ≠ -4) (h3 : discr K ≠ -3) (u : (𝓞 K)ˣ) : u = 1 ∨ u = -1 :=
  torsion_eq_one_or_neg_one_of_torsionOrder_eq_two
    (by simpa [h4, h3] using torsionOrder_eq_of_finrank_eq_two hK)
    ⟨u, torsion_eq_top_of_isTotallyComplex hK ▸ Subgroup.mem_top u⟩

end Units

end TauCeti.NumberField

namespace QuadraticAlgebra

/-- The basis element `ω` of the Gaussian integer model is a primitive fourth root of unity. -/
theorem isPrimitiveRoot_omega_neg_one : IsPrimitiveRoot (ω : QuadraticAlgebra ℤ (-1) 0) 4 := by
  have hsq : (ω : QuadraticAlgebra ℤ (-1) 0) ^ 2 = -1 := by
    rw [omega_pow_two_eq_add, neg_one_zsmul, zero_zsmul, add_zero]
  have hnot : (ω : QuadraticAlgebra ℤ (-1) 0) ^ 2 ≠ 1 := by
    rw [hsq]
    intro h
    simpa using congrArg re h
  have hpow : (ω : QuadraticAlgebra ℤ (-1) 0) ^ 4 = 1 := by
    have hfour : (4 : ℕ) = 2 * 2 := by norm_num
    rw [hfour, pow_mul, hsq]
    simp
  exact IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime_pow (p := 2) (n := 1) hnot hpow)

/-- The basis element `ω` of the Eisenstein integer model, corresponding to `(1 + √(-3))/2`,
is a primitive sixth root of unity. -/
theorem isPrimitiveRoot_omega_neg_three : IsPrimitiveRoot (ω : QuadraticAlgebra ℤ (-1) 1) 6 := by
  have hsq : (ω : QuadraticAlgebra ℤ (-1) 1) ^ 2 = -1 + ω := by
    rw [omega_pow_two_eq_add, neg_one_zsmul, one_zsmul]
  have hcube : (ω : QuadraticAlgebra ℤ (-1) 1) ^ 3 = -1 := by
    calc
      (ω : QuadraticAlgebra ℤ (-1) 1) ^ 3 = ω ^ 2 * ω := by rw [pow_succ]
      _ = (-1 + ω) * ω := by rw [hsq]
      _ = ω ^ 2 - ω := by ring
      _ = -1 := by rw [hsq]; abel
  have hpow : (ω : QuadraticAlgebra ℤ (-1) 1) ^ 6 = 1 := by
    have hsix : (6 : ℕ) = 3 * 2 := by norm_num
    rw [hsix, pow_mul, hcube]
    simp
  refine IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_of_pow_and_pow_div_prime hpow ?_)
  intro p hp hd
  have hprod : p ∣ 2 * 3 := hd
  have hcases : p = 2 ∨ p = 3 := by
    simpa only [hp.dvd_mul, Nat.dvd_prime Nat.prime_two, Nat.dvd_prime Nat.prime_three,
      hp.ne_one, false_or] using hprod
  rcases hcases with rfl | rfl
  · intro h
    have hc : (ω : QuadraticAlgebra ℤ (-1) 1) ^ 3 = 1 := h
    rw [hcube] at hc
    simpa using congrArg re hc
  · intro h
    have hs : (ω : QuadraticAlgebra ℤ (-1) 1) ^ 2 = 1 := h
    rw [hsq] at hs
    simpa using congrArg im hs

end QuadraticAlgebra
