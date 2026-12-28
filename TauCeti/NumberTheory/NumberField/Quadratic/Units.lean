/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Quadratic.Radicand
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import TauCeti.NumberTheory.NumberField.Units.Torsion.Basic
import TauCeti.Algebra.Squarefree
import TauCeti.Data.Nat.Totient
import TauCeti.NumberTheory.NumberField.Units.Basic
import TauCeti.NumberTheory.NumberField.Units.Dirichlet
import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers
import TauCeti.RingTheory.RootsOfUnity.FourthAndSixth
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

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
* `TauCeti.NumberField.Units.halfTorsionOrder_eq_of_finrank_eq_two`: half the number of roots of
  unity of a quadratic field is `2` at discriminant `-4`, `3` at `-3`, and `1` otherwise.
* `TauCeti.NumberField.Units.torsion_eq_top_of_isTotallyComplex`: every unit of an imaginary
  quadratic field is a root of unity.
* `TauCeti.NumberField.Units.finite_units_of_isTotallyComplex`: an imaginary quadratic field
  has finitely many units.
* `TauCeti.NumberField.Units.card_units_of_isTotallyComplex`: the number of units of an
  imaginary quadratic field.
* `TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr`: the number of units of an
  imaginary quadratic field in terms of its discriminant.
* `TauCeti.NumberField.Units.eq_one_or_neg_one_of_isTotallyComplex`: apart from discriminants
  `-3` and `-4`, the only units of an imaginary quadratic field are `±1`.
* `TauCeti.NumberField.mem_range_algebraMap_of_pow_three_mem_range`: apart from discriminant `-3`,
  an element of a quadratic field with rational cube is rational.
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
  have h : μ ^ 2 - μ + 1 = 0 := by
    simpa [cyclotomic_six] using hμ.isRoot_cyclotomic (by norm_num)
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
  torsion_eq_top_iff_rank_eq_zero.2
    (rank_eq_zero_of_isTotallyComplex_of_finrank_eq_two K hK)

/-- **An imaginary quadratic field has finitely many units**, since they are all roots of
unity. -/
theorem finite_units_of_isTotallyComplex [IsTotallyComplex K] (hK : finrank ℚ K = 2) :
    Finite (𝓞 K)ˣ :=
  Finite.of_injective (fun u : (𝓞 K)ˣ ↦ (⟨u, torsion_eq_top_of_isTotallyComplex hK ▸
    Subgroup.mem_top u⟩ : torsion K)) fun _ _ h ↦ congrArg Subtype.val h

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

/-- **Half the number of roots of unity of a quadratic field from its discriminant.** For a
quadratic field of discriminant `D` it is `2` if `D = -4`, `3` if `D = -3`, and `1` otherwise.
For an imaginary quadratic field this is the unit index `u`. -/
theorem halfTorsionOrder_eq_of_finrank_eq_two (hK : finrank ℚ K = 2) :
    halfTorsionOrder K = if discr K = -4 then 2 else if discr K = -3 then 3 else 1 := by
  rw [halfTorsionOrder_def, torsionOrder_eq_of_finrank_eq_two hK]
  split_ifs <;> norm_num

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

/-- **Rational cubes in a quadratic field.** In a quadratic field `K` of discriminant other than
`-3`, an element whose cube is rational is itself rational. Otherwise `1, x` is a basis of `K` over
`ℚ`; writing `x² = a + b x`, the rationality of `x³ = a b + (a + b²) x` forces `a = -b²`, so that
`x / b` is a primitive sixth root of unity, and only `ℚ(√-3)` contains one
(`TauCeti.NumberField.Units.torsionOrder_eq_of_finrank_eq_two`). The hypothesis on the
discriminant is needed: in `ℚ(√-3)`, the primitive cube roots of unity have cube `1`. -/
theorem mem_range_algebraMap_of_pow_three_mem_range (hK : finrank ℚ K = 2) (hD : discr K ≠ -3)
    {x : K} (hx : x ^ 3 ∈ (algebraMap ℚ K).range) : x ∈ (algebraMap ℚ K).range := by
  by_contra hxq
  obtain ⟨q, hq⟩ := hx
  -- `1, x` is a basis of `K` over `ℚ`, so `x² = a + b x` for some rationals `a, b`.
  have hli : LinearIndependent ℚ ![1, x] := by
    refine LinearIndependent.pair_iff.mpr fun s t hst ↦ ?_
    by_cases ht : t = 0
    · subst ht
      simpa using hst
    · refine absurd ⟨-s / t, ?_⟩ hxq
      rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hst
      rw [map_div₀, map_neg, div_eq_iff ((_root_.map_ne_zero _).mpr ht)]
      linear_combination -hst
  have hspan := hli.span_eq_top_of_card_eq_finrank (by simp [hK])
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℚ |>.mp
    (hspan ▸ Submodule.mem_top (x := x ^ 2))
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def,
    mul_one] at hc
  set a := algebraMap ℚ K (c 0)
  set b := algebraMap ℚ K (c 1)
  -- `x³ = a b + (a + b²) x` is rational, so `a + b² = 0`.
  have hab : a + b ^ 2 = 0 := by
    by_contra hne
    refine hxq ⟨(q - c 0 * c 1) / (c 0 + c 1 ^ 2), ?_⟩
    rw [map_div₀, map_sub, map_mul, map_add, map_pow, hq, div_eq_iff hne]
    linear_combination (-x - b) * hc
  -- Then `ζ = x / b` satisfies `ζ² - ζ + 1 = 0`.
  have hb : b ≠ 0 := by
    rintro hb
    refine hxq ⟨0, ?_⟩
    rw [map_zero, eq_comm, ← pow_eq_zero_iff two_ne_zero]
    linear_combination -hc + hab + (x - b) * hb
  set ζ := x / b
  have hζ : ζ ^ 2 - ζ + 1 = 0 := by
    simp only [ζ, div_pow]
    field_simp
    linear_combination -hc + hab
  -- A primitive sixth root of unity lies only in `ℚ(√-3)`, whose discriminant is `-3`.
  have h4 : ζ ^ 4 = 1 := by
    have h6 : ζ ^ 6 = 1 := by linear_combination (ζ ^ 4 + ζ ^ 3 - ζ - 1) * hζ
    have hζt := (isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by norm_num, h6⟩).pow_torsionOrder_eq_one
    rw [Units.torsionOrder_eq_of_finrank_eq_two hK] at hζt
    split_ifs at hζt
    · exact hζt
    · rw [show ζ ^ 4 = (ζ ^ 2) ^ 2 by ring, hζt, one_pow]
  have h3 : (3 : K) = 0 := by
    linear_combination (1 - (ζ - 2) * ζ * (ζ + 1)) * hζ + (ζ - 2) * h4
  exact three_ne_zero h3

end TauCeti.NumberField
